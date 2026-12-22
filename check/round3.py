"""Round 3. Regenerate the native fee table, then exercise wider arithmetic."""

import argparse
import hashlib
import os
import shutil
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

import fee_map
from compare import ROOT, run, source
from native_scope import SETTLEMENT
from round2 import RTOS, TOS

DIGEST = "fdd5cd5c6d95acaf0314aed49c8038604e00e8e72d5d39365ca881b3e9fa02fe"
U64 = 2**64 - 1
U32 = 2**32 - 1
KINDS = {"forward": 0, "gas": 1, "rent": 2}


def limits():
    # Deliberately cross u64 in intermediate products and in final charges.
    for n in [
        0,
        1,
        65535,
        65536,
        65537,
        U64,
        U64 + 1,
        U64 + 2,
        U64 * 65536 - 1,
        U64 * 65536,
        U64 * 65536 + 1,
        2**128 - 65536,
        2**128 - 1,
    ]:
        yield (3, n >> 64, n & U64)
    for fraction in [0, 1, 32768, 65535]:
        for n in [0, 1, 65535, 65536, 65537]:
            yield (0, U64, 1, 0, fraction, 0, n)
        yield (0, U64, U64, U64, fraction, U32, U32)
    for used in [0, 1, 2, 3, 65536, 65537, 65538, U64]:
        yield (1, 1, U64, U64, used)
        yield (1, 1, 0, U64, used)
    for seconds in [0, 1, 2, 65535, 65536, 65537, U32]:
        yield (2, U64 // 2, U64 // 2, U32, U32, seconds, U64)
        yield (2, 1, 1, 1, 1, seconds, U64 - 1)


def prepare(d, tos, rtos):
    os.environ["LEAN_PATH"] = str(d)
    for mod in [
        "Simplex/Quorum",
        "Simplex/Vote",
        "Transfer/Rules",
        *(["Transfer/Settle"] if tos == SETTLEMENT else []),
        "Vectors",
        "Fees",
        "FeeOracle",
    ]:
        path = d / (mod + ".lean")
        path.parent.mkdir(exist_ok=True)
        if mod in ("Fees", "FeeOracle"):
            shutil.copy(ROOT / "check" / path.name, path)
        else:
            path.write_bytes(
                source(ROOT.parent / "tos", tos, f"formal/lean/{mod}.lean")
            )
        report = run(
            d, "lean", "-DwarningAsError=true", "-o", mod + ".olean", mod + ".lean"
        )
        if b"sorryAx" in report:
            raise ValueError("unproved declaration")
        if report:
            print(report.decode(), end="")
    fee_map.check(d)
    table = run(d, "lean", "--run", "Vectors.lean", "fees")
    if hashlib.sha256(table).hexdigest() != DIGEST:
        raise ValueError("review changed fee table before updating pin")
    for repo, commit in [("tos", tos), ("rtos", rtos)]:
        if source(ROOT.parent / repo, commit, "formal/vectors/fees.txt") != table:
            raise ValueError(f"{repo} fee table drift at {commit}")
    return table


def encode(row):
    return " ".join(map(str, row))


def check_output(rows, expected, data):
    seen = set()
    for line in data.decode("ascii").splitlines():
        k = int(line.split()[0])
        if k not in range(len(rows)) or k in seen:
            raise ValueError(f"extra or duplicate id {k}")
        if line != f"{k} {expected[k]}":
            raise ValueError(f"input {rows[k]} expected {expected[k]} got {line}")
        seen.add(k)
    if len(seen) != len(rows):
        raise ValueError(f"missing input {rows[min(set(range(len(rows))) - seen)]}")


def controls():
    valid = b"0 8 1 8\n"
    for case, raw, message in [
        ("amount", b"0 7 1 8\n", "expected"),
        ("split", b"0 8 2 8\n", "expected"),
        ("range", b"0 8 1 0\n", "expected"),
        ("missing", b"", "missing input"),
        ("duplicate", valid * 2, "duplicate id"),
        ("extra", valid + b"1 8 1 8\n", "extra"),
    ]:
        try:
            check_output(["test"], ["8 1 8"], raw)
        except ValueError as error:
            if message not in str(error):
                raise
            print("EXPECTED REJECTION", case, error)
        else:
            raise RuntimeError(f"accepted {case}")
    check_output(["test"], ["8 1 8"], valid)


def replay(d, tos, rtos):
    print("fee model sources", tos, rtos, flush=True)
    table = prepare(d, tos, rtos)
    rows, fixed = [], []
    for line in table.decode().splitlines():
        left, right = line.split(" : ")
        name, *args = left.split()
        rows.append((KINDS[name], *map(int, args), *((0,) if name == "rent" else ())))
        amount, *part = map(int, right.split())
        fixed.append(encode((amount, *(part or [0]), amount)))
    if Counter(row[0] for row in rows) != {0: 702, 1: 105, 2: 175}:
        raise ValueError("incomplete native corpus")
    rows.extend(limits())
    if len(rows) != 1049 or len(set(rows)) != len(rows):
        raise ValueError("duplicate or missing cases")
    oracle = subprocess.run(
        ["lean", "--run", "FeeOracle.lean"],
        cwd=d,
        check=True,
        input="".join(encode(row) + "\n" for row in rows),
        capture_output=True,
        text=True,
    )
    expected = oracle.stdout.splitlines()
    if len(expected) != len(rows) or expected[: len(fixed)] != fixed:
        raise ValueError("oracle count or native table mismatch")
    out = b""
    for start in range(0, len(rows), 256):
        args = [
            str(x)
            for k, row in enumerate(rows[start : start + 256], start)
            for x in (k, *row)
        ]
        out += run(d, ROOT / "bazel-bin/fee_replay/fee_replay", *args)
    check_output(rows, expected, out)
    over = sum(int(line.split()[-1]) == U64 + 1 for line in expected)
    print(
        f"Lean/RATOS {len(fixed)} fixed + {len(rows) - len(fixed)} extra, {over} above u64 PASS",
        hashlib.sha256(out).hexdigest(),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--main", action="store_true")
    args = parser.parse_args()
    controls()
    refs = [(TOS, RTOS)]
    if args.main:
        refs.append(
            tuple(
                run(ROOT.parent / r, "git", "rev-parse", "origin/main").decode().strip()
                for r in ("tos", "rtos")
            )
        )
    for pair in refs:
        with tempfile.TemporaryDirectory() as tmp:
            replay(Path(tmp), *pair)


if __name__ == "__main__":
    main()
