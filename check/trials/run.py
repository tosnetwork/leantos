"""Reproduce intermediate and terminal plain-send records with both native settlement modules."""

import argparse
import os
import re
import shutil
import subprocess
import tempfile
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
TOS = "16edc478a5eb4e8e3798b78f9c14747a661e943d"
RTOS = "5a10448eb10895ee9e9d19987313ad5a11c466d2"
BASE_TOS = "8498c70b64f95099243a2f862ee83d38ae527be9"
BASE_RTOS = "bf13fae23502ea373102d1d5ec77c9316119e273"
PROOFS = [
    "splitStep",
    "fields",
    "retryIff",
    "retryState",
    "retryPrefix",
    "stopped",
    "noResult",
    "first",
    "reading",
    "lossless",
    "selectionIff",
    "examples",
]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(d, *args, data=b""):
    return subprocess.run(
        args, cwd=d, input=data, check=True, stdout=subprocess.PIPE
    ).stdout


def source(repo, rev, path):
    return run(repo, "git", "show", f"{rev}:{path}")


def requests():
    # 1024 marks no root. A root of width zero is packable.
    miss = (1, 1, 1, 1024)
    huge = 2**64 - 1
    cases = [
        (1, 1, 1, 0),
        (1, 1, 1, 5),
        (1, 1, 1, 63),
        (1, 1, 1, 64),
        (1, 1, 1, 1023),
        (3, 2, 1, 1),
        (9, 1, 1, 1024),
        (0, 65, 0, 0),
        (0, 0, 3, 0),
        (0, 0, 0, 0),
        (8, 64, 2, 0),
        (huge, huge, huge, 0),
        (0, 0, 0, 1024),
        miss,
    ]
    prices = [
        (0, 0, 0, 0),
        (0, 0, 262144, 32768),
        (1, 65535, 262143, 65535),
        (2**62 - 1, 2**48 - 1, 2**48 - 1, 65535),
    ]
    amounts = [
        (0, 0),
        (1, 1),
        (3, 4),
        (4, 4),
        (11, 12),
        (12, 12),
        (16, 12),
        (100, 12),
        (2**121 - 1, 2**120 - 1),
    ]
    limits = [(8, 64, 2, 3, 64), (8192, 2**21, 2, 8193, 2**21 + 1023)]
    follow = (2, 2, 1, 5)
    for mode, (bal, value), price, limit, n, x in product(
        range(4), amounts, prices, limits, range(3), cases
    ):
        seq = [miss] * n + [x] + [follow] * (2 - n)
        yield (mode, bal, value, *price, *limit, *(v for layout in seq for v in layout))


def inputs():
    rows = list(dict.fromkeys(requests()))
    return b"".join(
        (" ".join(map(str, (i, *row))) + "\n").encode() for i, row in enumerate(rows, 1)
    )


def audit_rows(data, expected):
    lines = data.splitlines()
    keys = Counter()
    outcomes = Counter()
    index = 1
    pos = 0
    for line in lines:
        values = list(map(int, line.split()))
        require(len(values) == 32 and values[:2] == [index, pos], "trace key or width")
        raw = values[15] if values[13] else 99
        keys[index] += 1
        outcomes[pos, raw] += 1
        if raw == 99 and pos < 2:
            pos += 1
        else:
            index += 1
            pos = 0
    require(
        index == expected + 1 and pos == 0 and len(keys) == expected, "incomplete trace"
    )
    require(
        set(outcomes) == set(product(range(3), (0, 37, 40, 47, 99))), "missing outcomes"
    )
    print(
        "Requests",
        expected,
        "rows",
        len(lines),
        "positions and outcomes",
        len(outcomes),
    )


def equal(actual, expected):
    require(actual == expected, "trace differs")


def controls(expected):
    a, b, rest = expected.split(b"\n", 2)
    for edit in (
        a + b"0\n" + b + b"\n" + rest,
        b + b"\n" + rest,
        a + b"\n" + expected,
        expected + a + b"\n",
        b + b"\n" + a + b"\n" + rest,
    ):
        try:
            equal(edit, expected)
        except ValueError as exc:
            if str(exc) == "trace differs":
                continue
            raise
        raise ValueError("accepted corrupt trace")


def compile_lean(d, name):
    out = run(
        d, "lean", "-j1", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"
    ).decode()
    require("sorryAx" not in out, name)
    return out


def prove(d, repo):
    (d / "Transfer").mkdir()
    for mod in ("Rules", "Conservation", "Settle", "Attempt", "Printed"):
        name = "Transfer/" + mod
        (d / (name + ".lean")).write_bytes(
            source(repo, TOS, "formal/lean/" + name + ".lean")
        )
        compile_lean(d, name)
    for name in ("Division", "Layouts"):
        shutil.copy(HERE.parent / "printer" / (name + ".lean"), d)
        compile_lean(d, name)
    for name in ("TrialTrace", "Replay"):
        shutil.copy(HERE / (name + ".lean"), d)
    log = compile_lean(d, "TrialTrace")
    audited = re.findall(
        r"^'TrialTrace\.(\w+)' (?:depends on axioms: \[propext(?:, Classical.choice)?(?:, Quot.sound)?\]|does not depend on any axioms)$",
        log,
        re.MULTILINE,
    )
    require(audited == PROOFS, "unexpected proof inventory")
    print("Audited", len(audited), "theorems")


def proof_controls(d):
    """Require the changed computation to break its own proof and a concrete case."""
    original = (d / "TrialTrace.lean").read_text()
    mutations = [
        (
            "r, f, x.cells, x.bits⟩\n\ndef complete",
            "r, f, x.bits, x.cells⟩\n\ndef complete",
            "reading",
        ),
        ("[x.bits, root]", "[x.bits, root + 1]", "splitStep"),
        (
            "x r, none, i.b, none⟩",
            "x r, none, {i.b with skipped := 1}, none⟩",
            "fields",
        ),
        ("if row.ending.isNone", "if row.ending.isSome", "first"),
    ]
    for before, after, name in mutations:
        require(original.count(before) == 1, before)
        path = d / "Changed.lean"
        path.write_text(original.replace(before, after))
        trial = subprocess.run(
            ["lean", "-j1", "-DwarningAsError=true", path.name],
            cwd=d,
            capture_output=True,
            check=False,
            text=True,
        )
        require(
            trial.returncode == 1
            and "proved that the proposition" in trial.stdout
            and "is false" in trial.stdout,
            name,
        )
        for proof in (name, "examples"):
            require(
                any(
                    line.startswith(f"'TrialTrace.{proof}' depends on axioms: [")
                    and "sorryAx" in line
                    for line in trial.stdout.splitlines()
                ),
                proof,
            )
        print("Rejected mutation", name)


def build(d, lang):
    if lang == "C++":
        shutil.copy(HERE / "native.cpp", d)
        run(
            d,
            "g++",
            "-std=c++20",
            "-Wall",
            "-Wextra",
            "-Werror",
            "native.cpp",
            "-o",
            "cpp",
        )
        return "./cpp"
    shutil.copy(HERE / "native.rs", d)
    run(d, "rustc", "--edition=2021", "-Dwarnings", "native.rs", "-o", "rs")
    return "./rs"


def native(d, args, data, expected):
    sources = [
        ("C++", args.tos, TOS, "crypto/block/send-settlement.h", "send-settlement.h"),
        ("Rust", args.rtos, RTOS, "executor/src/settlement.rs", "settlement.rs"),
    ]
    if args.baseline:
        sources.extend(
            (lang, repo, rev, path, dest)
            for (lang, repo, _, path, dest), rev in zip(
                sources[:2], (BASE_TOS, BASE_RTOS), strict=True
            )
        )
    for lang, repo, revision, path, dest in sources:
        original = source(repo, revision, path)
        if revision in (TOS, RTOS):
            # Change just the root contribution. The programs must still run.
            old, new = (
                (b"checked_add(e.cells, 1,", b"checked_add(e.cells, 2,")
                if lang == "C++"
                else (
                    b"unpacked.cells.checked_add(1)",
                    b"unpacked.cells.checked_add(2)",
                )
            )
            require(original.count(old) == 1, "packing mutation")
            (d / dest).write_bytes(original.replace(old, new))
            changed = run(d, build(d, lang), data=data)
            require(
                len(changed.splitlines()) == len(expected.splitlines()),
                "mutant row count",
            )
            for copy, ref in zip(
                changed.splitlines(), expected.splitlines(), strict=True
            ):
                if copy != ref:
                    a, b = copy.split(), ref.split()
                    require(
                        a[:15] == b[:15]
                        and b[15] == b"0"
                        and int(a[21]) == int(b[21]) + 1,
                        "unexpected mutation",
                    )
                    break
            else:
                raise ValueError("unobserved root change")
        (d / dest).write_bytes(original)
        equal(run(d, build(d, lang), data=data), expected)
        print(lang, revision[:8], "matched")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tos", required=True, type=Path)
    parser.add_argument("--rtos", required=True, type=Path)
    parser.add_argument(
        "--baseline",
        action="store_true",
        help="Also rebuild the earlier native revisions",
    )
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        os.environ["LEAN_PATH"] = tmp
        prove(d, args.tos)
        proof_controls(d)
        data = inputs()
        require(
            sha256(data).hexdigest()
            == "f560d7dbd2ce1256f07a919b4702ac02d086de8d0b5afc944763703f7c2939b6",
            "request population",
        )
        print("Input digest", sha256(data).hexdigest())
        expected = run(
            d, "lean", "-j1", "-DwarningAsError=true", "--run", "Replay.lean", data=data
        )
        audit_rows(expected, data.count(b"\n"))
        print("Output digest", sha256(expected).hexdigest())
        require(
            sha256(expected).hexdigest()
            == "8b61a6764f92dfc909124e7127c722287a92ed627da23a94a271f32a6871adaa",
            "trace digest",
        )
        controls(expected)
        native(d, args, data, expected)


if __name__ == "__main__":
    main()
