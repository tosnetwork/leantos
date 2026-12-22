"""Codepage zero dispatch and arithmetic and stack projections."""

import argparse
import base64
import bisect
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path

from compare import ROOT, compare, controls, parse, run, source
from native_scope import reviewed
from round2 import RTOS, TOS
from round5 import BINARIES
from round11 import VM

HERE = ROOT / "check/vm"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def context(row, version):
    op, x, y, n, null, budget = row
    code = bytes.fromhex("b5ee9c72010101010003000002") + bytes([op % 256])
    stack = [{"type": "int", "value": str(i)} for i in [x, y]]
    if op >= 256:
        # Tag each slot with its top-relative index. Wire order is bottom first.
        n = x
        stack = [{"type": "int", "value": str(i)} for i in reversed(range(n))]
    if null:
        stack[1] = {"type": "null"}
    return {
        "code": base64.b64encode(code).decode(),
        "global_version": version,
        "stack": stack[:n],
        "gas": {"max": budget, "limit": budget},
    }


def registry(d, rev):
    for name in ["cp0_table.rs", "opcode_table.rs"]:
        (d / name).write_bytes(
            source(ROOT.parent / "rtos", rev, "vm/src/executor/engine/" + name)
        )
    (d / "table.rs").write_bytes((HERE / "table.rs").read_bytes())
    run(d, "rustc", "--edition=2021", "-O", "table.rs", "-o", "table")
    results = subprocess.run([d / "table"], check=True, capture_output=True)
    if results.stdout != (HERE / "ranges.tsv").read_bytes():
        raise ValueError("Rust registry")
    return list(map(int, results.stderr.splitlines()))


def rows():
    intervals = [
        line.split() for line in (HERE / "ranges.tsv").read_text().splitlines()
    ]
    starts = [int(row[0], 16) for row in intervals]
    for start, row in zip(starts, intervals, strict=True):
        for version in (16, 17, max(int(row[3]) - 1, 0)):
            for bits in (1, 8, 16, 24):
                unit = 2 ** (24 - bits)
                padded = start - start % unit
                _, a, b, v = intervals[bisect.bisect_right(starts, padded) - 1]
                yield (0, int(a), int(v), version, int(b), bits)
    for op in (160, 168):
        for x, y, n, null in [
            (0, 0, 0, 0),
            (1, 0, 1, 0),
            (1, 0, 2, 1),
            (0, 0, 2, 0),
            (2, 3, 2, 0),
            (65535, 65535, 2, 0),
        ]:
            for g in (1, 17, 18, 22, 23, 67, 68, 1000):
                yield op, x, y, n, null, g

    for op in range(64):
        if op in (16, 17):
            continue
        for n in range(18):
            for g in (1, 17, 18, 22, 23, 67, 68, 1000):
                yield 256 + op, n, 0, 0, 0, g


def original(d, cli, rust):
    tos = Path(os.environ["FEE_TOS"])
    rtos = Path(os.environ["FEE_RTOS"])
    for folder, count, pin in [
        (
            tos / "test/conformance/vectors/vm/fixtures",
            171253,
            "0ff556f637b5b3e96536977f898596406628eb87e88089c933bf1cf139fe58d0",
        ),
        (
            rtos / "vm/tests/data/conformance/vm/fixtures",
            10290,
            "83736045f8d80af4fc9f20d7b9e3c9f575c804d0bf3ef0e1149ae0cb35d1da83",
        ),
    ]:
        if (
            digest(
                "".join(
                    f.name + digest(f.read_bytes())
                    for f in sorted(folder.glob("*.json*"))
                ).encode()
            )
            != pin
        ):
            raise ValueError(folder)
        for bin in [cli, rust]:
            result = run(
                d,
                "python3",
                tos / "test/conformance/runner/conformance.py",
                "run",
                "--target",
                bin,
                "--harness",
                "vm",
                *sorted(folder.glob("*.jsonl")),
            )
            if (
                result.decode().strip()
                != f"compared {count}, equal {count}, mismatched 0, refused 0, skipped 0"
            ):
                raise ValueError(result[:256])
            print("PASS corpus", bin.name, count, flush=True)


def native(d, body, expected):
    cli = Path(os.environ["TRANSFER_CLI"])
    rust = Path(os.environ["ELECTOR_VM"])
    table = cli.parents[2] / "crypto/pq/test-vm-opcode-table"
    for binary, pin in [
        (cli, BINARIES["TRANSFER_CLI"]),
        (rust, VM),
        (table, "e126d5a22123e39e33e950720464190aefd2d6e60aecd7068570f9828c53b8f2"),
    ]:
        if digest(binary.read_bytes()) != pin:
            raise ValueError(binary)
    if run(d, table) != (HERE / "ranges.tsv").read_bytes():
        raise ValueError("C++ registry")
    for v in (16, 17):
        data = "".join(json.dumps(context(row, v)) + "\n" for row in body).encode()

        def feed(binary, data=data):
            return [
                json.loads(x)
                for x in subprocess.check_output(
                    [binary, "vm"], input=data, cwd=d
                ).splitlines()
            ]

        for key, c, r in zip(range(9072, 18096), feed(cli), feed(rust), strict=True):
            shuffle = key >= 9168
            base = key * 1000 if shuffle else key
            val, rest = divmod(expected[base], 10000)
            stack = (
                [str(expected[base + j]) for j in range(val, 0, -1)]
                if shuffle
                else [str(val)]
            )
            gas, code = divmod(rest, 100)
            if c != r or (
                c["exit_code"],
                c["gas_used"],
                c["committed"],
                c["stack"],
            ) != (-14 if code == 14 else code, gas, code == 0, stack):
                raise ValueError((key, body[key - 9072], c, r, expected[base], stack))
    print("PASS VM 192 native arithmetic calls per client")
    print("PASS VM 17856 native shuffle calls per client")
    original(d, cli, rust)


def main(d):
    parser = argparse.ArgumentParser()
    parser.add_argument("--main", action="store_true")
    controls()
    refs = [(TOS, RTOS)]
    if parser.parse_args().main:
        tips = tuple(
            run(ROOT.parent / r, "git", "rev-parse", "origin/main").decode().strip()
            for r in ["tos", "rtos"]
        )
        if tips not in refs:
            if not reviewed(*tips):
                raise ValueError(tips)
            refs.append(tips)
    os.environ["LEAN_PATH"] = str(d)
    (d / "Machine.lean").write_bytes((HERE / "Machine.lean").read_bytes())
    log = run(d, "lean", "-DwarningAsError=true", "-o", "Machine.olean", "Machine.lean")
    if b"sorryAx" in log or log.count(b"'Machine.") != 11:
        raise ValueError(log)
    print(log.decode())
    inputs = list(rows())
    # Truncating ADD (0xa0) to one bit selects 0x800000, with a 16-bit charge.
    if (0, 1, 0, 16, 16, 1) != inputs[
        [line[:6] for line in (HERE / "ranges.tsv").read_text().splitlines()].index(
            "a00000"
        )
        * 12
    ]:
        raise ValueError("short prefix was not zero padded")
    lines = [" ".join(map(str, [i, *row])) for i, row in enumerate(inputs)]
    data = ("\n".join(lines) + "\n").encode()
    raw = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", HERE / "Oracle.lean"],
        input=data,
        cwd=d,
    )
    expected = parse("Lean", raw)
    keys = set(range(9168))
    for i in range(9168, 18096):
        size = expected[i * 1000] // 10000
        if size > 18:
            raise ValueError("stack width")
        keys.update(range(i * 1000, i * 1000 + size + 1))
    if len(inputs) != 18096 or set(expected) != keys:
        raise ValueError("coverage")
    binary = ROOT / "bazel-bin/tvm_replay/tvm_replay"
    out = b"".join(
        run(d, binary, *" ".join(lines[i : i + 250]).split())
        for i in range(0, len(lines), 250)
    )
    compare("Rattle", out, expected)
    for pair in refs:
        if registry(d, pair[1]) != [expected[i] for i in range(9072)]:
            raise ValueError(pair)
        print(
            "PASS CP0 756 ranges 9072 dispatches 96 arithmetic 8928 shuffle rows",
            *pair,
            digest(data + raw),
        )
    if "ELECTOR_VM" in os.environ:
        native(d, inputs[9072:], expected)
    else:
        print("SKIPPED native VM")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp))
