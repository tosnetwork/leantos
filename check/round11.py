"""Run isolated elector functions on the two native TVMs."""

import argparse
import base64
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path

from compare import ROOT, controls, run
from native_scope import reviewed
from round2 import RTOS, TOS
from round5 import BINARIES

HERE = ROOT / "check/elector"
PIN = "3a63bd9e4c741768fa4bf649c163441292c732d23f9f2a7f77b52df5086a2093"
VM = "1689cc96d37788580200e03fbc62a30f877dcfdfa04ab79d4c5a3d4fc07d0cf2"


def cases():
    for a, b in [
        (0, 0),
        (4, 4),
        (5, 4),
        (5, 5),
        (100, 50),
        (101, 100),
        (120, 60),
        (105, 200),
        (9, 11),
        (7, 8),
    ]:
        for limit in (1, 2):
            for factor in (65536, 98304, 131072, 262144):
                yield (a, b, 1, 2, factor, limit, 0, 7, 20, 0)
    for ta, tb in [(2, 1), (1, 1), (1, 2), (2**31, 2**31 - 1)]:
        for t, active in [(19, 0), (20, 1), (20, 0), (21, 0)]:
            yield (25, 25, ta, tb, 65536, 1, 5, 0, t, active)
    for floor in (159, 160, 161):
        for p in (0, 1, 3, 2**32 - 1):
            yield (120, 60, 1, 2, 131072, 2, floor, p, 20, 0)

    # Reinvest both matured balances in a second election.
    yield (120, 60, 1, 2, 131072, 2, 0, 7, 21, 0)
    yield (124, 62, 2, 1, 131072, 2, 0, 9, 20, 0)


def native(d, rows, expected):
    exe = Path(os.environ["TRANSFER_CLI"])
    build = exe.parents[2]
    run(d, "python3", HERE / "compile.py", os.environ["FEE_TOS"], build, d)
    code = (d / "probe.boc").read_bytes()
    if hashlib.sha256(code).hexdigest() != PIN:
        raise ValueError("elector code drift")

    def context(row):
        return (
            json.dumps(
                {
                    "code": base64.b64encode(code).decode(),
                    "gas": {"max": 5000000, "limit": 5000000},
                    "global_version": 17,
                    "stack": [{"type": "int", "value": str(i)} for i in (*row, 0)],
                }
            )
            + "\n"
        )

    data = "".join(map(context, [*rows, (*rows[-1][:-1], 2)])).encode()

    def execute(path, digest):
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(path)
        out = subprocess.check_output([path, "vm"], input=data, cwd=d)
        return [json.loads(line) for line in out.splitlines()]

    cpp = execute(exe, BINARIES["TRANSFER_CLI"])
    rust = execute(Path(os.environ["ELECTOR_VM"]), VM)
    failure = cpp.pop()
    if (
        failure != rust.pop()
        or failure["exit_code"] != 86
        or failure["committed"]
        or failure["c4_hash"] is not None
        or failure["c5_hash"] is not None
    ):
        raise ValueError(failure)
    print("PASS elector rollback 86")
    if tuple(expected[-2][5:7]) != rows[-1][:2]:
        raise ValueError("second election inputs")
    for row, goal, c, r in zip(rows, expected, cpp, rust, strict=True):
        if (
            c != r
            or c["exit_code"] != 0
            or not c["committed"]
            or list(map(int, c["stack"])) != goal
        ):
            raise ValueError((row, goal, c, r))
    print(
        "PASS elector native",
        len(rows),
        "dual VM calls",
        hashlib.sha256(json.dumps(cpp, sort_keys=True).encode()).hexdigest(),
    )


def main(d):
    controls()
    parser = argparse.ArgumentParser()
    parser.add_argument("--main", action="store_true")
    if parser.parse_args().main:
        tips = tuple(
            run(ROOT.parent / r, "git", "rev-parse", "origin/main").decode().strip()
            for r in ["tos", "rtos"]
        )
        if tips != (TOS, RTOS) and not reviewed(*tips):
            raise ValueError(tips)
        print("elector source pair", *tips)
    rows = list(cases())
    if len(set(rows)) != 110:
        raise ValueError("case coverage")
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows).encode()
    os.environ["LEAN_PATH"] = str(d)
    (d / "Elector.lean").write_bytes((HERE / "Elector.lean").read_bytes())
    log = run(d, "lean", "-DwarningAsError=true", "-o", "Elector.olean", "Elector.lean")
    if b"sorryAx" in log or log.count(b"'Elector.") != 13:
        raise ValueError(log)
    print(log.decode())
    expected = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", HERE / "Oracle.lean"],
        cwd=d,
        input=data,
    )
    binary = ROOT / "bazel-bin/elector_replay/elector_replay"
    actual = b"".join(run(d, binary, *map(str, row)) for row in rows)
    if actual != expected:
        raise ValueError("Rattle replay")
    goals = [list(map(int, line.split())) for line in expected.splitlines()]
    print(
        "PASS elector",
        len(goals),
        "model rows",
        hashlib.sha256(data + actual).hexdigest(),
    )
    if "ELECTOR_VM" in os.environ:
        native(d, rows, goals)
    else:
        print("SKIPPED native elector")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp))
