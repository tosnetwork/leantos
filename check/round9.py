"""Two independent committees. Native gates and model-only window decisions."""

import argparse
import hashlib
import subprocess
import tempfile
from pathlib import Path

import round8
from compare import ROOT, compare, controls, parse, run
from round2 import RTOS, TOS

HERE = ROOT / "check/handover"


def replay(d, tos, rtos):
    round8.build(d, tos, rtos)
    c = d / "cert"
    (c / "Handover.lean").write_bytes((HERE / "Handover.lean").read_bytes())
    report = run(
        c, "lean", "-DwarningAsError=true", "-o", "Handover.olean", "Handover.lean"
    )
    if b"sorryAx" in report or report.count(b"'Handover.") != 12:
        raise ValueError(report)
    print(report.decode())

    def feed(data, *cmd):
        return subprocess.check_output(cmd, cwd=c, input=data)

    def encode(rows):
        return "".join(" ".join(map(str, row)) + "\n" for row in rows).encode()

    rows = [
        (4 * j + n, 3, 5, *ws, n, *range(n))
        for j, ws in enumerate([(3, 1, 1), (1, 2, 2)])
        for n in range(4)
    ]
    certs = encode(rows)
    oracle = parse("Lean", feed(certs, "lean", "--run", "Oracle.lean"))
    if set(oracle) != set(range(8)):
        raise ValueError(oracle)
    for engine in ["cpp", "portable", "rust"]:
        compare(engine, feed(certs, c / engine), oracle)
    # Baseline plus one change at a time. The last two windows stall and recover.
    base = [2, 1, 9, 4, 3, 1, 2, 1, 8]
    changes = [
        {0: 0},
        {0: 1},
        {1: 0},
        {2: 8},
        {2: 10},
        {3: 3},
        {3: 5},
        {4: 0},
        {4: 1},
        {4: 2},
        {5: 0},
        {6: 3},
        {7: 2},
        {6: 2**32 - 1, 7: 2**32 - 1, 8: 2**32 - 1},
        {0: 3},
        {8: 9},
        {8: 7},
        {},
    ]
    cases = [
        (i, *(edit.get(j, v) for j, v in enumerate(base)))
        for i, edit in enumerate(changes)
    ]
    data = encode(cases)
    lean = feed(data, "lean", "-DwarningAsError=true", "--run", HERE / "Oracle.lean")
    binary = ROOT / "bazel-bin/handover_replay/handover_replay"
    actual = b"".join(run(c, binary, *map(str, row)) for row in cases)
    if actual != lean:
        raise ValueError((actual, lean))
    for row, line in zip(cases, lean.splitlines(), strict=True):
        i, boundary, admitted, ready, done = map(int, line.split())
        if (i, boundary, ready, done) != (
            row[0],
            int(oracle[row[1]] % 2 == 0 and oracle[row[1]] > 0),
            int(oracle[4 + row[5]] % 2 == 0 and oracle[4 + row[5]] > 0),
            int(i in (14, 15, 17)),
        ) or admitted != int(i >= 7):
            raise ValueError(row)
    print(
        "PASS handover 8 native gates 18 model windows",
        hashlib.sha256(certs + data + actual).hexdigest(),
        tos,
        rtos,
    )


if __name__ == "__main__":
    controls()
    parser = argparse.ArgumentParser()
    parser.add_argument("--main", action="store_true")
    refs = [(TOS, RTOS)]
    if parser.parse_args().main:
        tips = tuple(
            run(ROOT.parent / r, "git", "rev-parse", "origin/main").decode().strip()
            for r in ["tos", "rtos"]
        )
        if tips not in refs:
            refs.append(tips)
    for pair in refs:
        with tempfile.TemporaryDirectory() as tmp:
            replay(Path(tmp), *pair)
