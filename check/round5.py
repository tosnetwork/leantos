"""Compare exact indexed observations for a path across independent machines."""

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from compare import ROOT, run
from round2 import RTOS, TOS

HERE = ROOT / "check/pool"
DIGEST = "a421035f7d195537348546dd975d57c5850e21f2d5a8535cb393b15723a99868"
BINARIES = {
    "TRANSFER_EMULATOR": "c85a87af951ea2a2301640587f3bd33df5dbf185b7b67cfb1bff6061e9160f63",
    "TRANSFER_CLI": "da8cd8698a0d3090d15556632eac2629d9b92bcde972b7fbca743f999589f23f",
    "TRANSFER_EXECUTOR": "2c55c8756a1f58632dadf6cb19b3ae06b76adbdb6ebfb19b1e445b39311c3df7",
}
LIMIT = 2**32
MAX = 2**120 - 1
START = [0, 0, 1, 0, 0]


def native(temp, main):
    data = (HERE / "vectors.json").read_bytes()
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise ValueError("pool projection drift")
    if "POOL_SOURCE" not in os.environ:
        if "POOL_LOG" in os.environ:
            raise ValueError("missing POOL_SOURCE")
        print(
            "SKIPPED fresh pool execution (set POOL_SOURCE per POOL.md). Checking frozen projection."
        )
        return json.loads(data)
    for name, pin in [("tos", TOS), ("rtos", RTOS)]:
        repo = Path(os.environ["FEE_" + name.upper()])
        if run(repo, "git", "rev-parse", "HEAD").decode().strip() != pin or run(
            repo, "git", "status", "--porcelain", "-uno"
        ):
            raise ValueError(f"expected clean {name} at {pin}")
        if (
            main
            and run(ROOT.parent / name, "git", "rev-parse", "origin/main")
            .decode()
            .strip()
            != pin
        ):
            raise ValueError(
                f"{name} main moved, review and repin before claiming parity"
            )
    print(
        run(
            os.environ["POOL_SOURCE"],
            "sha256sum",
            "--strict",
            "-c",
            HERE / "input.sha256",
        ).decode()
    )
    for name, digest in BINARIES.items():
        with open(os.environ[name], "rb") as f:
            if hashlib.file_digest(f, "sha256").hexdigest() != digest:
                raise ValueError(name)
    output = temp / "fresh"
    log = Path(os.environ.get("POOL_LOG", temp / "native.jsonl")).resolve()
    run(
        os.environ["FEE_TOS"],
        "uv",
        "run",
        "--frozen",
        "python",
        HERE / "native.py",
        output,
        log,
    )
    if output.read_bytes() != data or len(log.read_text().splitlines()) != 56:
        raise ValueError("native evidence changed")
    print(
        "PASS pool fresh 28 transactions per engine, including setup and alternative futures"
    )
    return json.loads(data)


def event(op, a=0, f=0, back=MAX, valid=1, x=1, y=2):
    return [op, a, f, back, valid, x, y, MAX, MAX, MAX, 1, 2]


def cases(data):
    for name, path in data.items():
        yield (
            name,
            START,
            [p[0] for p in path],
            [[i, *p[1]] for i, p in enumerate(path)],
        )
    for phase in range(3):
        for op, a, f in [
            (1, 1, 0),
            (2, 0, 0),
            (3, 9, 1),
            (4, 3, 1),
            (5, 0, 0),
            (6, 0, 0),
        ]:
            yield (
                f"edge/{phase}/{op}",
                [10, 1, 1, 1, phase],
                [event(op, a, f, valid=0), event(op, a, f)],
                None,
            )
    for a in [0, 1, 2, 3]:
        yield f"recovery/{a}", [10, 1, 1, 1, 2], [event(4, a, 2)] * 2, None
    for i, (start, row) in enumerate(
        [
            (START, event(1)),
            (START, event(2, 0, 1)),
            (START, event(2, 1)),
            (START, event(4, 1)),
            ([1, 0, 1, 0, 2], event(4, 3, 1)),
            ([10, 0, 1, 0, 0], event(3, 10, 1)),
            ([10, 0, 1, 0, 0], event(3, 1)),
            ([10, 0, 1, 0, 0], event(3, 0, 1)),
            ([MAX - 1, 0, 1, 0, 0], event(1, 1)),
            ([MAX, 0, 1, 1, 2], event(4, 2, 1)),
            ([1, LIMIT - 2, 1, 1, 0], event(1, 1)),
            ([0, 0, LIMIT - 2, 0, 0], event(2)),
            ([0, 0, LIMIT - 1, 0, 0], event(2)),
            ([5, LIMIT - 3, 1, 0, 0], event(3, 3, 1)),
            ([5, LIMIT - 4, 1, 0, 0], event(3, 3, 1)),
            ([5, LIMIT - 3, 1, 0, 0], event(2)),
        ]
    ):
        yield f"limit/{i}", start, [row, row], None
    rows = [event(1, 10), event(2, x=1, y=1), event(2, back=9), event(2), event(1, 1)]
    for op, a, f in [(2, 0, 0), (3, 1, 1)]:
        rows.extend(
            event(op, a, f, x=x, y=y) for x, y in [(1, 3), (2, 3), (3, 1), (3, 2)]
        )
    rows.extend([event(3, 1, 1, x=3, y=4), event(5), event(5), event(2, x=4, y=5)])
    yield "history", START, rows, None


def compare(key, expected, actual):
    if expected != actual:
        raise ValueError(f"{key}: expected {expected}, got {actual}")


def controls():
    good = [[0, 1, 10, 1, 1, 0, 0, 0, 11]]
    bad = [[], good * 2, good + [[1, *good[0][1:]]]]
    for i in range(9):
        row = good[0].copy()
        row[i] += 1
        bad.append([row])
    for changed in bad:
        try:
            compare("control", good, changed)
        except ValueError:
            continue
        raise ValueError("corruption accepted")
    compare("restore", good, good)


def check(temp, main):
    paths = list(cases(native(temp, main)))
    for name in ["Pool.lean", "Oracle.lean"]:
        shutil.copy(HERE / name, temp)
    lean = ["lean", "-DwarningAsError=true"]
    audit = run(temp, *lean, "-o", "Pool.olean", "Pool.lean").decode()
    print(audit)
    if audit.count("depends on axioms: [propext, Classical.choice, Quot.sound]") != 8:
        raise ValueError("unexpected Lean assumptions")
    commands = [
        " ".join(map(str, [*s, len(rows), *(v for row in rows for v in row)]))
        for _, s, rows, _ in paths
    ]
    result = subprocess.check_output(
        [*lean, "--run", "Oracle.lean"],
        cwd=temp,
        env=dict(os.environ, LEAN_PATH=str(temp)),
        input="\n".join(commands) + "\n",
        text=True,
    )
    lines = iter(result.splitlines())
    total = accepted = 0
    digest = hashlib.sha256()
    for (key, _, rows, expected), cmd in zip(paths, commands, strict=True):
        model = [list(map(int, next(lines).split())) for _ in rows]
        raw = run(ROOT, ROOT / "bazel-bin/pool_replay/pool_replay", *cmd.split())
        compare(key, "".join(" ".join(map(str, r)) + "\n" for r in model), raw.decode())
        if expected is not None:
            compare(key, expected, model)
        if key == "history":
            compare(
                key, [1, 0, 0, 1, 1] + [0] * 8 + [1, 1, 0, 0], [r[1] for r in model]
            )
        digest.update(key.encode() + b" " + cmd.encode() + b"\n" + raw)
        total += len(rows)
        accepted += sum(r[1] for r in model)
    compare("extra row", None, next(lines, None))
    print(
        f"PASS pool {len(paths)} paths, {total} rows ({accepted} accepted), 12 controls, sha256 {digest.hexdigest()}"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--main", action="store_true")
    controls()
    with tempfile.TemporaryDirectory() as d:
        check(Path(d), parser.parse_args().main)
