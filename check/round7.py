"""Offline full-block execution and authenticated receipt projection."""

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

import block_intake
from compare import ROOT, run, source
from native_scope import reviewed
from round2 import RTOS, TOS
from round5 import BINARIES

HERE = ROOT / "check/block"
PINS = {
    "BLOCK_EXPORT": "de5bf4f7d0e1e242856b4bcd0725769f21e11286cf5c39cafb992cfb551ce130",
    "BLOCK_RUST": "bee943f71aff1a2bd41fb5f6af08aaec0c31d69a72e8bd2fc7c9881578c8097e",
    "TRANSFER_CLI": BINARIES["TRANSFER_CLI"],
}


def native(temp, main):
    tos = Path(os.environ["FEE_TOS"])
    tips = []
    for name, rev in [("tos", TOS), ("rtos", RTOS)]:
        repo = Path(os.environ["FEE_" + name.upper()])
        if run(repo, "git", "rev-parse", "HEAD").decode().strip() != rev or run(
            repo, "git", "status", "--porcelain", "-uno"
        ):
            raise ValueError(name)
        if main:
            tip = run(repo, "git", "rev-parse", "origin/main")
            if tip != run(ROOT.parent / name, "git", "rev-parse", "origin/main"):
                raise ValueError("main refs disagree")
            tips.append(tip.decode().strip())
    if main and tuple(tips) != (TOS, RTOS) and not reviewed(*tips):
        raise ValueError("review new block revisions")
    for key, digest in PINS.items():
        if hashlib.sha256(Path(os.environ[key]).read_bytes()).hexdigest() != digest:
            raise ValueError(key)
    out = Path(os.environ.get("BLOCK_LOG", temp / "effects")).resolve()
    out.mkdir()
    run(tos, "uv", "run", "--frozen", "python", HERE / "native.py", out)
    data = (out / "expected.json").read_bytes()
    if (
        hashlib.sha256(data).hexdigest()
        != "92b7dab827416dd27f4a4466cb52b437b8670dd4e6f15ab18d6e3bd7fb40cf14"
    ):
        raise ValueError("receipt projection changed")
    return json.loads(data)


def controls():
    first = [1, 3, 4, 5, 6, 7, 8, 0, 0, 0, 0, 0]
    second = [1, 4, 9, 6, 10, 11, 1, 1, 9, 0, 0, 0]
    for k in (1, 3, 5):
        bad = second.copy()
        bad[k] = 0
        yield (
            f"broken/{k}",
            (
                [1, 2, 0, 2, *first, *bad],
                [
                    [0, 0, 6, 4, 8, 0, 0, 0, 0, 0, 0],
                    [1, 8, 10, 9, 8, 1, 9, 0, 0, 0, 0],
                    [8, 1, 0, 0, 0],
                ],
            ),
        )


def equal(key, want, got):
    if not want or want != got:
        raise ValueError(f"{key}: {want} vs {got}")


def intake(d, lean):
    # Same Transfer.Rules revision as the public Lean inventory.
    rules = "Transfer/Rules.lean"
    (d / "Transfer").mkdir()
    (d / rules).write_bytes(source(ROOT.parent / "tos", TOS, "formal/lean/" + rules))
    log = run(d, *lean, "-o", "Transfer/Rules.olean", rules)
    if b"sorryAx" in log:
        raise ValueError(log)
    out = subprocess.check_output(
        [*lean, HERE / "Intake.lean"], cwd=d, env=dict(os.environ, LEAN_PATH=str(d))
    ).decode()
    block_intake.check(out)
    print(out, end="")


def replay(d, main):
    for file in ("Block.lean", "Oracle.lean"):
        shutil.copy(HERE / file, d)
    lean = ["lean", "-DwarningAsError=true"]
    proofs = run(d, *lean, "-o", "Block.olean", "Block.lean")
    if proofs.count(b"depends on axioms:") != 5 or b"sorryAx" in proofs:
        raise ValueError(proofs)
    print(proofs.decode())
    intake(d, lean)
    good = [[0, 1, 2, 3, 4]]
    for bad in [[], good * 2, good + [[1, 2]], [[0, 1, 2, 3, 5]]]:
        try:
            equal("failure-control", good, bad)
        except ValueError:
            continue
        raise ValueError("unexpected success")
    equal("restored", good, good)
    cases = native(d, main)
    cases.update(controls())
    inputs = [" ".join(map(str, cmd)) for cmd, _ in cases.values()]
    answers = iter(
        subprocess.check_output(
            [*lean, "--run", "Oracle.lean"],
            cwd=d,
            env=dict(os.environ, LEAN_PATH=str(d)),
            input="\n".join(inputs) + "\n",
            text=True,
        ).splitlines()
    )
    digest = hashlib.sha256()
    for (key, (cmd, expected)), text in zip(cases.items(), inputs, strict=True):
        model = [list(map(int, next(answers).split())) for _ in expected]
        raw = run(d, ROOT / "bazel-bin/block_replay/block_replay", *text.split())
        equal(key, expected, model)
        equal(
            key, expected, [list(map(int, line.split())) for line in raw.splitlines()]
        )
        digest.update(key.encode() + raw)
    if next(answers, None) is not None or len(cases) != 395:
        raise ValueError("coverage")
    print(
        "PASS blocks 366 accepted 26 rejected 576 transactions 112 outputs 79 dependencies 3 rollback controls",
        digest.hexdigest(),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--main", action="store_true")
    with tempfile.TemporaryDirectory() as temp:
        replay(Path(temp), parser.parse_args().main)
