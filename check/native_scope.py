"""Explicit reviewed trees and independently pinned executor builds."""

import hashlib
import json
import os
from pathlib import Path

from compare import ATTEMPT_TREES, PRINTED, ROOT, run, tos_tree

SETTLEMENT = "73a5562b33e28f5251b13fcdd25ba332fc3c85ff"
RUST_BASE = "44ef248666a7de7a61e2ea2ca6c1f11cdd6ebcfc"
BUILDS = json.loads(Path(__file__).with_name("executor-builds.json").read_text())


def tree(rev):
    return (
        run(ROOT.parent / "rtos", "git", "rev-parse", rev + "^{tree}").decode().strip()
    )


def reviewed(tos, rtos):
    accepted = tos == SETTLEMENT or tos_tree(ROOT.parent / "tos", tos) in (
        PRINTED,
        *ATTEMPT_TREES,
    )
    return accepted and (rtos == RUST_BASE or tree(rtos) in BUILDS)


def engines(rev):
    key = tree(rev)
    tools = Path(os.environ["RATOS_MAIN_TOOLS"]).resolve() / key
    variables = {"TRANSFER_EXECUTOR": "txn_execute", "BLOCK_RUST": "block_conformance"}
    if set(BUILDS[key]) != set(variables.values()):
        raise ValueError("missing reviewed executor")
    for var, name in variables.items():
        file = tools / name
        digest = hashlib.sha256(file.read_bytes()).hexdigest()
        if digest != BUILDS[key][name]:
            raise ValueError(file)
        print("Main engine", key, var, digest, flush=True)
        os.environ[var] = str(file)
    return BUILDS[key]
