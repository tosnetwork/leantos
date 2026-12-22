"""Repeat pool and block execution on reviewed RTOS production changes."""

import os
import tempfile
from pathlib import Path

import round5
import round7
from compare import ROOT, run
from native_scope import RUST_BASE, engines, reviewed


def main():
    tos, rtos = [
        run(ROOT.parent / r, "git", "rev-parse", "origin/main").decode().strip()
        for r in ("tos", "rtos")
    ]
    if rtos == RUST_BASE:
        return
    if not reviewed(tos, rtos):
        raise ValueError((tos, rtos))
    if not os.environ.get("POOL_SOURCE"):
        raise ValueError("missing native corpus")
    pins = engines(rtos)
    round5.BINARIES["TRANSFER_EXECUTOR"] = pins["txn_execute"]
    round7.PINS["BLOCK_RUST"] = pins["block_conformance"]
    for name in ("POOL_LOG", "ADMISSION_LOG", "PAYMENTS_LOG", "BLOCK_LOG"):
        if name in os.environ:
            path = Path(os.environ[name])
            os.environ[name] = str(path.with_name("main-" + path.name))
    with tempfile.TemporaryDirectory() as d:
        round5.check(Path(d), False)
    with tempfile.TemporaryDirectory() as d:
        round7.replay(Path(d), False)
    print("PASS reviewed executor pool and block replays", tos, rtos)


if __name__ == "__main__":
    main()
