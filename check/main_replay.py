"""Repeat pool and block execution on reviewed production changes."""

import os
import tempfile
from pathlib import Path

import round5
import round7
from compare import ROOT, run
from native_scope import RUST_BASE, cpp_engines, cpp_receipt, engines, reviewed


def replay(tos, rtos):
    if not reviewed(tos, rtos):
        raise ValueError((tos, rtos))
    if rtos == RUST_BASE:
        return
    if not os.environ.get("POOL_SOURCE"):
        raise ValueError("missing native corpus")
    pins = engines(rtos)
    cpp = cpp_engines(tos)
    if cpp:
        round5.BINARIES["TRANSFER_EMULATOR"] = cpp["libemulator.so"]
        round5.BINARIES["TRANSFER_CLI"] = round7.PINS["TRANSFER_CLI"] = cpp[
            "conformance-ref-cli"
        ]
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
    if cpp:
        print(cpp_receipt("pool-block", tos))
    print("PASS reviewed executor pool and block replays", tos, rtos)


if __name__ == "__main__":
    tos, rtos = [
        run(ROOT.parent / r, "git", "rev-parse", "origin/main").decode().strip()
        for r in ("tos", "rtos")
    ]
    replay(tos, rtos)
