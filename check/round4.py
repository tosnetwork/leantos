"""Rebuild the pinned Lean oracle, then run the transfer paths in isolation."""

import argparse
import hashlib
import os
import subprocess
import tempfile
from pathlib import Path

from compare import ROOT, run, source
from native_scope import cpp_engines, cpp_receipt, engines, reviewed
from round2 import RTOS, TOS

FILES = {
    "cases.json": "c3ae3a1daf7032b9f4bd2729e694b8f5d58cfbcf0c57cad2f71d8bf63c01e989",
    "results.json": "63d195ca2c1a078c79e95d47a1517feb92e84be69ac7992805eb01e03ebfe6be",
}


def verify(d, tos, rtos):
    for name, digest in FILES.items():
        for repo, commit in [("tos", tos), ("rtos", rtos)]:
            data = source(ROOT.parent / repo, commit, "formal/transfer/" + name)
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(f"{repo} {commit}: unexpected {name}")
    # Only run reviewed code. A new main revision needs an explicit pin review.
    if (tos, rtos) != (TOS, RTOS) and not reviewed(tos, rtos):
        raise ValueError(
            "new main tips: review native artifacts and update transfer pins"
        )
    cpp = {}
    if rtos != RTOS:
        engines(rtos)
        cpp = cpp_engines(tos)
        print("Main transfer executor selected", rtos)
    print("transfer revisions", tos, rtos, flush=True)
    archive = run(
        ROOT.parent / "tos",
        "git",
        "archive",
        tos,
        "formal/lean",
        "formal/transfer",
        "pyproject.toml",
        "uv.lock",
        "test/tostester",
    )
    subprocess.run(["tar", "-xf", "-"], input=archive, cwd=d, check=True)
    lean = d / "formal/lean"
    subprocess.run(["lake", "build", "transfers"], cwd=lean, check=True)
    audit = run(
        lean,
        "lake",
        "env",
        "lean",
        "-DwarningAsError=true",
        ROOT / "check/transfer/Accounting.lean",
    )
    if b"sorryAx" in audit or audit.count(b"depends on axioms") != 6:
        raise ValueError("unproved or missing transfer theorem")
    print(audit.decode(), end="", flush=True)
    rules = lean / ".lake/build/bin/transfers"
    uv = ["uv", "run", "--frozen", "python"]
    args = ["formal/transfer/replay.py", "--rules", rules]
    native = ["TRANSFER_EMULATOR", "TRANSFER_CLI", "TRANSFER_EXECUTOR"]
    if any(k in os.environ for k in native):
        for flag, k in zip(
            ["--emulator", "--reference-cli", "--executor"], native, strict=True
        ):
            binary = Path(os.environ[k]).resolve(strict=True)
            print(hashlib.sha256(binary.read_bytes()).hexdigest(), binary, flush=True)
            args.extend((flag, binary))
    else:
        print("SKIPPED transfer native binaries (see TRANSFERS.md)", flush=True)
        args.append("--partial")
    if "TRANSFER_LOG" in os.environ:
        log = Path(os.environ["TRANSFER_LOG"]).resolve()
        log.mkdir(parents=True, exist_ok=True)
        if any(log.iterdir()):
            raise ValueError("TRANSFER_LOG needs an empty directory")
        os.environ["TRANSFER_LOG"] = str(log)
        args.extend(("--keep", log))
    subprocess.run([*uv, *args], cwd=d, check=True)
    if cpp:
        print(cpp_receipt("transfer", tos), flush=True)
    subprocess.run(
        [
            *uv,
            ROOT / "check/transfer/paths_test.py",
            rules,
            ROOT / "bazel-bin/transfer_replay/transfer_replay",
        ],
        cwd=d,
        check=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--main", action="store_true")
    args = parser.parse_args()
    refs = [(TOS, RTOS)]
    if args.main:
        tips = tuple(
            run(ROOT.parent / r, "git", "rev-parse", "origin/main").decode().strip()
            for r in ("tos", "rtos")
        )
        if tips != refs[0]:
            refs.append(tips)
        else:
            print("transfer main tips identical to pins", flush=True)
    for pair in refs:
        if pair != refs[0] and "TRANSFER_LOG" in os.environ:
            os.environ["TRANSFER_LOG"] += "-main"
            print(
                "Reviewed proof-only change. Reuse pinned executors with the main oracle."
                if pair[1] == RTOS
                else "Rebuild transfer oracle for reviewed main execution"
            )
        with tempfile.TemporaryDirectory() as tmp:
            verify(Path(tmp), *pair)
