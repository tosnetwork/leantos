"""Explicit reviewed trees and independently pinned executor builds."""

import hashlib
import json
import os
from pathlib import Path

from compare import (
    ATTEMPT_TREES,
    PRINTED,
    ROOT,
    SEND_BASE,
    SEND_GAS,
    SEND_GROUPS,
    SEND_TREES,
    SEND_WIDTH,
    run,
    tos_tree,
)

SETTLEMENT = "73a5562b33e28f5251b13fcdd25ba332fc3c85ff"
RUST_BASE = "44ef248666a7de7a61e2ea2ca6c1f11cdd6ebcfc"
BUILDS = json.loads(Path(__file__).with_name("executor-builds.json").read_text())


def tree(rev):
    return (
        run(ROOT.parent / "rtos", "git", "rev-parse", rev + "^{tree}").decode().strip()
    )


def reviewed(tos, rtos):
    key = tos_tree(ROOT.parent / "tos", tos)
    if key in SEND_TREES and rtos == RUST_BASE:
        # The integrated C++ path requires the second pool and block run.
        return False
    accepted = tos == SETTLEMENT or key in (PRINTED, *ATTEMPT_TREES)
    return accepted and (rtos == RUST_BASE or tree(rtos) in BUILDS)


def engines(rev):
    key = tree(rev)
    tools = Path(os.environ["LEANTOS_MAIN_TOOLS"]).resolve() / key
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


# Each family shares native sources and differs only in proof files.
CPP = {
    SEND_BASE[0]: {
        "conformance-ref-cli": "f3a4ff5812e043506c68cd0ffc2c287cb588a7fa9f2b4d3ccfd7e23850d482bd",
        "libconformance-ref.so": "f9e5a3f9848407e0d9625b75ea30e5c9b1544e25d754ae086be5d545fba21e6a",
        "libemulator.so": "661a63f6abbdd94d9c984d5139b40758ac0610eddec0e1b9880540c40397d1ae",
    },
    SEND_GAS[0]: {
        "conformance-ref-cli": "fb59eadf26911172c0fedee7f2c1afc4dd23d1208b2c712097e041ed2967a499",
        "libconformance-ref.so": "f316b00b9dd8fbc7297825448b7d7f800f40a25b956d6a4e15772d824cecb1e9",
        "libemulator.so": "08ddf90bbbc59c7709bbce010c389c8e56c1df73f854d626dcaf6d70dbd0c697",
    },
    SEND_WIDTH[0]: {
        "conformance-ref-cli": "d745475d46b336ad0ca01b24bb2bd3d2ac6284a3a91cb6e9cf655883a129aca9",
        "libconformance-ref.so": "99c6b788610e459be2ec5cbccde5fe0069d764a144148401b0c1ee7784822d42",
        "libemulator.so": "a2d9e5b336d0cc054fd9d9dd0a002af1f1f0c457dbb9932ebdb7c88b9faa27a2",
    },
}
CPP_FILES = ("conformance-ref-cli", "libconformance-ref.so", "libemulator.so")


def cpp_build(key):
    for group in SEND_GROUPS:
        if key in group:
            pins = CPP[group[0]]
            if tuple(pins) != CPP_FILES:
                raise ValueError("missing reviewed C++ artifact")
            return group[0], pins
    raise ValueError(f"unreviewed C++ build for {key}")


def cpp_engines(tos):
    key = tos_tree(ROOT.parent / "tos", tos)
    if key not in SEND_TREES:
        return {}
    build, pins = cpp_build(key)
    tools = Path(os.environ["LEANTOS_MAIN_TOOLS"]).resolve() / build
    for name, digest in pins.items():
        path = tools / name
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(path)
    # The reviewed CLI has a build-directory RUNPATH. Prefer the archived
    # libraries and verify the loader actually selected both pinned files.
    os.environ["LD_LIBRARY_PATH"] = str(tools)
    cli = tools / "conformance-ref-cli"
    links = run(tools, "ldd", cli).decode().splitlines()
    for lib in ("libconformance-ref.so", "libemulator.so"):
        if not any(
            line.strip().startswith(f"{lib} => {tools / lib} (") for line in links
        ):
            raise ValueError(f"wrong runtime library: {lib}")
    os.environ["TRANSFER_CLI"] = str(cli)
    os.environ["TRANSFER_EMULATOR"] = str(tools / "libemulator.so")
    return pins


def cpp_receipt(stage, tos):
    _, pins = cpp_build(tos_tree(ROOT.parent / "tos", tos))
    return " ".join(["PASS main C++", stage, tos, *pins.values()])
