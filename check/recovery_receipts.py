"""Bind each REL02 database reopen to its executor and ordered snapshot projection."""

import hashlib

from compare import ROOT, SEND_TREES, tos_tree
from native_scope import BUILDS, RUST_BASE, cpp_build, reviewed, tree
from round7 import PINS

PREFIX = "Recovery snapshot"
FROZEN = (("frozen-cpp", PINS["TRANSFER_CLI"]), ("frozen-rust", PINS["BLOCK_RUST"]))

# Stage, row count, block cursor, fees, ready, sent and the ordered snapshot digest.
# These snapshots were derived from the pinned corpus and expected receipts.
CHECKPOINTS = (
    "continuous 1059 366 635046055 112 112 b2797bbed7e5865e82c9df613eab9582d7fe498e0c79c49557602e425d280677",
    "initial 371 0 0 0 0 d955ab012c92d6818868005e9fa52642f5c15021d177d6a79e0f45edae4a0ce1",
    "before-block 945 226 613157377 64 0 2d8123e2fc6b325ee8f3a496a2ef078a12596eb78353638b629f3518a5a67b68",
    "before-claim 945 226 613157377 64 14 1a7f64274fe3790fc6e1c21e564397b8161c5f4ae8b453c4036369fc44ef6c28",
    "after-block 982 270 616267322 80 14 ebfc45c5e2f8a0779840589cad06ed1a7027165794313ee7f8274972d1803a21",
    "after-claim 982 270 616267322 80 41 36dec048f3eed4e7f1793af8ee90ca6af5e2ead1115c8a3a3da94168d765d0a6",
    "flush-block 1014 337 618156399 93 41 23b344ba25fd3072b670ba3e1f39081bd818d971a1bf1d02cb6d926162f5203f",
    "flush-claim 1014 337 618156399 93 69 36439b9ca07d01bd1e64df9fc22292b5a5321a2059e8e195894e0f26d9dd7a9e",
    "commit-block 1059 366 635046055 112 69 50ae8c013108eb0834fb4eb6575c0b6e3274713a1cbc9068d388e2bd2170002d",
    "commit-claim 1059 366 635046055 112 112 b2797bbed7e5865e82c9df613eab9582d7fe498e0c79c49557602e425d280677",
    "stale 1059 366 635046055 112 112 b2797bbed7e5865e82c9df613eab9582d7fe498e0c79c49557602e425d280677",
)


def snapshot(stage, rows):
    # Both reader adapters use UTF-8 key, tab, value, LF in iteration order.
    # read() already checked key uniqueness and order.
    # stored_tree.checkpoint already checked and separated proof rows.
    digest = hashlib.sha256()
    for key, value in rows.items():
        digest.update(f"{key}\t{value}\n".encode())
    return " ".join(
        [
            stage,
            str(len(rows)),
            rows["done"],
            rows["fees"],
            rows["ready"],
            rows["sent"],
            digest.hexdigest(),
        ]
    )


def publish(label, digest, snapshots):
    for actual, expected in zip(snapshots, CHECKPOINTS, strict=True):
        if actual != expected:
            raise ValueError(("changed recovery snapshot", label, actual, expected))
        print(PREFIX, label, digest, actual, flush=True)


def manifest(tos, rtos):
    if not reviewed(tos, rtos):
        raise ValueError("unreviewed recovery tips")
    result = list(FROZEN)
    if rtos != RUST_BASE:
        result.append(("main-rust", BUILDS[tree(rtos)]["block_conformance"]))
        key = tos_tree(ROOT.parent / "tos", tos)
        if key in SEND_TREES:
            _, pins = cpp_build(key)
            result.append(("main-cpp", pins["conformance-ref-cli"]))
    return result


def validate(log, engines):
    actual = [line for line in log.splitlines() if line.startswith(PREFIX)]
    expected = [
        f"{PREFIX} {label} {digest} {record}"
        for label, digest in engines
        for record in CHECKPOINTS
    ]
    if not expected or actual != expected:
        raise ValueError("missing, out-of-order or changed recovery snapshots")
