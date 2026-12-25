"""Rebuild state update trees using branches from the matching previous state."""

import hashlib
import json
import os
from pathlib import Path

import causal
from compare import ROOT, run

FIELDS = "db99bbbe78e6d2bdb30600a8b1d32adea1de35a7eb2cf9fcea57e08097c2365b"
CODEC = "1edb0fab06ac25f3b68d59ab0794c062f610bd6f50a8f6627e2032ce70b66d88"
PREFIX = "Rebuilt state transcript"


def prepare(rows, updates, fields):
    proofs = []
    linked = available = restored = retained = 0
    for i, (row, update, record) in enumerate(zip(rows, updates, fields, strict=True)):
        post, same, old, opened, kept, proof = record
        successor = i > 0 and row[0] == rows[i - 1][0]
        if (
            same is not successor
            or post != list(map(int, update.split()[4:6]))
            or f"{post[0]:064X}" != row[4]["new_state_hash"]
            or min(opened, kept) < 0
            or not 0 < opened + kept <= old
        ):
            raise ValueError(("rebuilt state", i))
        proofs.append(proof)
        linked += same
        available += old
        restored += opened
        retained += kept
    if (len(proofs), linked, available, restored, retained) != (
        366,
        319,
        4868,
        2940,
        1132,
    ):
        raise ValueError("rebuilt state inventory")
    return proofs


def project(rows, updates):
    raw = run(
        Path(os.environ["FEE_TOS"]),
        "uv",
        "run",
        "--frozen",
        "--no-sync",
        "python",
        ROOT / "check/block/rebind_inputs.py",
        Path(os.environ["BLOCK_LOG"]) / "contexts",
    )
    if hashlib.sha256(raw).hexdigest() != FIELDS:
        raise ValueError("rebuilt state projection")
    proofs = prepare(rows, updates, map(json.loads, raw.splitlines()))
    print(
        "PASS 2940 restored branches 1132 retained anchors 319 structural links 1098 edits",
        flush=True,
    )
    return proofs


def marker(label, digest, pin):
    return f"{PREFIX} {label} {digest} {pin} 366 blocks 366 rebuilt proofs {CODEC}"


def check(d, requests, binary, label, digest, pin):
    causal.check_cells(
        d, requests, binary, label, {"roots": 1, "canonical": False}, CODEC
    )
    print(marker(label, digest, pin), flush=True)


def validate(log, paired):
    expected = [marker(*entry) for entry in paired]
    if (
        not expected
        or [line for line in log.splitlines() if line.startswith(PREFIX)] != expected
    ):
        raise ValueError("missing, out-of-order or changed rebuilt state transcripts")
