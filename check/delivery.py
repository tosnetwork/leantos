"""Bind the queue changes to served processing cursors, transactions and fees."""

import hashlib
import json
import os
from pathlib import Path

import causal
from compare import ROOT, run

PREFIX = "Delivery proof transcript"
FIELDS = "e1070a4108c5a225f826e7b5e212bf935f53c2f6fbfac55d2263e6b211e10bc3"
CODEC = "7f43c3f97701adee42a90c7e63ae2bd0d10cf80e23891a356507fdb396631d03"


def project(base, commands):
    raw = run(
        Path(os.environ["FEE_TOS"]),
        "uv",
        "run",
        "--frozen",
        "--no-sync",
        "python",
        ROOT / "check/block/queue_delivery.py",
        base / "input",
    )
    if hashlib.sha256(raw).hexdigest() != FIELDS:
        raise ValueError("delivery projection")
    proofs, relays = json.loads(raw)
    records = [[len(commands)]]
    count = 0
    for command in commands:
        reports = [r[1:] for r, _ in proofs if r[0] == command[0]]
        records.extend([command, [len(reports)], *reports])
        count += len(reports)
    records.extend([[len(relays)], *[row for row, _ in relays]])
    cells = [cell for _, group in proofs + relays for cell in group]
    if (count, len(proofs), len(relays), len(cells)) != (7, 7, 2, 41):
        raise ValueError("delivery coverage")
    # The relay result contains the message key, transit and final fees,
    # principal and number of altered inputs checked by the Lean driver.
    expected = [[row[8], 2017, 4037, 100000000, 20] for row, _ in relays]
    return records, expected, cells


def marker(label, digest, pin):
    return (
        f"{PREFIX} {label} {digest} {pin} 7 dequeues 2 relays "
        f"152 edits 28 boundaries 41 cells {FIELDS} {CODEC}"
    )


def check(d, requests, binary, label, digest, pin):
    causal.check_cells(
        d, requests, binary, label, {"roots": 1, "canonical": False}, CODEC
    )
    print(marker(label, digest, pin), flush=True)


def validate(log, paired):
    expected = [marker(*entry) for entry in paired]
    if (
        not expected
        or [s for s in log.splitlines() if s.startswith(PREFIX)] != expected
    ):
        raise ValueError("missing, out-of-order or changed delivery proof transcripts")
