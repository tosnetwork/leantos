"""Derive native rejection classes from the selected REL02 field projections."""

import hashlib
import json
import os
import subprocess
from pathlib import Path

import causal
import successor
from compare import ROOT

FIELDS = "b7ae94b4540c917769ccdb92a76e3f257c53d62df898b500ce9c81b20134df73"
CODEC = "76c47abe20f0ec6f826d4adb00c2d65a7c260f701d82c2d3e8ada9dd875d6b08"
PREFIX = "Refusal transcript"


def diagnose(fields):
    n = fields[0]
    known = set(zip(fields[1 : 2 * n + 1 : 2], fields[2 : 2 * n + 1 : 2], strict=True))
    data = fields[2 * n + 1 :]
    k = data[0]
    needed = set(zip(data[1 : 2 * k + 1 : 2], data[2 : 2 * k + 1 : 2], strict=True))
    prev, before, mode, declared, actual, history, time, start, count, *txs = data[
        2 * k + 1 :
    ]
    if len(known) != n or len(needed) != k or len(txs) != 5 * count:
        raise ValueError("refusal inventory")
    if missing := needed - known:
        return 1, len(missing)
    if prev != before:
        return 2, 0
    if mode == 1 or (mode == 2 and declared != actual):
        return 6, 0
    if not history:
        return 5, 0
    for i in range(0, len(txs), 5):
        available, now, lt, submitted, executed = txs[i : i + 5]
        if not available:
            return 7, 0
        if time != now or lt // 1_000_000 * 1_000_000 != start:
            return 4, 0
        if submitted != executed:
            return 3, 0
    return 0, 0


def project(d):
    _, data = successor.negative()
    raw = subprocess.check_output(
        [
            "uv",
            "run",
            "--frozen",
            "--no-sync",
            "python",
            ROOT / "check/block/refusal_inputs.py",
            Path(os.environ["BLOCK_LOG"]),
        ],
        cwd=Path(os.environ["FEE_TOS"]),
        input=data,
    )
    if hashlib.sha256(raw).hexdigest() != FIELDS:
        raise ValueError("refusal fields")
    lines = ["30"]
    requests = []
    expected = []
    for fields, cells in map(json.loads, raw.splitlines()):
        lines.append(" ".join(map(str, fields)))
        expected.append(diagnose(fields))
        requests.extend(cells)
    out = subprocess.check_output(
        [
            "lean",
            "-DwarningAsError=true",
            "--run",
            ROOT / "check/recovery/SuccessorOracle.lean",
            "refusals",
        ],
        cwd=d,
        input=("\n".join(lines) + "\n").encode(),
    )
    if [tuple(map(int, line.split())) for line in out.splitlines()] != expected:
        raise ValueError("refusal order")
    reasons = [code for code, _ in expected]
    if (
        len(requests) != 164
        or len(expected) != 30
        or reasons[26:] != [0] * 4
        or [reasons.count(i) for i in range(1, 8)] != [8, 4, 4, 4, 3, 2, 1]
        or sum(count for _, count in expected) != 72
    ):
        raise ValueError("refusal coverage")
    print(
        "PASS 26 projected refusals 4 controls 72 missing anchors 240 edits", flush=True
    )
    return reasons[:26], requests


def marker(label, digest, pin):
    return f"{PREFIX} {label} {digest} {pin} 26 refusals 164 cells {CODEC}"


def check(d, diagnosis, binary, label, digest, pin):
    codes, requests, observed = diagnosis
    if codes != [reason for reason, _ in observed]:
        raise ValueError(("native refusal classification", label))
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
        raise ValueError("missing, out-of-order or changed refusal transcripts")
