"""Replay the change set of the old and updated account dictionaries."""

import hashlib
import json
import os
import subprocess
from pathlib import Path

import causal
from compare import ROOT, run

FIELDS = "59a1902796e8e570c85ece5b9cc23e93b84c915534ad963bbfe891d9b8fac4bb"
CODEC = "1f29bdff8b8267ed1cc4995502692cdf3a398106b6f61088e19920b741ed7409"
PREFIX = "Footprint transcript"


def leaf(labels, old, post):
    data = [int(old is not None)]
    for endpoint in (old, post):
        if endpoint is not None:
            state, prior, lt, balance = endpoint
            data.extend([labels[state], labels[prior], lt, balance])
    return data


def prepare(labels, accounts, observations):
    lines = [str(len(accounts))]
    expected = []
    requests = []
    total = insertions = shifted = 0
    for groups, (ops, proofs) in zip(accounts, observations, strict=True):
        data = [len(groups)]
        fresh = 0
        for key, old, post, _, _, _ in groups:
            data.append(int(key, 16))
            data.extend(leaf(labels, None if old[4] else old[:4], post[:4]))
            fresh += old[4]
        data.append(len(ops))
        pairs = changed = added = 0
        for tag, *fields in ops:
            data.append(tag)
            if tag == 0:
                a, b, shortened = fields
                if a != b:
                    raise ValueError("unchanged subtree")
                data.extend([*a, *b])
                shifted += shortened
                pairs += 1
            elif tag == 1:
                old, post = fields
                changed += 1
                added += old is None
                data.extend(leaf(labels, old, post))
            elif tag == 3:
                width, value = fields
                data.extend([width, value])
            elif tag != 2 or fields:
                raise ValueError("path token")
        if (
            not pairs
            or len(proofs) != 2 * pairs
            or (changed, added) != (len(groups), fresh)
        ):
            raise ValueError("account frontier")
        total += changed
        insertions += added
        requests.extend(proofs)
        lines.append(" ".join(map(str, data)))
        expected.append([changed, added])
    if (len(lines), len(requests), total, insertions, shifted) != (
        367,
        2658,
        497,
        6,
        4,
    ):
        raise ValueError("account footprint inventory")
    return ("\n".join(lines) + "\n").encode(), expected, requests


def project(d, labels, accounts):
    raw = run(
        Path(os.environ["FEE_TOS"]),
        "uv",
        "run",
        "--frozen",
        "--no-sync",
        "python",
        ROOT / "check/block/footprint_inputs.py",
        Path(os.environ["BLOCK_LOG"]),
    )
    if hashlib.sha256(raw).hexdigest() != FIELDS:
        raise ValueError("footprint fields")
    data, expected, requests = prepare(
        labels, accounts, map(json.loads, raw.splitlines())
    )
    out = subprocess.check_output(
        [
            "lean",
            "-DwarningAsError=true",
            "--run",
            ROOT / "check/recovery/SuccessorOracle.lean",
            "footprints",
        ],
        cwd=d,
        input=data,
    )
    if [list(map(int, line.split())) for line in out.splitlines()] != expected:
        raise ValueError("footprint replay")
    print(
        "PASS 491 existing leaves 6 insertions 1329 matching subtrees 1398 edits",
        flush=True,
    )
    return requests


def marker(label, digest, pin):
    return f"{PREFIX} {label} {digest} {pin} 366 blocks 2658 subtree roots {CODEC}"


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
        raise ValueError("missing, out-of-order or changed footprint transcripts")
