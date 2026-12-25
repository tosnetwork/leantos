"""Bind immediate export and import records to REL02 transactions and queue sizes."""

import hashlib
import json
import os
import subprocess
from pathlib import Path

import causal
import recovery_store
from compare import ROOT, run

FIELDS = "e8a6bc7243424d5c42d3cc6ba25f6fd34a110cb1792f69b0ac0a54d93234040c"
CODEC = "9a31b8f0ef3b33f35e7183bda4d0f9a6266a43a3cd037e691c175c3b2dc42212"
PREFIX = "Immediate delivery transcript"


def history(rows, labels, events, descriptors):
    expected = []
    requests = []
    lines = [str(len(rows))]
    for row, event, (root, size, entries, cells) in zip(
        rows, events, descriptors, strict=True
    ):
        if root != row[4]["block_root_hash"]:
            raise ValueError("descriptor block")
        ordered = recovery_store.outputs(row)
        by_key = {}
        for (
            key,
            source,
            target,
            created,
            fee,
            remaining,
            imported,
            collected,
            depth,
            origin,
            started,
        ) in entries:
            by_key[labels[key]] = [
                labels[key],
                labels[source],
                labels[target],
                created,
                fee,
                remaining,
                imported,
                collected,
                depth,
                labels[origin],
                started,
            ]
        if len(entries) != len(by_key) or set(ordered) != set(by_key):
            raise ValueError("descriptor keys")
        if len(cells) != 3 + 3 * len(entries):
            raise ValueError("descriptor roots")
        requests.extend(cells)
        header = [size, len(entries)]
        for key in ordered:
            header.extend(by_key[key])
        lines.append(" ".join(map(str, header)) + " " + event.decode())
        expected.append(
            [
                len(entries),
                sum(d[4] for d in entries),
                *[sum(d[8] == k for d in entries) for k in range(3)],
            ]
        )
    if (
        list(map(sum, zip(*expected, strict=True))) != [112, 305161447, 48, 46, 18]
        or len(requests) != 1434
    ):
        raise ValueError("descriptor inventory")
    return ("\n".join(lines) + "\n").encode(), expected, requests


def project(d, rows, labels, events):
    raw = run(
        Path(os.environ["FEE_TOS"]),
        "uv",
        "run",
        "--frozen",
        "--no-sync",
        "python",
        ROOT / "check/block/immediate_inputs.py",
        Path(os.environ["BLOCK_LOG"]) / "contexts",
    )
    if hashlib.sha256(raw).hexdigest() != FIELDS:
        raise ValueError("descriptor projection")
    data, expected, requests = history(
        rows, labels, events, map(json.loads, raw.splitlines())
    )
    out = subprocess.check_output(
        [
            "lean",
            "-DwarningAsError=true",
            "--run",
            ROOT / "check/recovery/SuccessorOracle.lean",
            "immediate",
        ],
        cwd=d,
        input=data,
    )
    if [list(map(int, line.split())) for line in out.splitlines()] != expected:
        raise ValueError("immediate delivery replay")
    print(
        "PASS 112 immediate reimports 366 empty successor queues 305161447 forwarding fees 1822 edits",
        flush=True,
    )
    return requests, data


def marker(label, digest, pin):
    return f"{PREFIX} {label} {digest} {pin} 112 reimports 1434 cells {CODEC}"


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
        raise ValueError(
            "missing, out-of-order or changed immediate delivery transcripts"
        )
