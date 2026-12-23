"""Bind each account's complete REL02 transaction sequence to ShardAccount cursors."""

import hashlib
import json
import os
import subprocess
from pathlib import Path

import causal
from compare import ROOT, run

FIELDS = "e4f893271da3cfce3987756163c4c9bcd279b64c0f388e78bc8cc4afaf83a7b0"
CODEC = "1643d78017dd49224142dc7c702862cdfe29c6beec3c700ecb4f242e9cfce686"
PREFIX = "Account path transcript"


def prepare(rows, commands, labels, observations):
    lines = []
    expected = []
    requests = []
    opened = 0
    sizes = [0, 0, 0, 0]
    for row, groups in zip(rows, observations, strict=True):
        cmd = commands[row[4]["block_root_hash"]][0]
        fields = cmd[4:]
        txs = {}
        for tx in row[4]["transactions"]:
            if fields[4] != labels[tx["transaction_hash"]]:
                raise ValueError("transaction identity")
            width = 12 + fields[11]
            txs.setdefault(fields[0], []).append(fields[:width])
            fields = fields[width:]
        if fields or [labels[g[0]] for g in groups] != list(txs):
            raise ValueError("account coverage")
        for address, old, post, records, pre, after in groups:
            key = labels[address]
            state, prior, lt, funds, missing = old
            if post[4] or (missing and (funds or lt or int(prior, 16))):
                raise ValueError("account lifecycle")
            if not 1 <= len(records) <= 3:
                raise ValueError("fixture account count")
            opened += missing
            sizes[len(records)] += 1
            inputs = outputs = fees = 0
            details = []
            cursor = [labels[state], labels[prior], lt, funds]
            cursor_hash = cursor[0]
            for tx, (digest, time, credit, sent) in zip(txs[key], records, strict=True):
                if (
                    tx[4] != labels[digest]
                    or time != lt
                    or tx[5] <= lt
                    or tx[1] != cursor_hash
                    or tx[3] != labels[prior]
                    or tx[6] + sent > funds + credit
                ):
                    raise ValueError("account history")
                inputs += credit
                outputs += sent
                fees += tx[6]
                funds += credit - sent - tx[6]
                details.extend((time, credit, sent))
                prior, lt = digest, tx[5]
                cursor_hash = tx[2]
            if [cursor_hash, prior, lt, funds] != [
                labels[post[0]],
                *post[1:4],
            ]:
                raise ValueError("account endpoint")
            requests.extend((pre, after))
            values = [
                key,
                *cursor,
                cursor_hash,
                labels[prior],
                lt,
                funds,
                len(records),
                *details,
                0,
                *cmd,
            ]
            lines.append(" ".join(map(str, values)))
            expected.append([funds, inputs, outputs, fees, lt])
    if sizes != [0, 419, 77, 1] or opened != 6:
        raise ValueError("account inventory")
    return ("\n".join([str(len(lines)), *lines]) + "\n").encode(), expected, requests


def project(d, rows, commands, labels):
    raw = run(
        Path(os.environ["FEE_TOS"]),
        "uv",
        "run",
        "--frozen",
        "--no-sync",
        "python",
        ROOT / "check/block/account_inputs.py",
        Path(os.environ["BLOCK_LOG"]),
    )
    if hashlib.sha256(raw).hexdigest() != FIELDS:
        raise ValueError("account fields")
    observations = list(map(json.loads, raw.splitlines()))
    data, expected, requests = prepare(rows, commands, labels, observations)
    out = subprocess.check_output(
        [
            "lean",
            "-DwarningAsError=true",
            "--run",
            ROOT / "check/recovery/SuccessorOracle.lean",
            "accounts",
        ],
        cwd=d,
        input=data,
    )
    if [list(map(int, line.split())) for line in out.splitlines()] != expected:
        raise ValueError("account replay")
    print("PASS 497 account paths 6 absent 576 postings 3976 edits", flush=True)
    return requests, observations


def marker(label, digest, pin):
    return f"{PREFIX} {label} {digest} {pin} 497 paths 994 endpoints {CODEC}"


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
        raise ValueError("missing, out-of-order or changed account transcripts")
