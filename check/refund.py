"""Reconstruct REL02 bounce charges with the frozen transfer rules."""

import hashlib
import json
import os
import subprocess
from pathlib import Path

import causal
from compare import ROOT, run

FIELDS = "32d91dbab3d508a2f4ea27e334235ed6797cd173ab8ea081acb57d35a41c7665"
TYPED = "07043dba69255ea1e36f8f8f1d4dee0d439971462c0fea36a442e59ab8f0e5fb"
PROOFS = "31c980a318d106541d8e72f7dff8f973741ea546fbe08d6928ac69add1083be8"
PREFIX = "Refund transcript"


def prepare(rows, commands, labels, observations):
    blocks = {}
    failures = []
    receipts = []
    for row in rows:
        key = row[4]["block_root_hash"]
        cmd = commands[key][0]
        txs = []
        fields = cmd[4:]
        for t in row[4]["transactions"]:
            if (
                t["transaction_hash"] not in labels
                or labels[t["transaction_hash"]] != fields[4]
            ):
                raise ValueError("transaction identity")
            if fields[7]:
                failures.append((key, t["transaction_hash"]))
            if fields[9]:
                receipts.append((key, t["transaction_hash"]))
            width = 12 + fields[11]
            txs.append(fields[:width])
            fields = fields[width:]
        if fields or len(txs) != cmd[3]:
            raise ValueError("block transaction count")
        blocks[key] = (cmd, txs)
    lines = [str(len(failures))]
    expected = []
    typed = []
    proofs = []
    for case, failure, receipt in zip(observations, failures, receipts, strict=True):
        key, original, refund, details, rates, requests, raw = case
        cmd, txs = blocks[key]
        origin, failed, returned, inbound, outbound = [req[0] for req in requests]
        if (key, failed) != failure or (key, returned) != receipt or len(raw) != 5:
            raise ValueError("refund identity")
        hashes = [t[4] for t in txs]
        ids = [hashes.index(labels[tx]) for tx in (origin, failed, returned)]
        x, y, z = [txs[i] for i in ids]
        msg, out = labels[inbound], labels[outbound]
        if x[12:] != [msg] or y[10] != msg or y[12:] != [out] or z[10] != out:
            raise ValueError("refund link")
        before, post, cells, bits, time, rent, used, gas, n, b, keep, rest = details
        bit, cell, limit, flat, price, lump, bp, cp, frac = rates
        cost = lump + (bp * b + cp * n + 65535) // 65536
        if (
            rent != (time * (cell * cells + bit * bits) + 65535) // 65536
            or before != post + rent
            or gas != flat + (max(used - limit, 0) * price + 65535) // 65536
            or keep != cost * frac // 65536
            or rest + keep != cost
            or refund[3] != rest
            or original[2] != refund[2] + cost + gas
            or y[6] != gas + rent + keep
        ):
            raise ValueError("refund charge")
        values = [*ids, msg, out]
        for src, dst, *body in (original, refund):
            values.extend([labels[src], labels[dst], *body])
        lines.append(" ".join(map(str, [*values, *details, *rates, 0, *cmd])))
        expected.append([post, rent, gas, keep, y[6], refund[2] + rest])
        typed.extend(requests)
        proofs.extend(raw)
    if len(expected) != 6:
        raise ValueError("refund inventory")
    return ("\n".join(lines) + "\n").encode(), expected, (typed, proofs)


def project(d, rows, commands, labels):
    raw = run(
        Path(os.environ["FEE_TOS"]),
        "uv",
        "run",
        "--frozen",
        "--no-sync",
        "python",
        ROOT / "check/block/refund_inputs.py",
        Path(os.environ["BLOCK_LOG"]),
    )
    if hashlib.sha256(raw).hexdigest() != FIELDS:
        raise ValueError("refund fields")
    data, expected, requests = prepare(
        rows, commands, labels, map(json.loads, raw.splitlines())
    )
    out = subprocess.check_output(
        [
            "lean",
            "-DwarningAsError=true",
            "--run",
            ROOT / "check/recovery/SuccessorOracle.lean",
            "refunds",
        ],
        cwd=d,
        input=data,
    )
    if [list(map(int, line.split())) for line in out.splitlines()] != expected:
        raise ValueError("refund replay")
    print("PASS 6 failed computations 6 terminal refunds 72 edits", flush=True)
    return requests


def marker(label, digest, pin):
    return f"{PREFIX} {label} {digest} {pin} 18 transactions 12 messages 12 accounts 18 prices {TYPED} {PROOFS}"


def check(d, requests, binary, label, digest, pin):
    typed, proofs = requests
    causal.check_cells(
        d, typed, binary, label, {"gen": True, "handwritten": True}, TYPED
    )
    causal.check_cells(
        d, proofs, binary, label, {"roots": 1, "canonical": False}, PROOFS
    )
    print(marker(label, digest, pin), flush=True)


def validate(log, paired):
    expected = [marker(*entry) for entry in paired]
    if (
        not expected
        or [line for line in log.splitlines() if line.startswith(PREFIX)] != expected
    ):
        raise ValueError("missing, out-of-order or changed refund transcripts")
