"""Bind each REL02 state transition to its serialized update and codec receipts."""

import base64
import hashlib
import json
import os
import subprocess
from pathlib import Path

import account_path
import causal
import delivery
import footprint
import immediate
import queue_delta
import rebind
import refund
import refusal
import settlement
import state_roots
import value_flow
from compare import ROOT, run
from native_scope import RUST_BASE, tree

PREFIX = "Root update transcript"
OUTPUT = "e47196eabf890ff81878b67a870a7e9402542e8e913f55404d0daac3d443b0c9"
FIELDS = "2de41d8f322d91e526654292d53e810adabec92a11da853b934c67365a600e76"
HERE = ROOT / "check"


def project(d, rows, commands, labels):
    log = Path(os.environ["BLOCK_LOG"])
    raw = run(
        Path(os.environ["FEE_TOS"]),
        "uv",
        "run",
        "--frozen",
        "--no-sync",
        "python",
        HERE / "block/root_inputs.py",
        log / "contexts",
    )
    if hashlib.sha256(raw).hexdigest() != FIELDS:
        raise ValueError("projected state bytes")
    inputs = [str(len(rows))]
    expected = []
    requests = []
    fees = txs = ready = linked = 0
    prior = None
    for i, (row, line) in enumerate(zip(rows, raw.splitlines(), strict=True)):
        key, observations, data, proofs = json.loads(line)
        if row[4]["block_root_hash"] != key:
            raise ValueError(("block identity", i))
        previous, old, post = observations
        first = i == 0 or row[0] != rows[i - 1][0]
        if not first:
            if previous != prior:
                raise ValueError(("state hash or depth link", i))
            linked += 1
        prior = post
        command = commands[key][0]
        if (
            previous != old
            or labels[f"{old[0]:064X}"] != row[1]
            or labels[f"{post[0]:064X}"] != row[2]
            or f"{post[0]:064X}" != row[4]["new_state_hash"]
        ):
            raise ValueError(("state identity", i))
        fields = [
            *previous,
            *old,
            *post,
            *data,
            int(first),
            old[0],
            post[0],
            *command[2:],
        ]
        inputs.append(" ".join(map(str, fields)))
        fees += row[5][-1][2]
        txs += len(row[4]["transactions"])
        ready += row[5][-1][4]
        expected.append([i + 1, post[0], fees, txs, ready])
        ctx = json.loads(row[3])
        requests.extend([(key, ctx["block"], True), (None, ctx["prev_state"], False)])
        requests.extend((root, boc, False) for root, boc in proofs)
    if (linked, len(requests)) != (319, 1830):
        raise ValueError("state coverage")
    out = subprocess.check_output(
        [
            "lean",
            "-DwarningAsError=true",
            "--run",
            HERE / "recovery/SuccessorOracle.lean",
            "roots",
        ],
        cwd=d,
        input=("\n".join(inputs) + "\n").encode(),
    )
    for i, (line, want) in enumerate(zip(out.splitlines(), expected, strict=True)):
        if list(map(int, line.split())) != want:
            raise ValueError(("decoded root update", i))
    print("PASS 366 root updates 319 state links 2196 rejected edits", flush=True)
    return requests, inputs[1:]


def codec(label, digest, rtos):
    if label.endswith("-cpp"):
        return digest
    key = tree(RUST_BASE if label == "frozen-rust" else rtos)
    return json.loads((HERE / "cells/tools.json").read_text())[key]


def check(
    d,
    requests,
    typed,
    balances,
    refunds,
    accounts,
    dictionaries,
    subtrees,
    anchors,
    rebuilt,
    diagnosis,
    deliveries,
    deltas,
    reports,
    binary,
    label,
    digest,
    rtos,
):
    pin = codec(label, digest, rtos)
    if label.endswith("-rust"):
        key = tree(RUST_BASE if label == "frozen-rust" else rtos)
        binary = Path(os.environ["CODEC_TOOLS"]).resolve() / key / "codec_conformance"
    if hashlib.sha256(binary.read_bytes()).hexdigest() != pin:
        raise ValueError(("codec binary", label))
    payload = "".join(
        json.dumps({"type": "cell", "mode": 31, "boc": boc}) + "\n"
        for _, boc, _ in requests
    )
    actual = subprocess.check_output([binary, "codec"], cwd=d, input=payload.encode())
    transcript = hashlib.sha256()
    for i, ((root, boc, canonical), line) in enumerate(
        zip(requests, actual.splitlines(), strict=True)
    ):
        result = json.loads(line)
        if root is None:
            expected = {
                "outcome": "rejected",
                "reason": "boc",
                "root_hashes": [],
                "facts": {},
            }
        else:
            # Blocks must reproduce the exact input. The Python proof
            # wrappers use a different frame, so their canonical digests
            # are pinned with every other field in the ordered transcript.
            sha = result["reserialized_sha256"]
            original = hashlib.sha256(base64.b64decode(boc, validate=True)).hexdigest()
            if len(bytes.fromhex(sha)) != 32 or (sha == original) != canonical:
                raise ValueError(("codec serialization", label, i))
            expected = {
                "outcome": "accepted",
                "root_hashes": [root],
                "reserialized_sha256": sha,
                "facts": {"roots": 1, "canonical": canonical},
            }
        if result != expected:
            raise ValueError(("codec root", label, i))
        transcript.update((json.dumps(result, sort_keys=True) + "\n").encode())
    if transcript.hexdigest() != OUTPUT:
        raise ValueError(("state serialization", label, transcript.hexdigest()))
    print(marker(label, digest, pin), flush=True)
    causal.check(d, typed, binary, label, digest, pin)
    value_flow.check(d, balances, binary, label, digest, pin)
    refund.check(d, refunds, binary, label, digest, pin)
    account_path.check(d, accounts, binary, label, digest, pin)
    settlement.check(d, dictionaries, binary, label, digest, pin)
    footprint.check(d, subtrees, binary, label, digest, pin)
    state_roots.check(d, anchors, binary, label, digest, pin)
    rebind.check(d, rebuilt, binary, label, digest, pin)
    refusal.check(d, diagnosis, binary, label, digest, pin)
    immediate.check(d, deliveries, binary, label, digest, pin)
    queue_delta.check(d, deltas, binary, label, digest, pin)
    delivery.check(d, reports, binary, label, digest, pin)


def marker(label, digest, pin):
    return f"{PREFIX} {label} {digest} {pin} 366 blocks 1098 proofs 366 raw refusals {OUTPUT}"


def validate(log, engines, rtos):
    expected = [
        marker(label, digest, codec(label, digest, rtos)) for label, digest in engines
    ]
    if (
        not expected
        or [s for s in log.splitlines() if s.startswith(PREFIX)] != expected
    ):
        raise ValueError("missing, out-of-order or changed root update transcripts")
