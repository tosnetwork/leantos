"""Match account and validator fee movements to serialized state and fee returns."""

import hashlib
import json
import os
import subprocess
from pathlib import Path

import causal
from compare import ROOT, run

FIELDS = "103695157b0148a17472fd8ebd267a10adcd240d14a35640808985ba2551afb5"
CODEC = "27dbfb03690c6ba18c12df7ef50b15fa3f26185ac5a361997e7c4f5e996a9680"
PREFIX = "Value flow transcript"


def charges(row, command, txs, returned, labels):
    # Every internal input without a transaction sender in the block must
    # be exactly the recorded masterchain fee return.
    delivered = {}
    sent = set()
    fees = forwarded = 0
    fields = command[4:]
    for tx, (key, paid, msg, fwd) in zip(row[4]["transactions"], txs, strict=True):
        size = fields[11]
        if key != tx["transaction_hash"] or (labels[key], paid) != (
            fields[4],
            fields[6],
        ):
            raise ValueError("transaction charge")
        if msg:
            if fields[10] != labels[msg] or msg in delivered:
                raise ValueError("internal input")
            delivered[msg] = key
        sent.update(fields[12 : 12 + size])
        fields = fields[12 + size :]
        fees += paid
        forwarded += fwd
    if fields or len(sent) != row[5][-1][4] or fees != row[5][-1][2]:
        raise ValueError("fee projection")
    received = {labels[msg] for msg in delivered}
    if not sent <= received:
        raise ValueError("undelivered output")
    remaining = [
        (key, msg) for msg, key in delivered.items() if labels[msg] not in sent
    ]
    if returned is None:
        if remaining:
            raise ValueError("unclassified input")
        return fees, forwarded, 0
    key, msg, value = returned
    if remaining != [(key, msg)] or not value:
        raise ValueError("fee return identity")
    return fees, forwarded, value


def prepare(rows, commands, labels, observations):
    inputs = [str(len(rows))]
    expected = []
    requests = []
    prior = None
    links = returns = fees = 0
    for i, (row, obs) in enumerate(zip(rows, observations, strict=True)):
        old, new, values, returned, txs, roots = obs
        first = i == 0 or rows[i - 1][0] != row[0]
        if first:
            fees = 0
        else:
            if old != prior:
                raise ValueError(("balance link", i))
            links += 1
        prior = new
        command = commands[row[4]["block_root_hash"]][0]
        paid, forwarded, amount = charges(row, command, txs, returned, labels)
        fees += paid
        returns += int(amount > 0)
        (
            start,
            end,
            imports,
            exports,
            collected,
            incoming,
            recovered,
            created,
            minted,
        ) = values
        if (
            start != old[0]
            or end != new[0]
            or recovered != amount
            or end + exports + paid + forwarded != start + imports + minted + amount
            or collected != incoming + created + paid + forwarded
            or new[1] + recovered != old[1] + collected
        ):
            raise ValueError(("state accounting", i))
        requests.extend(roots)
        inputs.append(
            " ".join(
                map(str, [*old, *new, *values, amount, forwarded, int(first), *command])
            )
        )
        expected.append([*new, row[2], fees, paid + forwarded])
    if (links, returns, len(requests)) != (319, 11, 1109):
        raise ValueError("flow coverage")
    return ("\n".join(inputs) + "\n").encode(), expected, requests


def project(d, rows, commands, labels):
    raw = run(
        Path(os.environ["FEE_TOS"]),
        "uv",
        "run",
        "--frozen",
        "--no-sync",
        "python",
        ROOT / "check/block/flow_inputs.py",
        Path(os.environ["BLOCK_LOG"]),
    )
    if hashlib.sha256(raw).hexdigest() != FIELDS:
        raise ValueError("balance fields")
    observations = list(map(json.loads, raw.splitlines()))
    data, expected, requests = prepare(rows, commands, labels, observations)
    out = subprocess.check_output(
        [
            "lean",
            "-DwarningAsError=true",
            "--run",
            ROOT / "check/recovery/SuccessorOracle.lean",
            "flows",
        ],
        cwd=d,
        input=data,
    )
    if [list(map(int, line.split())) for line in out.splitlines()] != expected:
        raise ValueError("value flow replay")
    print(
        "PASS 366 balance transitions 319 links 11 fee returns 2562 edits", flush=True
    )
    return requests, (observations, data)


def marker(label, digest, pin):
    return f"{PREFIX} {label} {digest} {pin} 366 flows 732 balances 11 returns {CODEC}"


def check(d, requests, binary, label, digest, pin):
    causal.check_cells(
        d, requests, binary, label, {"canonical": False, "roots": 1}, CODEC
    )
    print(marker(label, digest, pin), flush=True)


def validate(log, paired):
    expected = [marker(*entry) for entry in paired]
    if (
        not expected
        or [line for line in log.splitlines() if line.startswith(PREFIX)] != expected
    ):
        raise ValueError("missing, out-of-order or changed balance transcripts")
