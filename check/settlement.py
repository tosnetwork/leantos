"""Match account postings to the complete block flow and internal deliveries."""

import hashlib
import json
import os
import subprocess
from pathlib import Path

import causal
from compare import ROOT, run

FIELDS = "c15f53940cf4d6dbdac1cdf523451b35758e049503340a0b7f92ff513e8fcc2a"
CODEC = "bdc0002c045f7e680db005c3ed58dfa101f4c01cb5f391817eec35c315c83a39"
PREFIX = "Settlement transcript"


def wires(data, labels, ms):
    data.append(len(ms))
    for name, coins, fwd in ms:
        data.extend((labels[name], coins, fwd))


def prepare(labels, accounts, flows, observations):
    entries, verified = flows
    count, *commands = verified.splitlines()
    lines = [count.decode()]
    expected = []
    requests = []
    delivered = recovered = empty = 0
    for groups, entry, cmd, obs in zip(
        accounts, entries, commands, observations, strict=True
    ):
        old, post, values, returned, txs, _ = entry
        opening, closing, routes, a, b = obs
        if (
            (opening, closing) != (old[0], post[0])
            or values[2]
            or values[3]
            or values[8]
        ):
            raise ValueError("expected a closed block")
        requests.extend((a, b))
        incoming = []
        outgoing = []
        by_tx = {}
        for (key, received, sent), (digest, _, msg, fee) in zip(
            routes, txs, strict=True
        ):
            if (
                key != digest
                or key in by_tx
                or [(k, f) for k, _, f in received] != ([(msg, fee)] if msg else [])
            ):
                raise ValueError("message binding")
            by_tx[key] = (received, sent)
            incoming.extend(received)
            outgoing.extend(sent)
        special = []
        if returned:
            target, msg, value = returned
            special = [[msg, value, 0]]
            if by_tx[target][0] != special:
                raise ValueError("recovery input")
        if sorted(incoming) != sorted(outgoing + special) or len(
            {k for k, _, _ in incoming}
        ) != len(incoming):
            raise ValueError("delivery amounts")
        delivered += len(outgoing)
        recovered += len(special)
        empty += not groups
        fields = list(map(int, cmd.split()))
        data = [len(fields), *fields]

        wires(data, labels, special)
        data.append(len(groups))
        before = after = 0
        for key, first, last, records, _, _ in groups:
            data.append(labels[key])
            before += first[3]
            after += last[3]
            for state, prior, time, balance, _ in (first, last):
                data.extend((labels[state], labels[prior], time, balance))
            for tx, lt, credit, amount in records:
                received, sent = by_tx.pop(tx)
                if credit != sum(v for _, v, _ in received) or amount != sum(
                    v + f for _, v, f in sent
                ):
                    raise ValueError("posting amounts")
                data.append(lt)
                wires(data, labels, received)
                wires(data, labels, sent)
        if by_tx or before > opening or opening - before != closing - after:
            raise ValueError("residual balance")
        lines.append(" ".join(map(str, data)))
        expected.append([opening - before, before, after, sum(t[1] for t in txs)])
    if (len(requests), empty, delivered, recovered) != (732, 144, 112, 11):
        raise ValueError("settlement inventory")
    return ("\n".join(lines) + "\n").encode(), expected, requests


def project(d, labels, accounts, flows):
    raw = run(
        Path(os.environ["FEE_TOS"]),
        "uv",
        "run",
        "--frozen",
        "--no-sync",
        "python",
        ROOT / "check/block/settlement_inputs.py",
        Path(os.environ["BLOCK_LOG"]),
    )
    if hashlib.sha256(raw).hexdigest() != FIELDS:
        raise ValueError("settlement fields")
    data, expected, requests = prepare(
        labels, accounts, flows, map(json.loads, raw.splitlines())
    )
    out = subprocess.check_output(
        [
            "lean",
            "-DwarningAsError=true",
            "--run",
            ROOT / "check/recovery/SuccessorOracle.lean",
            "settlements",
        ],
        cwd=d,
        input=data,
    )
    if [list(map(int, line.split())) for line in out.splitlines()] != expected:
        raise ValueError("settlement replay")
    print(
        "PASS 366 closed blocks 144 empty 112 deliveries 11 returns 1908 edits",
        flush=True,
    )
    return requests, data


def marker(label, digest, pin):
    return (
        f"{PREFIX} {label} {digest} {pin} 366 blocks 732 account dictionaries {CODEC}"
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
        or [line for line in log.splitlines() if line.startswith(PREFIX)] != expected
    ):
        raise ValueError("missing, out-of-order or changed settlement transcripts")
