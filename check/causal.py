"""Check account history and intra-block delivery in the REL02 transaction cells."""

import hashlib
import json
import os
import subprocess
from pathlib import Path

from compare import ROOT, run

FIELDS = "67df2fef8b1bb450832c430e6daa02d8ce99b73766b1ba9960c5502c7b9f1b86"
CODEC = "28c49793c47d01826da6e0802e9abbcd08faaed32c278d0d59c21cbbd6a38eaa"
PREFIX = "Transaction cell transcript"


def history(rows, commands, labels, projections):
    # First collect all senders. Block order is grouped by account, so an
    # authenticated receipt may occur before its sender in the enumeration.
    prior = {}
    seen_inputs = set()
    seen_outputs = set()
    expected = []
    inputs = [str(len(rows))]
    requests = []
    bounced = 0
    for i, (row, (witnesses, cells)) in enumerate(zip(rows, projections, strict=True)):
        first = i == 0 or row[0] != rows[i - 1][0]
        if first:
            prior.clear()
        command = commands[row[4]["block_root_hash"]][0]
        fields = command[4:]
        senders = {}
        details = []
        received = []
        wanted = []
        local = cross = missing = 0
        for j, (prev, kind, src, dest, created) in enumerate(witnesses):
            account, before, after, parent, tx, lt, _, _, _, bounce, msg, n = fields[
                :12
            ]
            outputs = fields[12 : 12 + n]
            fields = fields[12 + n :]
            wanted.append((tx, "Transaction"))
            if msg:
                if msg in seen_inputs:
                    raise ValueError("duplicate input")
                seen_inputs.add(msg)
                wanted.append((msg, "Message"))
                received.append((j, msg, kind, labels.get(src), created, lt, bounce))
            else:
                missing += 1
            for output in outputs:
                if output in seen_outputs:
                    raise ValueError("duplicate output")
                seen_outputs.add(output)
                senders[output] = j, account, lt
                wanted.append((output, "Message"))
            if account in prior:
                k, post, previous_tx, previous_lt = prior[account]
                if (post, previous_tx, previous_lt) != (
                    before,
                    parent,
                    prev,
                ) or prev >= lt:
                    raise ValueError(("account chain", i, j))
                local += k == i
                cross += k != i
            prior[account] = i, after, tx, lt
            details.extend(
                [
                    prev,
                    kind,
                    labels[src] if src else 0,
                    labels[dest] if dest else 0,
                    created,
                ]
            )
        if (
            fields
            or len(witnesses) != command[3]
            or [(labels[key], kind) for key, kind, _ in cells] != wanted
        ):
            raise ValueError(("transaction cells", i))
        requests.extend(cells)
        forward = backward = external = unmatched = 0
        for j, msg, kind, src, created, lt, bounce in received:
            if kind == 2:
                external += 1
            elif kind == 1 and msg not in senders:
                unmatched += 1
            else:
                index, origin, sent = senders.pop(msg)
                if kind != 1 or src != origin or not sent < created < lt:
                    raise ValueError(("message causality", i, j))
                forward += index < j
                backward += index > j
                bounced += bounce
        if senders:
            raise ValueError(("missing delivery", i))
        expected.append([local, cross, forward, backward, unmatched, external, missing])
        inputs.append(" ".join(map(str, [command[3], *details, int(first), *command])))
    totals = list(map(sum, zip(*expected, strict=True)))
    if totals != [79, 356, 57, 55, 11, 49, 404] or (len(requests), bounced) != (860, 6):
        raise ValueError(("causality inventory", totals, bounced))
    return ("\n".join(inputs) + "\n").encode(), expected, requests


def project(d, rows, commands, labels):
    raw = run(
        Path(os.environ["FEE_TOS"]),
        "uv",
        "run",
        "--frozen",
        "--no-sync",
        "python",
        ROOT / "check/block/causal_inputs.py",
        Path(os.environ["BLOCK_LOG"]),
    )
    if hashlib.sha256(raw).hexdigest() != FIELDS:
        raise ValueError("causal input projection")
    data, expected, requests = history(
        rows, commands, labels, map(json.loads, raw.splitlines())
    )
    out = subprocess.check_output(
        [
            "lean",
            "-DwarningAsError=true",
            "--run",
            ROOT / "check/recovery/SuccessorOracle.lean",
            "causal",
        ],
        cwd=d,
        input=data,
    )
    if [list(map(int, line.split())) for line in out.splitlines()] != expected:
        raise ValueError("causal replay")
    print(
        "PASS 79 local 356 cross-block links 112 deliveries 55 receiver-first 659 edits",
        flush=True,
    )
    return requests, data.splitlines()[1:]


def marker(label, digest, pin):
    return f"{PREFIX} {label} {digest} {pin} 576 transactions 284 messages {CODEC}"


def check_cells(d, requests, binary, label, facts, expected_digest):
    data = "".join(
        json.dumps({"type": kind, "mode": 31, "boc": boc}) + "\n"
        for _, kind, boc in requests
    )
    raw = subprocess.check_output([binary, "codec"], cwd=d, input=data.encode())
    transcript = hashlib.sha256()
    for (root, kind, _), line in zip(requests, raw.splitlines(), strict=True):
        result = json.loads(line)
        if (
            result["outcome"] != "accepted"
            or result["root_hashes"] != [root]
            or result["facts"] != facts
        ):
            raise ValueError((label, kind, root))
        transcript.update((json.dumps(result, sort_keys=True) + "\n").encode())
    if transcript.hexdigest() != expected_digest:
        raise ValueError(("cell transcript", label))


def check(d, requests, binary, label, digest, pin):
    check_cells(d, requests, binary, label, {"gen": True, "handwritten": True}, CODEC)
    print(marker(label, digest, pin), flush=True)


def validate(log, paired):
    expected = [marker(*entry) for entry in paired]
    if (
        not expected
        or [line for line in log.splitlines() if line.startswith(PREFIX)] != expected
    ):
        raise ValueError(
            "missing, out-of-order or changed transaction cell transcripts"
        )
