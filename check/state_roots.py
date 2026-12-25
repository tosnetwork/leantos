"""Check all projected level-zero state records and their publication slots."""

import hashlib
import json
import os
import subprocess
from pathlib import Path

import causal
from compare import ROOT, run

FIELDS = "d07c68d2761d14866866f71ae942a0192c0df6c9c3a59fcae4b708766ab7cb29"
CODEC = "ab9b4e942515cf1c480097721f9f5e5702ca81fa989211de5c216084f65595e3"
PREFIX = "State root transcript"


def prepare(inputs, records, states, proofs):
    if (len(records), len(states), len(proofs)) != (25926, 366, 2698):
        raise ValueError("state inventory")
    lines = [str(len(records))]
    sparse = 0
    for i, ((digest, depth), special, odd, payload, refs) in enumerate(records):
        if (
            special not in (0, 1)
            or odd not in (0, 1)
            or any(not 0 <= j < i for j in refs)
            or len(refs) > 4
            or 2 * len(payload) - odd > 255
            or (odd and (not payload or not payload[-1] % 128))
            or not 0 <= depth <= 1024
            or not 0 <= digest < 2**256
        ):
            raise ValueError(("state descriptor", i))
        fields = [digest, depth, special, odd, len(payload), *payload, *refs]
        lines.append(" ".join(map(str, fields)))
        sparse += special
    if sparse != len(proofs):
        raise ValueError("pruned coverage")
    lines.append(str(len(states)))
    for i, ((a, b, c), cmd) in enumerate(zip(states, inputs, strict=True)):
        endpoints = []
        for j in (a, b, c):
            if not 0 <= j < len(records):
                raise ValueError(("state index", i))
            endpoints.extend(records[j][0])
        if endpoints != list(map(int, cmd.split()[:6])):
            raise ValueError(("state binding", i))
        lines.append(f"{a} {b} {c} {cmd}")
    return ("\n".join(lines) + "\n").encode()


def verify(out, records, states):
    lines = out.splitlines()
    for i, (line, ((digest, depth), special, odd, payload, refs)) in enumerate(
        zip(lines[: len(records)], records, strict=True)
    ):
        raw = digest.to_bytes(32, "big")
        if special:
            anchor = b"\x01\x01" + raw + depth.to_bytes(2, "big")
            if line != b"1" or odd or refs or bytes(payload) != anchor:
                raise ValueError(("pruned branch", i))
            continue
        children = [records[j][0] for j in refs]
        expected = (
            bytes([len(refs), 2 * len(payload) - odd])
            + bytes(payload)
            + b"".join(d.to_bytes(2, "big") for _, d in children)
            + b"".join(h.to_bytes(32, "big") for h, _ in children)
        )
        preimage = bytes(map(int, line.split()))
        if (
            depth != max((d + 1 for _, d in children), default=0)
            or preimage != expected
            or hashlib.sha256(preimage).digest() != raw
        ):
            raise ValueError(("state representation", i))
    for i, (line, (_, _, j)) in enumerate(
        zip(lines[len(records) :], states, strict=True)
    ):
        if list(map(int, line.split())) != [i + 1, records[j][0][0]]:
            raise ValueError(("state publication", i))


def inventory():
    raw = run(
        Path(os.environ["FEE_TOS"]),
        "uv",
        "run",
        "--frozen",
        "--no-sync",
        "python",
        ROOT / "check/block/state_inputs.py",
        Path(os.environ["BLOCK_LOG"]) / "contexts",
    )
    if hashlib.sha256(raw).hexdigest() != FIELDS:
        raise ValueError("state records")
    return json.loads(raw)


def project(d, inputs):
    records, states, proofs = inventory()
    data = prepare(inputs, records, states, proofs)
    out = subprocess.check_output(
        [
            "lean",
            "-DwarningAsError=true",
            "--run",
            ROOT / "check/recovery/SuccessorOracle.lean",
            "state-roots",
        ],
        cwd=d,
        input=data,
    )
    verify(out, records, states)
    print(
        "PASS 23228 ordinary records 2698 pruned anchors 1098 state slots 52950 edits",
        flush=True,
    )
    return proofs, data


def marker(label, digest, pin):
    return f"{PREFIX} {label} {digest} {pin} 366 blocks 2698 pruned anchors {CODEC}"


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
        raise ValueError("missing, out-of-order or changed state root transcripts")
