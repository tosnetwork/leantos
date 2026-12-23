"""Compose frozen transaction projections with a durable REL02 outbox."""

import hashlib
import json
import os
import subprocess
from pathlib import Path

import round7
from compare import ROOT, run, source
from round2 import TOS

HERE = ROOT / "check/recovery"
PREFIX = "Successor transcript"
TRANSCRIPT = "5ad873b813f22e998c286ac46439513358662083fa22eaa7c471d6dcb7781781"


def model(d):
    rules = d / "Transfer/Rules.lean"
    rules.parent.mkdir(exist_ok=True)
    rules.write_bytes(
        source(ROOT.parent / "tos", TOS, "formal/lean/Transfer/Rules.lean")
    )
    run(
        d,
        "lean",
        "-DwarningAsError=true",
        "-o",
        "Transfer/Rules.olean",
        "Transfer/Rules.lean",
    )
    # Reuse the same arbitrary-width inverse proved in round 13.
    cells = run(
        ROOT,
        "lean",
        "-DwarningAsError=true",
        "-o",
        d / "Cells.olean",
        ROOT / "check/cells/Cells.lean",
    )
    if b"'Cells.Inverse.wordRead'" not in cells or b"sorryAx" in cells:
        raise ValueError(cells)
    for name, src, count in (
        ("Block", ROOT / "check/block/Block.lean", 5),
        ("Successor", HERE / "Successor.lean", 249),
    ):
        proof = run(
            ROOT, "lean", "-DwarningAsError=true", "-o", d / f"{name}.olean", src
        )
        total = proof.count(b"depends on axioms:") + proof.count(
            b"does not depend on any axioms"
        )
        if total != count or b"sorryAx" in proof:
            raise ValueError(proof)
    print(proof.decode(), flush=True)


def negative():
    fixture = Path(os.environ["FEE_TOS"]) / "test/conformance/vectors/block/fixtures"
    blobs = json.loads((fixture / "rel02-negative.blobs.json").read_text())
    cases = list(
        map(json.loads, (fixture / "rel02-negative.jsonl").read_text().splitlines())
    )
    data = "".join(
        json.dumps(
            {
                key: blobs[v["blob"]] if isinstance(v, dict) else v
                for key, v in row["context"].items()
            },
            sort_keys=True,
            separators=(",", ":"),
        )
        + "\n"
        for row in cases
    ).encode()
    if (
        hashlib.sha256(data).hexdigest()
        != "3ccc5d8bdf97f69ad38a0dd8efc2365fc64da159df5d5f7059241df4fc2463e6"
    ):
        raise ValueError("negative block corpus")
    return cases, data


def refusals(engine, commands):
    cases, data = negative()
    raw = subprocess.check_output([engine, "block"], input=data)
    reasons = [
        "state_update_invalid",
        "prev_state_mismatch",
        "transaction_mismatch",
        "transaction_context_mismatch",
        "config_unavailable",
        "master_context_mismatch",
        "pruned_state",
    ]
    refused = []
    for row, result in zip(cases, map(json.loads, raw.splitlines()), strict=True):
        key = row["metadata"]["fixture_id"]
        code = reasons.index(result["reason"]) + 1
        if (
            result != row["effects"]
            or result["outcome"] != "rejected"
            or commands[key] != [[0, 0, code, 0], [[code, 0, 0, 0, 0]]]
        ):
            raise ValueError(("native refusal", key))
        refused.append((code, [2, 1, 0, 0, code, 0]))
    if len(refused) != 26:
        raise ValueError("refusal inventory")
    return refused


def readback(state, labels):
    done, fees, ready, sent = (int(state[k]) for k in ("done", "fees", "ready", "sent"))
    root = labels[state["root"]] if done else 0
    applied = sorted(
        (tuple(map(int, v.split("/")[:2])), labels[k[3:]])
        for k, v in state.items()
        if k.startswith("tx.")
    )
    ids = [item for _, item in applied]
    outputs = [
        int(state[("claimed." if i < sent else "out.") + str(i)]) for i in range(ready)
    ]
    return [root, done, fees, len(ids), ready, sent, *ids, *outputs]


def replay(d, rows, commands, labels, trace, reopens, refused):
    # A segment boundary belongs to the immutable plan, never to caller input.
    plan = [
        [
            int(i == 0 or row[0] != rows[i - 1][0]),
            *commands[row[4]["block_root_hash"]][0],
        ]
        for i, row in enumerate(rows)
    ]
    inputs = [[len(rows)], *plan]
    expected = []
    applied, outputs = [], []
    done = sent = root = fees = 0

    def state():
        return [root, done, fees, len(applied), len(outputs), sent, *applied, *outputs]

    def record(action, code=0):
        inputs.append(action)
        expected.append([code, *state()])

    for index, (kind, pos, msg, durable, cursor) in enumerate(trace, 1):
        if kind == "block":
            if cursor != done:
                result, effects = rows[pos][4:]
                root = labels[result["new_state_hash"]]
                fees += effects[-1][2]
                applied.extend(
                    labels[tx["transaction_hash"]] for tx in result["transactions"]
                )
                outputs.extend(item[2] for item in effects if len(item) == 3)
            done = cursor
            record([0, pos, durable])
        elif kind == "ack":
            sent = cursor
            record([1, pos, msg, durable])
        else:
            raise ValueError(kind)
        if index in reopens:
            if readback(reopens[index], labels) != state():
                raise ValueError(("reopened successor", index))
            record([3])
            if index == 244:
                if (done, sent, len(outputs)) != (226, 14, 64):
                    raise ValueError("pending refusal cut")
                for code, action in refused:
                    record(action, code)
                for _, (command, effects) in round7.controls():
                    record([2, 1, *command], effects[-1][0])
                # A different pre-state with a matching plan (link guard),
                # then a changed post-state against the real plan (identity).
                record([2, 0, 0, *plan[done][2:]])
                record([4, *plan[done][:2], 0, *plan[done][3:]])
                record([3])
    if (len(trace), len(reopens), len(expected)) != (496, 9, 537):
        raise ValueError("successor inventory")
    data = "".join(" ".join(map(str, line)) + "\n" for line in inputs).encode()
    actual = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", HERE / "SuccessorOracle.lean"],
        cwd=d,
        input=data,
    )
    for i, (line, want) in enumerate(zip(actual.splitlines(), expected, strict=True)):
        if list(map(int, line.split())) != want:
            raise ValueError(("successor projection", i, line[:50], want[:7]))
    digest = hashlib.sha256(data + actual).hexdigest()
    if digest != TRANSCRIPT:
        raise ValueError(("successor transcript", digest))
    return inputs[len(rows) + 1 :], expected


def marker(label, digest):
    return f"{PREFIX} {label} {digest} 496 attempts 26 refusals 5 controls 10 restores {TRANSCRIPT}"


def validate(log, engines):
    expected = [marker(*engine) for engine in engines]
    if (
        not expected
        or [s for s in log.splitlines() if s.startswith(PREFIX)] != expected
    ):
        raise ValueError("missing, out-of-order or changed successor transcripts")
