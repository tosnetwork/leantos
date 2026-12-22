"""Bind block-level native hash results to individual original transaction cells."""

import base64
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

from pytosiq_core import Cell
from pytosiq_core.tlb.transaction import Transaction

if not __debug__:
    raise RuntimeError("assertions required")
out = Path(sys.argv[1])
root = Path("test/rel02/corpus").resolve()
fixtures = Path("test/conformance/vectors/block/fixtures")
manifest = json.loads((root / "manifest.json").read_text())
assert (
    hashlib.sha256((root / "manifest.json").read_bytes()).hexdigest()
    == "5c64098de31783df7c27b35e7dd74eccdaecf801fa4baf8d1906a8e62f40a1c1"
)
for key in ("blocks", "supplements"):
    (out / key).write_text("".join(str(root / p) + "\n" for p in manifest[key]))
subprocess.run(
    [
        os.environ["BLOCK_EXPORT"],
        "blocks",
        out / "blocks",
        out / "supplements",
        out / "contexts",
    ],
    check=True,
)
rows = [json.loads(line) for line in (out / "contexts").read_text().splitlines()]
blobs = json.loads((fixtures / "rel02-negative.blobs.json").read_text())
neg = [
    json.loads(line)
    for line in (fixtures / "rel02-negative.jsonl").read_text().splitlines()
]
assert (len(rows), len(neg)) == (366, 26)
data = "".join(
    json.dumps(
        {
            k: blobs[v["blob"]] if isinstance(v, dict) else v
            for k, v in r["context"].items()
        },
        sort_keys=True,
        separators=(",", ":"),
    )
    + "\n"
    for r in rows + neg
).encode()
assert (
    hashlib.sha256(data).hexdigest()
    == "148ca1e1df22e0b3e8d37b91a90a9b455211b4cff253a3ea4c99341e11a000d9"
)


def execute(engine):
    raw = subprocess.check_output([os.environ[engine], "block"], input=data)
    (out / (engine + ".jsonl")).write_bytes(raw)
    results = list(map(json.loads, raw.splitlines()))
    assert len(results) == 392
    return results


effects = execute("TRANSFER_CLI")
assert effects == execute("BLOCK_RUST")


def index(cell, table):
    h = cell.hash.hex().upper()
    if h in table:
        return
    table[h] = cell
    for child in cell.refs:
        index(child, table)


names = {}


def token(h):
    h = h.upper()
    assert len(h) == 64 and len(bytes.fromhex(h)) == 32
    return names.setdefault(h, len(names) + 1)


blocks = {}
for record in manifest["expected"]:
    if record["kind"] == "block":
        current = []
        blocks[record["root_hash"]] = (record, current)
    else:
        current.append(record)
assert len(blocks) == 366
result = {}
links = aborts = bounces = total = messages = empty = 0
for entry, effect in zip(rows, effects[:366], strict=True):
    block = Cell.one_from_boc(base64.b64decode(entry["context"]["block"]))
    key = block.hash.hex().upper()
    r, transactions = blocks.pop(key)
    assert effect["outcome"] == "accepted" and effect["block_root_hash"] == key
    assert effect["new_state_hash"] == r["new_state_hash"]
    cells = {}
    index(block, cells)
    old, post = token(r["old_state_hash"]), token(r["new_state_hash"])
    command = [old, post, 0, len(transactions)]
    expected = []
    fees = sent = received = 0
    seen = {}
    empty += not transactions
    for i, (tx, proof) in enumerate(
        zip(transactions, effect["transactions"], strict=True)
    ):
        assert proof == {
            "transaction_hash": tx["result_hash"],
            "account_hash": tx["account_hash"],
        }
        cell = cells[proof["transaction_hash"]]
        t = Transaction.deserialize(cell.begin_parse())
        assert t.account_addr_hex.upper() == tx["account"] and t.lt == int(tx["lt"])
        assert t.state_update.new_hash.hex().upper() == proof["account_hash"]
        assert (
            t.description.aborted == tx["aborted"]
            and t.description.compute_ph.exit_code == tx["exit_code"]
        )
        s = cell.refs[0].begin_parse()
        inbound = s.load_maybe_ref()
        outs = s.load_dict(15, value_deserializer=lambda value: value.load_ref()) or {}
        assert sorted(outs) == list(range(t.outmsg_cnt))
        hashes = [outs[j].hash.hex().upper() for j in sorted(outs)]
        assert hashes == tx["out_message_hashes"]
        outputs = list(map(token, hashes))
        input_id = token(inbound.hash.hex()) if inbound else 0
        account = token(tx["account"])
        before = token(t.state_update.old_hash.hex())
        after = token(tx["account_hash"])
        prior = token(t.prev_trans_hash.hex())
        h = token(tx["result_hash"])
        if account in seen:
            assert seen[account] == (before, prior, t.prev_trans_lt)
            links += 1
        seen[account] = (after, h, t.lt)
        fee = t.total_fees.tomis
        abort = int(t.description.aborted)
        bounce = int(bool(t.in_msg and getattr(t.in_msg.info, "bounced", False)))
        code = tx["exit_code"]
        assert 0 <= fee < 2**64 and not t.total_fees.other.dict
        fees += fee
        received += bool(input_id)
        sent += len(outputs)
        aborts += abort
        bounces += bounce
        total += 1
        messages += len(outputs)
        command.extend(
            [
                account,
                before,
                after,
                prior,
                h,
                t.lt,
                fee,
                abort,
                code,
                bounce,
                input_id,
                len(outputs),
                *outputs,
            ]
        )
        expected.append(
            [i, 0, h, after, fees, abort, code, bounce, input_id, len(outputs), sent]
        )
        expected.extend([i, j, value] for j, value in enumerate(outputs))
    expected.append([0, post, fees, received, sent])
    result[key] = [command, expected]
assert not blocks and (total, empty, links, aborts, bounces, messages) == (
    576,
    144,
    79,
    6,
    6,
    112,
)
reasons = [
    "state_update_invalid",
    "prev_state_mismatch",
    "transaction_mismatch",
    "transaction_context_mismatch",
    "config_unavailable",
    "master_context_mismatch",
    "pruned_state",
]
for row, effect in zip(neg, effects[366:], strict=True):
    assert effect == row["effects"] and effect["outcome"] == "rejected"
    code = 1 + reasons.index(effect["reason"])
    # Invalid inputs need not contain a decodable state. Zero denotes no publication.
    result[row["metadata"]["fixture_id"]] = [[0, 0, code, 0], [[code, 0, 0, 0, 0]]]
assert len(result) == 392
(out / "expected.json").write_text(json.dumps(result, sort_keys=True))
(out / "labels.json").write_text(json.dumps(names, sort_keys=True))
