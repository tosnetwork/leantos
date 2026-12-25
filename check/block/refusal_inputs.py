"""Extract the state, master, account and transaction witnesses of REL02 controls."""

import base64
import hashlib
import json
import sys
from pathlib import Path

from account_inputs import selected
from causal_inputs import request
from pytosiq_core import Cell
from pytosiq_core.boc.hashmap.parse import deserialize_hml
from pytosiq_core.tlb.block import BlockInfo
from pytosiq_core.tlb.transaction import Transaction
from root_inputs import observe, proof


def read(raw):
    return Cell.one_from_boc(base64.b64decode(raw, validate=True))


def pointer(t):
    if not t.level_mask.mask:
        return request(t, "cell")
    digest, boc = proof(t)
    return [digest, "cell", boc]


def collect(t, seen):
    key = tuple(observe(t))
    if t.type_ not in (-1, 1) or t.level_mask.mask > 1:
        raise ValueError("update kind")
    if key in seen:
        if t.hash != seen[key].hash:
            raise ValueError("ambiguous observation")
        return
    seen[key] = t
    for child in t.refs:
        collect(child, seen)


def locate(t, h):
    if t.hash.hex().upper() == h:
        return []
    for i, child in enumerate(t.refs):
        route = locate(child, h)
        if route is not None:
            return [i, *route]
    return None


def history_visible(t):
    # McStateExtra on these configurations has shard_hashes, config and a
    # record containing a nonempty prev_blocks dictionary as its first ref.
    custom = t.refs[3]
    if custom.begin_parse().load_uint(16) != 0xCC26 or len(custom.refs) != 3:
        raise ValueError("masterchain extra")
    node = custom.refs[2].refs[0]
    width = 32
    while node.type_ == -1:
        n, label = deserialize_hml(node.begin_parse(), width)
        if n > width or n != len(label) or any(label):
            raise ValueError("zero-state path")
        if width == n:
            return True
        node = node.refs[0]
        width -= n + 1
    if node.type_ != 1:
        raise ValueError("history kind")
    return False


def master(ctx, h, prev):
    if not h.not_master:
        return 0, 0, 0, int(len(prev.refs) > 3 and history_visible(prev)), []
    if "master_block" not in ctx or "master_state" not in ctx:
        return 1, 0, 0, 0, []
    block = read(ctx["master_block"])
    state = read(ctx["master_state"])
    ref = h.master_ref.master
    head = BlockInfo.deserialize(block.refs[0].begin_parse())
    if (
        block.hash != ref.root_hash
        or hashlib.sha256(base64.b64decode(ctx["master_block"], validate=True)).digest()
        != ref.file_hash
        or head.not_master
        or head.seqno != ref.seqno
    ):
        raise ValueError("master identity outside scope")
    return (
        2,
        observe(block.refs[2].refs[1])[0],
        observe(state)[0],
        int(history_visible(state)),
        [pointer(block), pointer(state)],
    )


def project(ctx, positive, expected):
    b = read(ctx["block"])
    prev = read(ctx["prev_state"])
    h = BlockInfo.deserialize(b.refs[0].begin_parse())
    if b.refs[0].hash != positive.refs[0].hash:
        raise ValueError("header outside scope")
    before, post = b.refs[2].refs
    old = {}
    new = {}
    collect(before, old)
    collect(post, new)
    known = list(old)
    needed = [k for k, v in new.items() if v.type_ == 1]
    mode, declared, actual, config, context = master(ctx, h, prev)
    cells = [pointer(b), pointer(prev), *context]
    fields = [
        len(known),
        *(v for pair in known for v in pair),
        len(needed),
        *(v for pair in needed for v in pair),
        observe(prev)[0],
        observe(before)[0],
        mode,
        declared,
        actual,
        config,
        h.gen_utime,
        h.start_lt,
        len(expected),
    ]
    for tx in expected:
        original = tx["transaction_hash"]
        path = locate(positive.refs[3].refs[2], original)
        if path is None:
            raise ValueError("reference transaction")
        candidate = b.refs[3].refs[2]
        for i in path:
            candidate = candidate.refs[i]
        t = Transaction.deserialize(candidate.begin_parse())
        try:
            selected(prev, t.account_addr_hex)
            visible = 1
        except ValueError as err:
            if str(err) not in ("pruned account path", "pruned shard accounts"):
                raise
            visible = 0
        fields.extend([visible, t.now, t.lt, observe(candidate)[0], int(original, 16)])
        cells.append(pointer(candidate))
    return fields, cells


def generate(log, controls):
    contexts = (log / "contexts").read_bytes().splitlines()
    effects = (log / "TRANSFER_CLI.jsonl").read_bytes().splitlines()
    positive = {}
    for raw, receipt in zip(contexts, effects[:366], strict=True):
        item = json.loads(raw)
        positive[item["fixture_id"]] = (item["context"], json.loads(receipt))
    used = {}
    for ctx in controls:
        h = BlockInfo.deserialize(read(ctx["block"]).refs[0].begin_parse())
        key = f"{h.shard.workchain_id}:{h.seqno}"
        original, result = positive[key]
        b = read(original["block"])
        if b.hash.hex().upper() != result["block_root_hash"]:
            raise ValueError("reference identity")
        used[key] = (original, b, result["transactions"])
        yield project(ctx, b, result["transactions"])
    for original, b, expected in used.values():
        yield project(original, b, expected)


if __name__ == "__main__":
    for row in generate(Path(sys.argv[1]), map(json.loads, sys.stdin)):
        print(json.dumps(row, separators=(",", ":")))
