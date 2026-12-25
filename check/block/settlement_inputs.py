"""Read ShardAccounts root augmentations and internal wire values from REL02."""

import base64
import json
import sys
from pathlib import Path

from causal_inputs import index
from flow_inputs import amount
from pytosiq_core import Cell
from pytosiq_core.tlb.block import DepthBalanceInfo
from pytosiq_core.tlb.transaction import Transaction
from root_inputs import proof


def augmented(cell):
    s = cell.begin_parse()
    s.load_maybe_ref()
    total = DepthBalanceInfo.deserialize(s)
    if total.split_depth or s.remaining_bits or s.remaining_refs:
        raise ValueError("account augmentation")
    digest, boc = proof(cell)
    return amount(total.balance), [digest, "cell", boc]


def wire(c, m):
    if c.begin_parse().load_bit() != 0 or m.info.ihr_fee:
        raise ValueError("expected internal wire")
    return [c.hash.hex().upper(), amount(m.info.value), m.info.fwd_fee]


def project(context, result):
    block = Cell.one_from_boc(base64.b64decode(context["block"], validate=True))
    old = Cell.one_from_boc(base64.b64decode(context["prev_state"], validate=True))
    pre, post = block.refs[2].refs
    if block.hash.hex().upper() != result["block_root_hash"] or old.get_hash(
        0
    ) != pre.get_hash(0):
        raise ValueError("block or previous state")
    first, a = augmented(old.refs[1])
    last, b = augmented(post.refs[1])
    cells = {}
    index(block, cells)
    routes = []
    for entry in result["transactions"]:
        c = cells[entry["transaction_hash"]]
        t = Transaction.deserialize(c.begin_parse())
        data = c.refs[0].begin_parse()
        msg = data.load_maybe_ref()
        outs = data.load_dict(15, value_deserializer=lambda s: s.load_ref()) or {}
        if sorted(outs) != list(range(t.outmsg_cnt)):
            raise ValueError("output sequence")
        inbound = []
        if msg and msg.begin_parse().load_bit() == 0:
            inbound = [wire(msg, t.in_msg)]
        sent = [wire(outs[i], m) for i, m in enumerate(t.out_msgs)]
        routes.append([entry["transaction_hash"], inbound, sent])
    return [first, last, routes, a, b]


if __name__ == "__main__":
    log = Path(sys.argv[1])
    contexts = (log / "contexts").read_bytes().splitlines()
    effects = (log / "TRANSFER_CLI.jsonl").read_bytes().splitlines()[:366]
    for context, result in zip(contexts, effects, strict=True):
        print(
            json.dumps(
                project(json.loads(context)["context"], json.loads(result)),
                separators=(",", ":"),
            )
        )
