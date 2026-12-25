"""Align the compressed paths of REL02 account updates, including six insertions."""

import base64
import json
import sys
from pathlib import Path

from causal_inputs import index, request
from flow_inputs import amount
from pytosiq_core import Cell
from pytosiq_core.boc.hashmap.parse import deserialize_hml
from pytosiq_core.tlb.block import DepthBalanceInfo
from pytosiq_core.tlb.transaction import Transaction
from root_inputs import observe, proof


def edge(node, width):
    data = node.begin_parse()
    if data.is_special():
        raise ValueError("pruned changed path")
    n, label = deserialize_hml(data, width)
    if n != len(label) or n > width:
        raise ValueError("bad account label")
    return label.to01(), data


def leaf(s):
    total = DepthBalanceInfo.deserialize(s)
    c = s.load_ref()
    tx = s.load_bytes(32)
    lt = s.load_uint(64)
    if s.remaining_bits or s.remaining_refs:
        raise ValueError("account leaf")
    return [c.get_hash(0).hex().upper(), tx.hex().upper(), lt, amount(total.balance)]


def project(context, result):
    block = Cell.one_from_boc(base64.b64decode(context["block"], validate=True))
    old = Cell.one_from_boc(base64.b64decode(context["prev_state"], validate=True))
    before, post = block.refs[2].refs
    if block.hash.hex().upper() != result["block_root_hash"] or old.get_hash(
        0
    ) != before.get_hash(0):
        raise ValueError("block or previous state")
    cells = {}
    index(block, cells)
    targets = set()
    for entry in result["transactions"]:
        tx = Transaction.deserialize(cells[entry["transaction_hash"]].begin_parse())
        targets.add(f"{int(tx.account_addr_hex, 16):0256b}")
    ops = []
    requests = []

    def same(a, b, shifted):
        if observe(a) != observe(b):
            raise ValueError("changed unselected subtree")
        ops.append([0, observe(a), observe(b), shifted])
        for c in (a, b):
            if c.level_mask.mask:
                digest, boc = proof(c)
                requests.append([digest, "cell", boc])
            else:
                requests.append(request(c, "cell"))

    def skip(bits):
        if bits:
            ops.append([3, len(bits), int(bits, 2)])

    def body(path, a, b, keys):
        if not keys:
            # After a split the old label was shortened. Unchanged payloads
            # include the augmentation and all children below that label.
            same(a.to_cell(), b.to_cell(), True)
            return
        if not all(k.startswith(path) for k in keys):
            raise ValueError("selected account outside branch")
        if len(path) == 256:
            ops.append([1, leaf(a), leaf(b)])
            return
        for bit in ("0", "1"):
            visit(
                path + bit,
                a.load_ref(),
                b.load_ref(),
                {k for k in keys if k.startswith(path + bit)},
            )
        ops.append([2])

    def visit(path, a, b, keys):
        if not keys:
            same(a, b, False)
            return
        width = 256 - len(path)
        x, left = edge(a, width)
        y, right = edge(b, width)
        if x == y:
            body(path + x, left, right, keys)
        else:
            # This corpus adds one leaf at each label split. Preserve the
            # original suffix on the retained branch, even if it also changes.
            if not x.startswith(y):
                raise ValueError("unsupported label replacement")
            retained = x[len(y)]
            for bit in ("0", "1"):
                sub = path + y + bit
                z, payload = edge(right.load_ref(), 256 - len(sub))
                members = {k for k in keys if k.startswith(sub)}
                if bit == retained:
                    if y + bit + z != x:
                        raise ValueError("retained label")
                    body(sub + z, left, payload, members)
                else:
                    if members != {sub + z}:
                        raise ValueError("expected one fresh leaf")
                    ops.append([1, None, leaf(payload)])
                skip(z)
            ops.append([2])
        skip(y)

    visit(
        "",
        old.refs[1].begin_parse().load_maybe_ref(),
        post.refs[1].begin_parse().load_maybe_ref(),
        targets,
    )
    return [ops, requests]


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
