"""Read selected old and new ShardAccount dictionary entries, including absences."""

import base64
import json
import sys
from pathlib import Path

from causal_inputs import index, request
from flow_inputs import amount
from pytosiq_core import Cell, begin_cell
from pytosiq_core.boc.hashmap.parse import deserialize_hml
from pytosiq_core.tlb.account import Account
from pytosiq_core.tlb.block import BlockInfo, DepthBalanceInfo
from pytosiq_core.tlb.transaction import Transaction
from root_inputs import proof


def selected(root, address):
    data = root.refs[1].begin_parse()
    if data.is_special():
        raise ValueError("pruned shard accounts")
    node = data.load_maybe_ref()
    bits = f"{int(address, 16):0256b}"
    # Only an empty dictionary or a mismatched path establishes absence.
    # In particular a pruned subtree on the requested path is inconclusive.
    while node:
        s = node.begin_parse()
        if s.is_special():
            raise ValueError("pruned account path")
        n, label = deserialize_hml(s, len(bits))
        if n > len(bits) or n != len(label):
            raise ValueError("bad dictionary label")
        if label.to01() != bits[:n]:
            break
        bits = bits[n:]
        if not bits:
            total = DepthBalanceInfo.deserialize(s)
            c = s.load_ref()
            return c, s.load_bytes(32), s.load_uint(64), amount(total.balance), False
        node = node.refs[int(bits[0])]
        bits = bits[1:]
    return begin_cell().store_bit(0).end_cell(), bytes(32), 0, 0, True


def cursor(root, key, workchain):
    c, previous, lt, balance, absent = selected(root, key)
    account = Account.deserialize(c.begin_parse())
    if (account is None) != absent:
        raise ValueError("account leaf presence")
    if account is not None:
        if (
            account.addr.hash_part.hex().upper() != key
            or account.addr.wc != workchain
            or amount(account.storage.balance) != balance
        ):
            raise ValueError("account identity or augmented balance")
    elif balance:
        raise ValueError("absent funded account")
    if c.level_mask.mask:
        digest, boc = proof(c)
        raw = [digest, "cell", boc]
    else:
        raw = request(c, "cell")
    return [
        c.get_hash(0).hex().upper(),
        previous.hex().upper(),
        lt,
        balance,
        absent,
    ], raw


def project(context, result):
    block = Cell.one_from_boc(base64.b64decode(context["block"], validate=True))
    old = Cell.one_from_boc(base64.b64decode(context["prev_state"], validate=True))
    before, post = block.refs[2].refs
    if block.hash.hex().upper() != result["block_root_hash"] or old.get_hash(
        0
    ) != before.get_hash(0):
        raise ValueError("block or previous state")
    wc = BlockInfo.deserialize(block.refs[0].begin_parse()).shard.workchain_id
    cells = {}
    index(block, cells)
    accounts = {}
    for entry in result["transactions"]:
        c = cells[entry["transaction_hash"]]
        t = Transaction.deserialize(c.begin_parse())
        received = 0
        body = c.refs[0].begin_parse()
        inbound = body.load_maybe_ref()
        if inbound and inbound.begin_parse().load_bit() == 0:
            received = amount(t.in_msg.info.value)
        sent = sum(amount(m.info.value) + m.info.fwd_fee for m in t.out_msgs)
        key = t.account_addr_hex.upper()
        accounts.setdefault(key, []).append(
            [entry["transaction_hash"], t.prev_trans_lt, received, sent]
        )
    rows = []
    for key, txs in accounts.items():
        first, a = cursor(old, key, wc)
        last, b = cursor(post, key, wc)
        rows.append([key, first, last, txs, a, b])
    return rows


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
