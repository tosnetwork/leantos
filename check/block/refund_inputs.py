"""Project the failed internal transfers from REL02 and the associated prices."""

import base64
import json
import sys
from pathlib import Path

from causal_inputs import index, request
from flow_inputs import amount
from pytosiq_core import Cell
from pytosiq_core.tlb.account import Account
from pytosiq_core.tlb.config import ConfigParam18, ConfigParam21, ConfigParam25
from pytosiq_core.tlb.transaction import Transaction
from root_inputs import proof


def config(master):
    extra = master.refs[3].begin_parse()
    if extra.load_uint(16) != 0xCC26:
        raise ValueError("master state extra")
    extra.load_maybe_ref()
    extra.load_bytes(32)
    cfg = (
        extra.load_ref()
        .begin_parse()
        .load_hashmap(32, value_deserializer=lambda x: x.load_ref())
    )
    storage = ConfigParam18.deserialize(cfg[18].begin_parse())
    if set(storage) != {0} or storage[0].utime_since:
        raise ValueError("expected a single storage period")
    rent = storage[0]
    gas = ConfigParam21.deserialize(cfg[21].begin_parse())
    route = ConfigParam25.deserialize(cfg[25].begin_parse())
    return [
        rent.bit_price_ps,
        rent.cell_price_ps,
        gas.flat_gas_limit,
        gas.flat_gas_price,
        gas.other.gas_price,
        route.lump_price,
        route.bit_price,
        route.cell_price,
        route.first_frac,
    ], [cfg[k] for k in (18, 21, 25)]


def state(root, expected, address):
    # A Merkle update may prune siblings or descendants. Match the physical
    # account's level-zero hash, not the representation hash of a proof node.
    stack = [root.refs[1]]
    seen = set()
    while stack:
        c = stack.pop()
        if c.hash in seen:
            continue
        seen.add(c.hash)
        if c.type_ == -1 and c.get_hash(0) == expected:
            a = Account.deserialize(c.begin_parse())
            if (
                a.addr.wc
                or a.addr.hash_part.hex().upper() != address
                or a.storage_stat.due_payment
            ):
                raise ValueError("failed account")
            return a, c
        stack.extend(c.refs)
    raise ValueError("missing account in update")


def message(m):
    v = m.info
    if not v.ihr_disabled or v.ihr_fee or v.src.wc or v.dest.wc:
        raise ValueError("expected basechain internal transfer")
    return [
        v.src.hash_part.hex().upper(),
        v.dest.hash_part.hex().upper(),
        amount(v.value),
        v.fwd_fee,
        int(v.bounce),
        int(v.bounced),
        v.created_lt,
    ]


def project(context, result):
    root = Cell.one_from_boc(base64.b64decode(context["block"], validate=True))
    if root.hash.hex().upper() != result["block_root_hash"]:
        raise ValueError("block identity")
    cells = {}
    index(root, cells)
    txs = []
    for entry in result["transactions"]:
        cell = cells[entry["transaction_hash"]]
        t = Transaction.deserialize(cell.begin_parse())
        s = cell.refs[0].begin_parse()
        inbound = s.load_maybe_ref()
        outputs = s.load_dict(15, value_deserializer=lambda x: x.load_ref()) or {}
        txs.append((cell, t, inbound, outputs))
    for failed, t, inbound, outputs in txs:
        if not t.description.aborted:
            continue
        d = t.description
        b = d.bounce
        if (
            d.credit_first
            or d.compute_ph.success
            or d.storage_ph.storage_fees_due
            or b.type_ != "ok"
            or set(outputs) != {0}
        ):
            raise ValueError("expected successful bounce after failed compute")
        outgoing = outputs[0]
        (origin,) = [
            cell
            for cell, _, _, outs in txs
            if set(outs) == {0} and outs[0].hash == inbound.hash
        ]
        (receipt,) = [
            cell for cell, _, msg, _ in txs if msg and msg.hash == outgoing.hash
        ]
        account = t.account_addr_hex.upper()
        old, pre = state(root.refs[2].refs[0], t.state_update.old_hash, account)
        new, post = state(root.refs[2].refs[1], t.state_update.new_hash, account)
        if old.storage_stat.last_paid > t.now or new.storage_stat.last_paid != t.now:
            raise ValueError("storage time")
        rates, configs = config(
            Cell.one_from_boc(base64.b64decode(context["master_state"], validate=True))
        )
        usage = old.storage_stat.used
        details = [
            amount(old.storage.balance),
            amount(new.storage.balance),
            usage.cells,
            usage.bits,
            t.now - old.storage_stat.last_paid,
            d.storage_ph.storage_fees_collected,
            d.compute_ph.gas_used,
            d.compute_ph.gas_fees,
            b.msg_size.cells,
            b.msg_size.bits,
            b.msg_fees,
            b.fwd_fees,
        ]
        yield [
            result["block_root_hash"],
            message(t.in_msg),
            message(t.out_msgs[0]),
            details,
            rates,
            [request(c, "Transaction") for c in (origin, failed, receipt)]
            + [request(c, "Message") for c in (inbound, outgoing)],
            [[root, "cell", boc] for root, boc in map(proof, (pre, post))]
            + [request(c, "cell") for c in configs],
        ]


if __name__ == "__main__":
    log = Path(sys.argv[1])
    contexts = (log / "contexts").read_bytes().splitlines()
    effects = (log / "TRANSFER_CLI.jsonl").read_bytes().splitlines()[:366]
    for context, result in zip(contexts, effects, strict=True):
        for row in project(json.loads(context)["context"], json.loads(result)):
            print(json.dumps(row, separators=(",", ":")))
