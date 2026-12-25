"""Read native-currency balances and masterchain fee returns from REL02 cells."""

import base64
import json
import sys
from pathlib import Path

from causal_inputs import index, request
from pytosiq_core import Cell
from pytosiq_core.tlb.block import BlockInfo, CurrencyCollection, ValueFlow
from pytosiq_core.tlb.transaction import MsgEnvelope, Transaction


def amount(value):
    if value.other.dict:
        raise ValueError("extra currencies")
    return value.tomis


def balance(state):
    if state.begin_parse().load_uint(32) != 0x9023AFE2:
        raise ValueError("expected unsplit state")
    data = state.refs[2].begin_parse()
    data.load_uint(128)
    return [amount(CurrencyCollection.deserialize(data)) for _ in range(2)]


def special(header, extra):
    if header.not_master:
        if len(extra.refs) != 3:
            raise ValueError("shard extra")
        return None
    custom = extra.refs[3]
    data = custom.begin_parse()
    if data.load_uint(16) != 0xCCA5:
        raise ValueError("masterchain extra")
    # The optional configuration reference follows this subrecord on key blocks.
    signatures = custom.refs[-2 if data.load_bit() else -1].begin_parse()
    signatures.load_maybe_ref()
    recovery = signatures.load_maybe_ref()
    if signatures.load_maybe_ref() is not None:
        raise ValueError("unexpected mint")
    return recovery


def inspect_return(header, recovery):
    record = recovery.begin_parse()
    if record.load_uint(3) != 3 or record.load_coins() != 0 or len(recovery.refs) != 2:
        raise ValueError("immediate recovery input")
    envelope, tx = recovery.refs
    msg = MsgEnvelope.deserialize(envelope.begin_parse())
    info = msg.msg.info
    if (
        msg.fwd_fee_remaining
        or msg.emitted_lt is not None
        or msg.metadata is not None
        or info.src.wc != -1
        or any(info.src.hash_part)
        or info.dest.wc != -1
        or info.fwd_fee
        or info.ihr_fee
        or not info.ihr_disabled
        or not info.bounce
        or info.bounced
        or info.created_lt != header.start_lt
        or info.created_at != header.gen_utime
    ):
        raise ValueError("recovery header")
    return [
        tx.hash.hex().upper(),
        envelope.refs[0].hash.hex().upper(),
        amount(info.value),
    ]


def project(context, result):
    root = Cell.one_from_boc(base64.b64decode(context["block"], validate=True))
    if root.hash.hex().upper() != result["block_root_hash"]:
        raise ValueError("block identity")
    info, flow, update, extra = root.refs
    header = BlockInfo.deserialize(info.begin_parse())
    data = ValueFlow.deserialize(flow.begin_parse())
    if data.type_ != "value_flow":
        raise ValueError("expected original value flow")
    old, new = update.refs
    cells = [flow, old.refs[2], new.refs[2]]
    details = [
        amount(getattr(data, k))
        for k in (
            "from_prev_blk",
            "to_next_blk",
            "imported",
            "exported",
            "fees_collected",
            "fees_imported",
            "recovered",
            "created",
            "minted",
        )
    ]
    recovery = special(header, extra)
    returned = None
    if recovery:
        cells.append(recovery)
        returned = inspect_return(header, recovery)
    entries = {}
    index(root, entries)
    txs = []
    for tx in result["transactions"]:
        cell = entries[tx["transaction_hash"]]
        t = Transaction.deserialize(cell.begin_parse())
        msg = cell.refs[0].begin_parse().load_maybe_ref()
        internal = msg is not None and msg.begin_parse().load_bit() == 0
        txs.append(
            [
                tx["transaction_hash"],
                amount(t.total_fees),
                msg.hash.hex().upper() if internal else None,
                t.in_msg.info.fwd_fee if internal else 0,
            ]
        )
    return [
        balance(old),
        balance(new),
        details,
        returned,
        txs,
        [request(c, "cell") for c in cells],
    ]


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
