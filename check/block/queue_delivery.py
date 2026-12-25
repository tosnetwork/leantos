"""Read dequeue commitments and served shard cutoffs from candidate fixtures."""

import base64
import json
import sys
from pathlib import Path

from causal_inputs import request
from flow_inputs import amount
from immediate_inputs import entries, visit
from pytosiq_core import Cell
from pytosiq_core.boc.hashmap.parse import deserialize_hml
from pytosiq_core.tlb.config import ConfigParam25
from pytosiq_core.tlb.transaction import MsgEnvelope, Transaction
from queue_inputs import destination, word


def frame(row):
    return Cell.one_from_boc(base64.b64decode(row["state"], validate=True))


def state(row):
    ref = row["block"]
    root = frame(row)
    if root.type_ == 3:
        root = root.refs[0]
    h = root.begin_parse()
    if h.load_uint(32) != 0x9023AFE2:
        raise ValueError("expected unsplit neighbor")
    h.load_uint(32)
    depth = h.load_uint(8)
    chain = h.load_int(32)
    prefix = h.load_uint(64)
    if depth > 60:
        raise ValueError("shard depth")
    span = 1 << (64 - depth)
    if (
        prefix % span
        or int(ref["shard"], 16) != prefix + span // 2
        or ref["workchain"] != chain
        or h.load_uint(32) != ref["seqno"]
    ):
        raise ValueError("neighbor state identity")
    h.load_uint(64)
    return root, chain, prefix, span, h.load_uint(64)


def lookup(root, key):
    # Follow the selected path only. The proof need not expose other workchains.
    bits = f"{key:032b}"
    for _ in range(33):
        s = root.begin_parse()
        n, label = deserialize_hml(s, len(bits))
        if n > len(bits) or label.to01() != bits[:n]:
            raise ValueError("workchain label")
        bits = bits[n:]
        if not bits:
            return s.load_ref()
        root = root.refs[int(bits[0])]
        bits = bits[1:]
    raise ValueError("missing shard hashes")


def cutoff(states, seq, current):
    [r] = [
        s
        for s in states
        if s["block"]["workchain"] == -1 and s["block"]["seqno"] == seq
    ]
    mc, _, _, _, lt = state(r)
    chain, prefix = divmod(current, 1 << 64)
    if chain == (1 << 32) - 1:
        return lt, r["block"]["seqno"], frame(r)
    hashes = mc.refs[3].begin_parse()
    if hashes.load_uint(16) != 0xCC26:
        raise ValueError("masterchain extra")
    node = lookup(hashes.load_maybe_ref(), chain)
    for i in range(61):
        s = node.begin_parse()
        if s.load_bit() == 0:
            if s.load_uint(4) not in (10, 11):
                raise ValueError("shard descriptor")
            s.load_uint(128)
            return s.load_uint(64), r["block"]["seqno"], frame(r)
        node = node.refs[(prefix >> (63 - i)) & 1]
    raise ValueError("shard depth")


def witness(ctx, msg, env):
    envelope = MsgEnvelope.deserialize(env.begin_parse())
    k = 96 - envelope.cur_addr.use_dest_bits
    if not 0 <= k <= 96 or envelope.emitted_lt is not None:
        raise ValueError("regular messages expected")
    mask = (1 << k) - 1
    current = (word(envelope.msg.info.src) & mask) | (
        word(envelope.msg.info.dest) & ~mask
    )
    dest = destination(envelope)
    chain, prefix = divmod(dest, 1 << 64)
    emitted = envelope.msg.info.created_lt
    matches = []
    for row in ctx["states"]:
        if row["block"]["workchain"] % (1 << 32) != chain:
            continue
        st, _, base, span, end = state(row)
        if not base <= prefix < base + span:
            continue
        q = st.refs[0].begin_parse()
        q.load_maybe_ref()
        q.load_uint(64)
        info = q.load_maybe_ref()
        if not info:
            continue
        for key, record in visit(info, 96):
            shard, mc = divmod(int(key, 16), 1 << 32)
            lt = record.load_uint(64)
            last = record.load_uint(256)
            if record.remaining_bits or record.remaining_refs:
                raise ValueError("processed suffix")
            if (lt, last) != (emitted, msg):
                continue
            source, ref, master = cutoff(ctx["states"], mc, current)
            matches.append(
                (
                    [
                        current,
                        dest,
                        int.from_bytes(env.hash, "big"),
                        chain,
                        base,
                        span,
                        shard,
                        mc,
                        ref,
                        lt,
                        last,
                        source,
                        end,
                    ],
                    [request(n, "cell") for n in (frame(row), master, env)],
                )
            )
    [result] = matches
    return result


def project(ctx):
    block = Cell.one_from_boc(base64.b64decode(ctx["block"], validate=True))
    for h, s in entries(block.refs[3].refs[1]).items():
        value = s.load_coins()
        if s.load_bit():
            raise ValueError("extra currency")
        if s.load_uint(3) != 6:
            continue
        tag = 12 + s.load_bit()
        short_fields = s.load_uint(352) if tag == 13 else None
        full = s.load_ref() if tag == 12 else None
        lt = s.load_uint(63 if tag == 12 else 64)
        [prev] = ctx["prev"]
        [src] = [r for r in ctx["states"] if r["block"] == prev]
        prior, *_ = state(src)
        root = prior.refs[0].begin_parse().load_maybe_ref()
        [env] = [node.load_ref() for key, node in visit(root, 352) if key[-64:] == h]
        fields, cells = witness(ctx, int(h, 16), env)
        if (
            s.remaining_bits
            or s.remaining_refs
            or value != 0
            or env.refs[0].hash.hex().upper() != h
            or (tag == 13 and short_fields != fields[2] * 2**96 + fields[1])
            or (tag == 12 and full.hash != env.hash)
        ):
            raise ValueError("dequeue record")
        yield (
            [int(ctx["block_id"]["root_hash"], 16), int(h, 16), tag, lt, *fields],
            cells,
        )


def env_num(c):
    return int.from_bytes(c.hash, "big")


def price(context):
    [top] = [
        row for row in context["states"] if row["block"] == context["top_masterchain"]
    ]
    mc, *_ = state(top)
    extra = mc.refs[3].begin_parse()
    if extra.load_uint(16) != 0xCC26:
        raise ValueError("missing master config")
    extra.load_maybe_ref()
    extra.load_bytes(32)
    prices = (
        extra.load_ref()
        .begin_parse()
        .load_hashmap(32, value_deserializer=lambda x: x.load_ref())[25]
    )
    return ConfigParam25.deserialize(prices.begin_parse()).next_frac, prices


def route(contexts, positions):
    j = positions[1]
    blocks = [
        Cell.one_from_boc(base64.b64decode(contexts[n]["block"], validate=True))
        for n in positions
    ]
    src, mid, final, removed = blocks
    [key] = entries(src.refs[3].refs[1])
    if key not in entries(removed.refs[3].refs[1]):
        raise ValueError("missing delayed dequeue")

    def record(b, inbound, tag):
        stream = entries(b.refs[3].refs[0 if inbound else 1])[key]
        fee = stream.load_coins() if inbound else 0
        value = stream.load_coins()
        if stream.load_bit():
            raise ValueError("extra currency in route")
        cell = stream.to_cell()
        if stream.load_uint(3) != tag or stream.remaining_refs != 2:
            raise ValueError("message route tag")
        declared = stream.load_coins() if inbound else 0
        if fee != declared or stream.remaining_bits:
            raise ValueError("import augmentation")
        return cell, fee, value

    new, _, offered = record(src, False, 1)
    entered, cut, imported = record(mid, True, 5)
    transit, _, exported = record(mid, False, 3)
    delivered, charged, received = record(final, True, 4)
    before, issuer = new.refs
    after, reimport = transit.refs
    target = delivered.refs[1]
    if (
        before.hash != entered.refs[0].hash
        or after.hash != entered.refs[1].hash
        or reimport.hash != entered.hash
        or delivered.refs[0].hash != after.hash
        or before.refs[0].hash.hex().upper() != key
        or after.refs[0].hash != before.refs[0].hash
    ):
        raise ValueError("route envelope links")
    a, b = [MsgEnvelope.deserialize(c.begin_parse()) for c in (before, after)]
    info = a.msg.info

    def metadata(m):
        if m.metadata is None:
            return None
        meta = m.metadata
        return (
            meta.depth,
            meta.initiator_addr.wc,
            meta.initiator_addr.hash_part,
            meta.initiator_lt,
        )

    if (
        metadata(a) != metadata(b)
        or a.next_addr.use_dest_bits != b.cur_addr.use_dest_bits
        or a.emitted_lt is not None
        or b.emitted_lt is not None
        or info.ihr_fee
        or not info.ihr_disabled
    ):
        raise ValueError("route metadata")
    source_tx = Transaction.deserialize(issuer.begin_parse())
    target_tx = Transaction.deserialize(target.begin_parse())
    stream = issuer.refs[0].begin_parse()
    stream.load_maybe_ref()
    outputs = stream.load_dict(15, value_deserializer=lambda x: x.load_ref())
    if (
        source_tx.account_addr_hex.upper() != info.src.hash_part.hex().upper()
        or target_tx.account_addr_hex.upper() != info.dest.hash_part.hex().upper()
        or sum(c.hash == before.refs[0].hash for c in outputs.values()) != 1
        or target.refs[0].begin_parse().load_maybe_ref().hash != before.refs[0].hash
    ):
        raise ValueError("message transaction endpoints")
    frac, config = price(contexts[j])
    return [
        *positions,
        *map(env_num, blocks),
        int(key, 16),
        env_num(before),
        env_num(after),
        destination(a),
        destination(b),
        info.created_lt,
        source_tx.lt,
        target_tx.lt,
        amount(info.value),
        info.fwd_fee,
        a.fwd_fee_remaining,
        b.fwd_fee_remaining,
        offered,
        imported,
        exported,
        received,
        cut,
        charged,
        frac,
    ], [
        request(c, "cell")
        for c in (
            new,
            entered,
            transit,
            delivered,
            before,
            after,
            issuer,
            target,
            before.refs[0],
            config,
        )
    ]


if __name__ == "__main__":
    contexts = list(map(json.loads, Path(sys.argv[1]).read_bytes().splitlines()))
    receipts = [receipt for ctx in contexts for receipt in project(ctx)]
    # Identify each four-block relay by its frozen context positions. The
    # second set stores source and destination workchains in separate groups.
    routes = [route(contexts, order) for order in ((0, 1, 2, 3), (8, 10, 11, 9))]
    print(json.dumps([receipts, routes], separators=(",", ":")))
