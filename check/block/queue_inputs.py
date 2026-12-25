"""Project the queue at both authenticated state roots for the offline candidates."""

import base64
import json
import sys
from pathlib import Path

from causal_inputs import request
from immediate_inputs import entries, visit
from pytosiq_core import Cell
from pytosiq_core.tlb.block import BlockInfo
from pytosiq_core.tlb.transaction import MsgEnvelope


def word(addr):
    return (addr.wc % (1 << 32)) * (1 << 64) + int.from_bytes(addr.hash_part[:8], "big")


def destination(msg):
    bits = msg.next_addr.use_dest_bits
    if not 0 <= bits <= 96:
        raise ValueError("routing bits")
    mask = (1 << (96 - bits)) - 1
    return (word(msg.msg.info.src) & mask) | (word(msg.msg.info.dest) & ~mask)


def queue(c, full):
    if c.type_ != -1:
        raise ValueError("pruned queue")
    s = c.begin_parse()
    child = s.load_maybe_ref()
    minimum = s.load_uint(64)
    rows = []
    if child:
        for key, r in visit(child, 352):
            route, message = divmod(int(key, 16), 1 << 256)
            emitted = r.load_uint(64)
            stored = r.load_uint(64)
            envelope = r.load_ref()
            msg = MsgEnvelope.deserialize(envelope.begin_parse())
            time = (
                msg.emitted_lt
                if msg.emitted_lt is not None
                else msg.msg.info.created_lt
            )
            if (
                r.remaining_bits
                or r.remaining_refs
                or time != emitted
                or message != int.from_bytes(envelope.refs[0].hash, "big")
                or route != destination(msg)
            ):
                raise ValueError("queue leaf")
            rows.append(
                [route, message, int.from_bytes(envelope.hash, "big"), emitted, stored]
            )
    if full:
        s.load_maybe_ref()
        # Present extra#0, empty dispatch queue with zero augmentation, explicit size.
        if s.load_uint(71) != (1 << 70) + 1:
            raise ValueError("dispatch suffix")
        size = s.load_uint(48)
    else:
        size = len(rows)
    if s.remaining_bits or s.remaining_refs:
        raise ValueError("queue suffix")
    return [size, minimum, rows]


def descriptors(c):
    rows = []
    for key, s in entries(c).items():
        s.load_coins()
        if s.load_bit():
            raise ValueError("extra currency descriptor")
        tag = s.load_uint(3)
        if tag == 6:
            tag = 12 + s.load_bit()
        if tag in (0, 2):
            continue
        previous = route = 0
        if tag == 13:
            envelope = s.load_uint(256)
            route = s.load_uint(96)
            s.load_uint(64)
        else:
            env = s.load_ref()
            envelope = int.from_bytes(env.hash, "big")
            if env.refs[0].hash.hex().upper() != key:
                raise ValueError("descriptor message")
            if tag == 12:
                s.load_uint(63)
            elif tag in (1, 3, 4, 7):
                other = s.load_ref()
                if tag == 7:
                    transit = other.begin_parse()
                    if transit.load_uint(3) != 5 or other.refs[1].hash != env.hash:
                        raise ValueError("requeue import")
                    previous = int.from_bytes(other.refs[0].hash, "big")
            else:
                raise ValueError("unsupported export")
        if s.remaining_bits or s.remaining_refs:
            raise ValueError("descriptor suffix")
        rows.append([int(key, 16), tag, envelope, previous, route])
    return rows


def row(a, b, old, new, desc, full):
    fields = [a, b, queue(old, full), queue(new, full), descriptors(desc)]
    cells = [request(c, "cell") for c in (old, new, desc)]
    return fields, cells


def project(ctx):
    block = Cell.one_from_boc(base64.b64decode(ctx["block"], validate=True))
    if block.hash.hex().upper() != ctx["block_id"]["root_hash"]:
        raise ValueError("queue block")
    info = BlockInfo.deserialize(block.refs[0].begin_parse())
    [previous] = ctx["prev"]
    [source] = [d for d in ctx["states"] if d["block"] == previous]
    proof = Cell.one_from_boc(base64.b64decode(source["state"], validate=True))
    prior = proof.refs[0] if proof.type_ == 3 else proof
    update = block.refs[2]
    before, post = update.refs
    data = update.bits.tobytes()
    if (
        update.type_ != 4
        or len(data) != 69
        or data[0] != 4
        or prior.get_hash(0) != data[1:33]
        or before.get_hash(0) != data[1:33]
        or post.get_hash(0) != data[33:65]
        or prior.begin_parse().load_uint(32) != 0x9023AFE2
        or post.begin_parse().load_uint(32) != 0x9023AFE2
    ):
        raise ValueError("state roots")
    return [
        block.hash.hex(),
        data[1:33].hex(),
        data[33:65].hex(),
        *row(
            info.start_lt,
            info.end_lt,
            prior.refs[0],
            post.refs[0],
            block.refs[3].refs[1],
            True,
        ),
    ]


if __name__ == "__main__":
    base = Path(sys.argv[1])
    for line in (base / "input").read_bytes().splitlines():
        print(json.dumps(project(json.loads(line)), separators=(",", ":")))
    old, new, desc = [
        Cell.one_from_boc((base / (name + ".boc")).read_bytes())
        for name in ("old", "next", "descriptors")
    ]
    print(
        json.dumps(
            [
                "requeue",
                old.hash.hex(),
                new.hash.hex(),
                *row(50000, 51000, old, new, desc, False),
            ],
            separators=(",", ":"),
        )
    )
