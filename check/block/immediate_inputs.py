"""Read immediate import/export pairs and actual successor queue fields."""

import base64
import json
import sys
from pathlib import Path

from causal_inputs import request
from pytosiq_core import Cell
from pytosiq_core.boc.hashmap.parse import deserialize_hml
from pytosiq_core.tlb.transaction import MsgEnvelope


def visit(node, width, head=""):
    if node.type_ != -1:
        raise ValueError("pruned message dictionary")
    s = node.begin_parse()
    n, label = deserialize_hml(s, width)
    if n > width or n != len(label):
        raise ValueError("message key")
    bits = head + label.to01()
    if width == n:
        yield f"{int(bits, 2):064X}", s
        return
    if len(node.refs) != 2:
        raise ValueError("message arity")
    for i, child in enumerate(node.refs):
        yield from visit(child, width - n - 1, bits + str(i))


def entries(root):
    if root.type_ != -1:
        raise ValueError("message root")
    node = root.begin_parse().load_maybe_ref()
    return {} if node is None else dict(visit(node, 256))


def queue(post):
    # OutMsgQueueInfo contains the augmented queue minimum even when
    # empty. Skip the processed cursor dictionary, then require extra#0,
    # an empty dispatch queue and an explicit 48-bit size.
    q = post.refs[0]
    if post.type_ != -1 or q.type_ != -1:
        raise ValueError("pruned queue")
    s = q.begin_parse()
    if (
        post.begin_parse().load_uint(32) != 0x9023AFE2
        or s.load_bit() != 0
        or s.load_uint(64) != 0
    ):
        raise ValueError("outbound root")
    s.load_maybe_ref()
    if (
        s.load_bit() != 1
        or s.load_uint(4) != 0
        or s.load_bit() != 0
        or s.load_uint(64) != 0
        or not s.load_bit()
    ):
        raise ValueError("dispatch root")
    size = s.load_uint(48)
    if s.remaining_bits or s.remaining_refs:
        raise ValueError("outbound suffix")
    return size, request(q, "cell")


def project(line):
    context = json.loads(line)["context"]
    block = Cell.one_from_boc(base64.b64decode(context["block"], validate=True))
    post = block.refs[2].refs[1]
    size, q = queue(post)
    inbound, outbound = block.refs[3].refs[:2]
    imports = entries(inbound)
    exports = entries(outbound)
    cells = [q, request(inbound, "cell"), request(outbound, "cell")]
    rows = []
    for key, s in exports.items():
        if s.load_coins() != 0 or s.load_bit() != 0:
            raise ValueError("export value")
        # Remove the leaf augmentation before reconstructing the value.
        out = s.to_cell()
        if s.load_uint(3) != 2 or s.remaining_bits or s.remaining_refs != 3:
            raise ValueError("immediate export")
        env, source, im = s.load_ref(), s.load_ref(), s.load_ref()
        record = imports[key]
        imported = record.load_coins()
        if (
            record.load_coins() != 0
            or record.load_bit() != 0
            or record.to_cell().hash != im.hash
        ):
            raise ValueError("reimport")
        if record.load_uint(3) != 3:
            raise ValueError("immediate import")
        fee = record.load_coins()
        if (
            record.remaining_bits
            or record.remaining_refs != 2
            or record.load_ref().hash != env.hash
        ):
            raise ValueError("import envelope")
        target = record.load_ref()
        if env.refs[0].hash.hex().upper() != key:
            raise ValueError("envelope message")
        envelope = env.begin_parse()
        msg = MsgEnvelope.deserialize(envelope)
        if msg.metadata is None or envelope.remaining_bits or envelope.remaining_refs:
            raise ValueError("envelope metadata")
        if msg.emitted_lt is not None or (
            msg.cur_addr.use_dest_bits,
            msg.next_addr.use_dest_bits,
        ) != (96, 96):
            raise ValueError("local routing")
        meta = msg.metadata
        rows.append(
            [
                key,
                source.hash.hex().upper(),
                target.hash.hex().upper(),
                msg.msg.info.created_lt,
                msg.msg.info.fwd_fee,
                msg.fwd_fee_remaining,
                fee,
                imported,
                meta.depth,
                meta.initiator_addr.hash_part.hex().upper(),
                meta.initiator_lt,
            ]
        )
        cells.extend(request(c, "cell") for c in (out, env, im))
    return block.hash.hex().upper(), size, rows, cells


if __name__ == "__main__":
    for line in Path(sys.argv[1]).read_bytes().splitlines():
        print(json.dumps(project(line), separators=(",", ":")))
