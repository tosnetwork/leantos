"""Read projected Merkle update fields using the pinned block fixture decoder."""

import base64
import json
import sys
from pathlib import Path

from bitarray import bitarray
from pytosiq_core import Cell


def observe(cell):
    return [int.from_bytes(cell.get_hash(0), "big"), cell.get_depth(0)]


def proof(cell):
    # The codec interface accepts only level-zero roots. Each state in this
    # corpus carries pruned subtrees. Wrap its actual representation once.
    if cell.level_mask.mask != 1:
        raise ValueError("state level")
    bits = bitarray()
    bits.frombytes(b"\x03" + cell.get_hash(0) + cell.get_depth(0).to_bytes(2, "big"))
    wrapper = Cell(bits, [cell], 3)
    return [wrapper.hash.hex().upper(), base64.b64encode(wrapper.to_boc()).decode()]


def project(raw):
    context = json.loads(raw)["context"]
    block = Cell.one_from_boc(base64.b64decode(context["block"], validate=True))
    previous = Cell.one_from_boc(base64.b64decode(context["prev_state"], validate=True))
    update = block.refs[2]
    if update.type_ != 4 or len(update.bits) != 552:
        raise ValueError("update type or size")
    before, after = update.refs
    states = (previous, before, after)
    return [
        block.hash.hex().upper(),
        [observe(c) for c in states],
        list(update.get_data_bytes()),
        [proof(c) for c in states],
    ]


if __name__ == "__main__":
    for line in Path(sys.argv[1]).read_bytes().splitlines():
        print(json.dumps(project(line), separators=(",", ":")))
