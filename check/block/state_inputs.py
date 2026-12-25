"""Collect distinct physical state cells in child-first order for level-zero replay."""

import base64
import json
import sys
from pathlib import Path

from pytosiq_core import Cell
from root_inputs import observe, proof


def inventory(contexts):
    slots = {}
    records = []
    states = []
    proofs = []

    for line in contexts:
        local = {}
        context = json.loads(line)["context"]
        previous = Cell.one_from_boc(
            base64.b64decode(context["prev_state"], validate=True)
        )
        block = Cell.one_from_boc(base64.b64decode(context["block"], validate=True))
        states.append(
            [
                collect(c, local, slots, records, proofs)
                for c in (previous, *block.refs[2].refs)
            ]
        )
    return records, states, proofs


def collect(c, local, slots, records, proofs):
    ident = id(c)
    if ident in local:
        return local[ident]
    if c.type_ not in (-1, 1) or c.level_mask.mask > 1:
        raise ValueError("state cell type")
    refs = tuple(collect(child, local, slots, records, proofs) for child in c.refs)
    bits = len(c.bits)
    payload = c.get_data_bytes()
    # Intern by explicit structure. Observations are checked on every reuse.
    key = (c.type_, bits, payload, refs)
    expected = observe(c)
    if key not in slots:
        slots[key] = len(records)
        records.append(
            [expected, int(c.type_ == 1), int(bits % 8 != 0), list(payload), refs]
        )
        if c.type_ == 1:
            digest, boc = proof(c)
            proofs.append([digest, "cell", boc])
    i = slots[key]
    if records[i][0] != expected:
        raise ValueError("inconsistent structural occurrence")
    local[ident] = i
    return i


if __name__ == "__main__":
    print(
        json.dumps(
            inventory(Path(sys.argv[1]).read_bytes().splitlines()),
            separators=(",", ":"),
        )
    )
