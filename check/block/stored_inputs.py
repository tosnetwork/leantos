"""Produce native block inputs using only the previous proof read from storage."""

import base64
import json
import sys
from pathlib import Path

from pytosiq_core import Cell
from rebind_inputs import match, rebuild
from root_inputs import proof
from state_inputs import collect


def state(frame):
    cell = Cell.one_from_boc(base64.b64decode(frame, validate=True))
    if cell.type_ != 3 or len(cell.refs) != 1 or proof(cell.refs[0])[1] != frame:
        raise ValueError("stored state proof")
    return cell.refs[0]


def images(path):
    prior = None
    ids, records, slots, proofs = [], [], {}, []
    for line in path.read_bytes().splitlines():
        first, frame, context = json.loads(line)
        post = state(frame)
        ids.append(collect(post, {}, slots, records, proofs))
        if not first:
            if prior is None or "prev_state" in context:
                raise ValueError("stored predecessor")
            block = Cell.one_from_boc(base64.b64decode(context["block"], validate=True))
            old = {}
            match(prior, block.refs[2].refs[0], old)
            rebuilt = rebuild(block.refs[2].refs[1], old, set())
            if proof(rebuilt)[1] != frame:
                raise ValueError("changed successor")
            yield [base64.b64encode(item.to_boc()).decode() for item in (prior, post)]
        elif context is not None:
            raise ValueError("unexpected first context")
        prior = post
    yield [records, ids]


if __name__ == "__main__":
    if len(sys.argv) == 1:
        print(base64.b64encode(state(sys.stdin.read()).to_boc()).decode())
    else:
        for pair in images(Path(sys.argv[1])):
            print(json.dumps(pair, separators=(",", ":")))
