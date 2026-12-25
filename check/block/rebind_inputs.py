"""Bind pruned update branches to the actual previous state in each context."""

import base64
import json
import sys
from pathlib import Path

from pytosiq_core import Cell
from root_inputs import observe, proof


def match(previous, before, old):
    if observe(previous) != observe(before):
        raise ValueError("old observation")
    if before.type_ == 1:
        key = tuple(observe(before))
        if key in old and old[key].to_boc() != previous.to_boc():
            raise ValueError("ambiguous old branch")
        old[key] = previous
        return
    if previous.type_ != -1 or before.type_ != -1 or previous.bits != before.bits:
        raise ValueError("old structure")
    for p, a in zip(previous.refs, before.refs, strict=True):
        match(p, a, old)


def rebuild(after, old, used):
    if after.type_ == 1:
        key = tuple(observe(after))
        result = old[key]
        used.add(key)
    elif after.type_ == -1:
        result = Cell(after.bits, [rebuild(c, old, used) for c in after.refs])
    else:
        raise ValueError("new kind")
    if observe(result) != observe(after):
        raise ValueError("replacement observation")
    return result


def project(line, prior):
    context = json.loads(line)["context"]
    previous = Cell.one_from_boc(base64.b64decode(context["prev_state"], validate=True))
    block = Cell.one_from_boc(base64.b64decode(context["block"], validate=True))
    before, after = block.refs[2].refs
    old = {}
    match(previous, before, old)
    used = set()
    result = rebuild(after, old, used)
    digest, boc = proof(result)
    kept = sum(old[key].type_ == 1 for key in used)
    same = prior is not None and previous.to_boc() == prior.to_boc()
    return result, [
        observe(result),
        same,
        len(old),
        len(used) - kept,
        kept,
        [digest, "cell", boc],
    ]


if __name__ == "__main__":
    prior = None
    for line in Path(sys.argv[1]).read_bytes().splitlines():
        prior, fields = project(line, prior)
        print(json.dumps(fields, separators=(",", ":")))
