"""Extract previous logical times and message header witnesses from REL02."""

import base64
import json
import sys
from pathlib import Path

from pytosiq_core import Cell
from pytosiq_core.tlb.transaction import Transaction


def index(node, cells):
    key = node.hash.hex().upper()
    if key not in cells:
        cells[key] = node
        for child in node.refs:
            index(child, cells)


def request(cell, kind):
    return [cell.hash.hex().upper(), kind, base64.b64encode(cell.to_boc()).decode()]


def project(context, result):
    root = Cell.one_from_boc(base64.b64decode(context["block"], validate=True))
    if root.hash.hex().upper() != result["block_root_hash"]:
        raise ValueError("block identity")
    cells = {}
    index(root, cells)
    rows = []
    requests = []
    for tx in result["transactions"]:
        cell = cells[tx["transaction_hash"]]
        t = Transaction.deserialize(cell.begin_parse())
        requests.append(request(cell, "Transaction"))
        s = cell.refs[0].begin_parse()
        inbound = s.load_maybe_ref()
        outputs = (
            s.load_dict(15, value_deserializer=lambda value: value.load_ref()) or {}
        )
        if sorted(outputs) != list(range(t.outmsg_cnt)):
            raise ValueError("non-contiguous outputs")
        header = [0, None, None, 0]
        if inbound:
            requests.append(request(inbound, "Message"))
            info = t.in_msg.info
            if info.dest.hash_part.hex().upper() != t.account_addr_hex.upper():
                raise ValueError("input destination")
            src = inbound.begin_parse()
            if src.load_bit() == 0:
                header = [
                    1,
                    info.src.hash_part.hex().upper(),
                    info.dest.hash_part.hex().upper(),
                    info.created_lt,
                ]
            elif src.load_bit() == 0:
                header = [2, None, info.dest.hash_part.hex().upper(), 0]
            else:
                raise ValueError("outbound tag on input")
        for j in range(t.outmsg_cnt):
            requests.append(request(outputs[j], "Message"))
        rows.append([t.prev_trans_lt, *header])
    return [rows, requests]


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
