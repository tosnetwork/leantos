"""Actual stateless compressed proof and update reads, including incorrect child depths."""

import subprocess
from base64 import b64encode

from cells.compressed import packet, verify_packets, word
from cells.visit import pack

from cells import admission, readers


def direct(depth, update, rows):
    count = depth + update
    edges = b"\xff" * (count // 8) + (
        bytes([256 - (1 << (8 - count % 8))]) if count % 8 else b""
    )
    types = (
        (b"\x12\x46" if update else b"\x11\x24")
        + b"\x11\x24"
        + b"\x01\x80" * (depth - 2)
        + b"\x10\x22"
    )
    return (
        word(1)
        + word(0)
        + word(depth + 1)
        + types
        + edges
        + b"".join(b"\x01" + head[2:] for head, _ in rows if head[2:])
    )


def cases():
    for update in (False, True):
        faults = [None, (0, 1), (1, 1), (1, 34)]
        faults.extend(((0, 33), (0, 66), (0, 68)) if update else ((0, 34),))
        for depth in range(2, 55 if update else 71):
            for damage in faults:
                graph, table = admission.graph(depth, update, damage)
                wire = packet(1, direct(depth, update, graph))
                entries = [table[i : i + 34] for i in range(0, len(table), 34)]
                trace = []
                for head, refs in graph:
                    key = (
                        head
                        + b"".join(entries[j][32:] for j in refs)
                        + b"".join(entries[j][:32] for j in refs)
                    )
                    trace.extend([len(key), *key])
                ok = damage is None
                expected = [int(ok), *(entries[0] if ok else b""), *trace]
                receipt = (
                    f"{depth}/{entries[0][:32].hex().upper()},".encode() if ok else None
                )
                yield wire, table, expected, receipt


def replay(d, oracle, tools):
    readers.verify(readers.HERE, readers.SOURCES)
    readers.verify(tools, readers.TOOLS)
    rows = list(cases())
    payload = pack([[len(wire), *wire, *table] for wire, table, _, _ in rows])
    results = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        cwd=d,
        input=payload,
        timeout=120,
    ).splitlines()
    valid = []
    invalid = []
    expected = []
    for line, (wire, _, want, receipt) in zip(results, rows, strict=True):
        if list(map(int, line.split())) != want:
            raise ValueError(("direct structure", wire[:16]))
        if receipt is None:
            invalid.append(b64encode(wire))
        else:
            valid.append(b64encode(wire))
            expected.append(receipt)
    if (len(valid), len(invalid), len(set(valid + invalid))) != (122, 594, 716):
        raise ValueError("direct inventory")
    verify_packets(d, tools, valid, invalid, expected)
