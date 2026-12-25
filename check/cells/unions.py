"""Combine independent pruned children and replay masks with both codecs."""

import hashlib
import subprocess

from cells.frames import MODES
from cells.visit import pack

from cells import admission


def encode(masks, update, bad):
    entries = []

    def digest(data):
        h = hashlib.sha256(data).digest()
        entries.append([len(data), *data, *h])
        return h

    def depth(d):
        return d.to_bytes(2, "big")

    def record(h, d):
        return h + depth(d)

    def fields(pairs):
        return b"".join(h for h, _ in pairs) + b"".join(depth(d) for _, d in pairs)

    children = []
    leaves = []
    slots = []
    joined = 0
    for j, m in enumerate(masks):
        joined |= m
        values = [
            (bytes([j * 8 + i + 1]) * 32, 1024 if bad == j else (i + j + 1) * 42)
            for i in range(m.bit_count())
        ]
        packed = fields(values)
        slots.extend([m, *packed])
        data = bytes([1, m]) + packed
        raw = bytes([8 + 32 * m, 2 * len(data)]) + data
        leaves.append(raw)
        children.append((m, [*values, (digest(raw), 0)]))
    stage = joined >> update
    head = (8 * update) + len(masks)
    data = bytes([4]) + fields([obs[0] for _, obs in children]) if update else b"\xab"
    row = bytes([32 * stage + head, 2 * len(data)]) + data
    records = []
    for level in range(4):
        if level and not stage & (1 << (level - 1)):
            continue
        obs = [
            values[(m % 2 ** min(3, level + update)).bit_count()]
            for m, values in children
        ]
        raw = bytes([head + 32 * (stage % 2**level), 2 * len(data)]) + (
            records[-1][0] if records else data
        )
        raw += b"".join(depth(d) for _, d in obs) + b"".join(h for h, _ in obs)
        records.append((digest(raw), 1 + max(d for _, d in obs)))
    output = [stage]
    valid = True
    wrappers = []
    while True:
        valid &= max(d for _, d in records) <= 1024
        for h, d in records:
            output.extend(record(h, d))
        if not stage:
            break
        data = bytes([3]) + record(*records[0])
        q = stage // 2
        wrappers.insert(0, bytes([9 + 32 * q, 70]) + data)
        observations = []
        for level in range(4):
            if level and not q & (1 << (level - 1)):
                continue
            h, d = records[(stage % 2 ** (level + 1)).bit_count()]
            raw = bytes([9 + 32 * (q % 2**level), 70]) + (
                observations[-1][0] if observations else data
            )
            observations.append((digest(raw + depth(d) + h), d + 1))
        records = observations
        stage = q
    request = [
        int(update),
        len(masks),
        len(entries),
        *slots,
        *[v for e in entries for v in e],
    ]
    wires = [(x, [i + 1]) for i, x in enumerate(wrappers)]
    wires.append((row, [len(wrappers) + 1 + j for j in range(len(leaves))]))
    wires.extend((x, []) for x in leaves)
    return request, [int(valid), *output], wires


def samples():
    for a in range(1, 8):
        for b in range(1, 8):
            for update in (False, True):
                for bad in (None, 0, 1):
                    yield encode([a, b], update, bad)
        for k in (3, 4):
            masks = [(a + j - 1) % 7 + 1 for j in range(k)]
            for bad in (None, *range(k)):
                yield encode(masks, False, bad)


def replay(d, oracle):
    cases = list(samples())
    lines = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        input=pack([x[0] for x in cases]),
        cwd=d,
        timeout=60,
    ).splitlines()
    rows = []
    for line, (_, want, wires) in zip(lines, cases, strict=True):
        if list(map(int, line.split())) != want:
            raise ValueError("mask union")
        for mode in MODES:
            rows.append(
                (
                    mode,
                    admission.wire(wires, mode),
                    bytes(want[-34:]),
                    bool(want[0]),
                    False,
                )
            )
    if (len(cases), len(rows), len({r[1] for r in rows}), sum(r[3] for r in rows)) != (
        357,
        2142,
        2142,
        756,
    ):
        raise ValueError("mask union inventory")
    return rows
