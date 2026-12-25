"""Compare compressed observation slots and native level-shifted proof chains."""

import hashlib
import subprocess

from cells.frames import MODES
from cells.visit import pack

from cells import admission


def encode(m, depths):
    entries = []

    def digest(data):
        result = hashlib.sha256(data).digest()
        entries.append([len(data), *data, *result])
        return result

    def depth_bytes(d):
        return d.to_bytes(2, "big")

    def observation(h, d):
        return h + depth_bytes(d)

    hashes = [bytes([i + 1]) * 32 for i in range(m.bit_count())]
    packed = b"".join(hashes) + b"".join(map(depth_bytes, depths))
    payload = bytes([1, m]) + packed
    anchor = bytes([8 + 32 * m, 2 * len(payload)]) + payload
    rows = [anchor]
    hashes.append(digest(anchor))
    depths = [*depths, 0]
    data = []
    valid = True
    mask = m
    while True:
        valid &= max(depths) <= 1024
        data.extend(
            b"".join(observation(h, d) for h, d in zip(hashes, depths, strict=True))
        )
        if not mask:
            break
        payload = bytes([3]) + observation(hashes[0], depths[0])
        next_mask = mask >> 1
        rows.insert(0, bytes([9 + 32 * next_mask, 70]) + payload)
        hs = []
        ds = []
        for i in range(4):
            if i and not next_mask & (1 << (i - 1)):
                continue
            # Each occupied proof level consumes the child's next level.
            index = (mask % 2 ** (i + 1)).bit_count()
            head = bytes([9 + 32 * (next_mask % 2**i), 70]) + (
                hs[-1] if hs else payload
            )
            rep = head + depth_bytes(depths[index]) + hashes[index]
            hs.append(digest(rep))
            ds.append(depths[index] + 1)
        hashes = hs
        depths = ds
        mask = next_mask
    fields = [m, len(entries), *packed, *[v for e in entries for v in e]]
    wires = [(row, [i + 1] if i + 1 < len(rows) else []) for i, row in enumerate(rows)]
    return fields, [int(valid), *data], wires


def samples():
    for mask in range(1, 8):
        levels = [i for i in range(3) if mask & (1 << i)]
        clean = [255 + i for i in levels]
        yield encode(mask, clean)
        # The last permitted depth falls by the highest level that
        # still exposes the stored value, including skipped mask bits.
        for i, level in enumerate(levels):
            for depth in (0, 1024 - level, 1025 - level, 1025):
                if level == 0 and depth == 1025:
                    continue
                changed = clean.copy()
                changed[i] = depth
                yield encode(mask, changed)


def replay(d, oracle):
    cases = list(samples())
    lines = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        cwd=d,
        input=pack([x[0] for x in cases]),
    ).splitlines()
    rows = []
    for line, (_, expected, wires) in zip(lines, cases, strict=True):
        if list(map(int, line.split())) != expected:
            raise ValueError("level observations")
        for mode in MODES:
            raw = admission.wire(wires, mode)
            rows.append((mode, raw, bytes(expected[-34:]), bool(expected[0]), False))
    inventory = (
        len(cases),
        len(rows),
        len({r[1] for r in rows}),
        sum(r[3] for r in rows),
    )
    if inventory != (47, 282, 282, 186):
        raise ValueError(("layer coverage", inventory))
    for pos in (0, 1, len(cases) - 1):
        wrong = cases[pos][0].copy()
        wrong[-1] ^= 1
        changed = subprocess.check_output(
            ["lean", "-DwarningAsError=true", "--run", oracle],
            cwd=d,
            input=pack([wrong]),
        ).splitlines()
        if len(changed) != 1 or list(map(int, changed[0].split())) == cases[pos][1]:
            raise ValueError("unchanged layer transcript")
    return rows
