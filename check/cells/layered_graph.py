"""Generic BOC with mixed stored and derived cells over a shared pruned child."""

import hashlib
import subprocess

from cells.frames import MODES
from cells.visit import pack

from cells import admission

# Trees preceding 817db5ca use one stored pair for a pruned branch.
OLD_PRUNED = {
    "0bb791f99f45557a9d0fda7932168968f635f377b73dcdc4c0eb44bafa20e367",
    "c6c0ef9b09f04a6928a52c3882695a18be8eb457db1cf197f919eeadb3bd88ae",
    "0a8a88f75aa224ab21f2e4b3590d4eac65aee0e60d49516464f420bda06ebdfb",
    "e78d4fc1fc57197b2c3bfed0223152c1e3f172b42619988bdc094379bedf3e88",
    "a171f9987497121f59012645be38a3ac2abb7c891c4fc29b991dcba671216d22",
    "0d1b0b4c0ccaed01ea08fddd5eba67987c15d0b1fa0779a35df2a1c7cd9279d2",
    "7a911117f22b4806141d750e435e6cbd9c69ec16dbb8e76ce1caad8a28ea5a4c",
    "e3376904ede4af84ed44118ac684dd0939a2e8608405e4ea94ec976d0278e710",
    "664bc1423a1fc0bc34a7f551bdc5bb5f3729414a090568d98a766813b7a4cb41",
    "219162a32e8afd0dd05092f63fbeef2d47ba84c29a47e12047eae34ff1647993",
    "cb53a51639bff2f2359709d48073a49f070ea6119263477ee87a415d450a1586",
    "79b3f7adfb69e00103dc6e1a8a40d94ca2bb82c47c24e022a88aa0dabb382ebe",
    "4488bde3cf8b2d65a7de322797964468455d969666fec56d7f4c7f6eb56095c0",
}


def graph(m, odd, marks, damage):
    entries = []

    def digest(data):
        h = hashlib.sha256(data).digest()
        entries.append([len(data), *data, *h])
        return h

    def fields(xs):
        return b"".join(h for h, _ in xs) + b"".join(
            d.to_bytes(2, "big") for _, d in xs
        )

    nodes = []

    def add(kind, refs, data=b"", anchors=()):
        shift = int(kind in (3, 4))
        tag = m if kind == 1 else 0
        for j in refs:
            tag |= nodes[j][0]
        tag >>= shift
        if shift:
            data = bytes([kind]) + fields([nodes[j][1][0] for j in refs])
        head = 8 * bool(kind) + len(refs)
        d2 = 2 * len(data) - (odd if not kind else 0)
        raw = bytes([head + 32 * tag, d2]) + data
        values = list(anchors)
        if anchors:
            values.append((digest(raw), 0))
        else:
            for i in range(4):
                if i and not tag & (1 << (i - 1)):
                    continue
                children = [
                    nodes[j][1][(nodes[j][0] % 2 ** (i + shift)).bit_count()]
                    for j in refs
                ]
                key = bytes([head + 32 * (tag % 2**i), d2]) + (
                    values[-1][0] if i else data
                )
                key += b"".join(d.to_bytes(2, "big") for _, d in children) + b"".join(
                    h for h, _ in children
                )
                values.append(
                    (digest(key), max((d + 1 for _, d in children), default=0))
                )
        nodes.append((tag, values, raw, refs))

    anchors = [(bytes([i + 1]) * 32, 11 + 7 * i) for i in range(m.bit_count())]
    add(1, [], bytes([1, m]) + fields(anchors), anchors)
    add(2, [], bytes([2]) + bytes(range(32)))
    add(3, [0])
    add(0, [1, 0], b"\x36")
    add(4, [3, 2])
    while nodes[-1][0]:
        add(3, [len(nodes) - 1])
    rows = []
    normal = []
    result = []
    for j, (_, values, raw, refs) in reversed(list(enumerate(nodes))):
        links = [len(nodes) - 1 - k for k in refs]
        normal.append((raw, links))
        result.extend(
            [len(values), *[b for h, d in values for b in h + d.to_bytes(2, "big")]]
        )
        if marks & (1 << j):
            stored = bytearray(fields(values))
            if damage and damage[0] == j:
                stored[damage[1]] ^= 1
            raw = bytes([raw[0] + 16, raw[1]]) + stored + raw[2:]
        rows.append((raw, links))
    return entries, result, rows, normal


def samples():
    for m in range(1, 8):
        for odd in (False, True):
            for mark in (0, 21, 42, 127):
                pairs, res, rows, norm = graph(m, odd, mark, None)
                for mode in MODES:
                    yield (
                        pairs,
                        [1, *res],
                        (
                            mode,
                            admission.wire(rows, mode),
                            bytes(res[1:35]),
                            True,
                            bool(mark & 1),
                            admission.wire(norm, mode),
                        ),
                    )
        pairs, res, rows, norm = graph(m, True, 127, None)
        for j, (raw, _) in enumerate(reversed(rows)):
            slots = (raw[0] // 32).bit_count() + 1
            for k in range(slots):
                for pos in (32 * k, 32 * slots + 2 * k + 1):
                    _, _, damaged, _ = graph(m, True, 127, (j, pos))
                    mode = MODES[(j + pos) % len(MODES)]
                    yield (
                        pairs,
                        [0],
                        (mode, admission.wire(damaged, mode), b"", False, False, b""),
                    )


def replay(d, oracle):
    cases = list(samples())
    data = pack(
        [len(pairs), *[b for p in pairs for b in p], *trial[1]]
        for pairs, _, trial in cases
    )
    lines = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        input=data,
        cwd=d,
        timeout=90,
    ).splitlines()
    for i, (line, (_, want, _)) in enumerate(zip(lines, cases, strict=True)):
        if list(map(int, line.split())) != want:
            raise ValueError(("mixed levels", i, line[:85], want[:12]))
    rows = [r for _, _, r in cases]
    if (
        len(rows),
        len({r[1] for r in rows}),
        sum(r[3] for r in rows),
        sum(r[4] for r in rows),
    ) != (518, 518, 336, 168):
        raise ValueError("mixed inventory")
    return rows


def native(d, binary, pin, rows):
    old = pin in OLD_PRUNED
    selected = [
        (mode, raw, root, ok and not (old and marked), False, normal)
        for mode, raw, root, ok, marked, normal in rows
    ]
    admission.check_native(d, binary, selected, False)
