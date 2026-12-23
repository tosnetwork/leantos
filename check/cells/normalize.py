"""Cross-check marked and split mixed graphs with repeated ordered roots."""

import base64
import hashlib
import json
import os
import subprocess
from collections import Counter
from pathlib import Path

from cells.frames import MODES, checksum
from cells.visit import pack

from cells import layered_graph, readers


def frame(rows, roots, mode, w, z):
    body = bytearray()
    ends = []
    uses = Counter(roots)
    for raw, refs in rows:
        body.extend(raw)
        for i in refs:
            body.extend(i.to_bytes(w, "big"))
        ends.append(len(body))
        uses.update(refs)
    flags = w + 128 * (mode & 1) + 32 * (mode & 2) + 2 * (mode & 16)
    head = (
        bytes.fromhex("b5ee9c72")
        + bytes([flags, z])
        + b"".join(v.to_bytes(w, "big") for v in (len(rows), len(roots), 0))
        + len(body).to_bytes(z, "big")
    )
    head += b"".join(v.to_bytes(w, "big") for v in roots)
    if mode & 1:
        head += b"".join(
            (2 * n + (uses[i] > 1) if mode & 16 else n).to_bytes(z, "big")
            for i, n in enumerate(ends)
        )
    raw = head + body
    return raw + (checksum(raw) if mode & 2 else b"")


def graph(a, b, split, marked, depth):
    entries = []
    groups = []

    def child(m, k):
        pairs, result, rows, _ = layered_graph.graph(m, m % 2, k if marked else 0, None)
        entries.extend(pairs)
        groups.append(rows)
        return bytes(result[1:35])

    x = child(a, 21)
    y = child(b, 42)
    if split:
        child(a, 127)
    order = [1, 0] if not split else [2, 0, 1]
    starts = {}
    tail = []
    for i in order:
        start = depth + len(tail)
        starts[i] = start
        tail.extend((raw, [j + start for j in refs]) for raw, refs in groups[i])
    prev = starts[2 if split else 0]
    row = bytes([4, 2, 149])
    refs = [starts[0], starts[1], prev, starts[0]]
    obs = [x, y, x, x]
    parents = []
    for i in reversed(range(depth)):
        raw = row + b"".join(r[32:] for r in obs) + b"".join(r[:32] for r in obs)
        value = hashlib.sha256(raw).digest()
        height = 1 + max(int.from_bytes(r[32:], "big") for r in obs)
        entries.append([len(raw), *raw, *value])
        parents.insert(0, (row, refs))
        row, refs, obs = bytes([2, 0]), [i, i], [value + height.to_bytes(2, "big")] * 2
    return entries, parents + tail, [0, starts[0], prev], [obs[0], x, x]


def cases():
    for a in range(1, 8):
        b = a % 7 + 1
        for depth in [1, 4]:
            for split in [False, True]:
                for marked in [False, True]:
                    entries, rows, rs, obs = graph(a, b, split, marked, depth)
                    for mode in MODES:
                        orders = [(0, 1, 2)]
                        if mode in (0, 19):
                            orders.extend([(1, 0, 2), (2, 1, 0)])
                        for order in orders:
                            raw = frame(
                                rows,
                                [rs[j] for j in order],
                                mode,
                                2 if split else 1,
                                4 if marked else 2,
                            )
                            yield entries, mode, raw, [obs[j] for j in order], marked


def replay(d, oracle):
    trials = list(cases())
    data = pack(
        [len(pairs), *[b for p in pairs for b in p], *raw]
        for pairs, _, raw, _, _ in trials
    )
    out = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        input=data,
        cwd=d,
        timeout=120,
    ).splitlines()
    rows = []
    for (_, mode, raw, obs, marked), line in zip(trials, out, strict=True):
        value = bytes(map(int, line.split()))
        if not value.startswith(b"".join(obs)):
            raise ValueError("ordered roots")
        rows.append((mode, raw, obs, marked, value[34 * len(obs) :]))
    if (
        len(rows),
        len({r[1] for r in rows}),
        len({r[4] for r in rows}),
        sum(r[3] for r in rows),
    ) != (560, 560, 140, 280):
        raise ValueError("mixed order inventory")
    for i in range(0, len(rows), 40):
        first = [r[4] for r in rows[i : i + 10]]
        if len(set(first)) != 10 or [r[4] for r in rows[i : i + 40]] != first * 4:
            raise ValueError("sharing, root order or metadata")
    return rows


def native(d, binary, pin, rows):
    cases = []
    for mode, raw, obs, marked, normal in rows:
        cases.append(
            (
                mode,
                raw,
                None if marked and pin in layered_graph.OLD_PRUNED else obs,
                normal,
            )
        )
        cases.append((mode, normal, obs, normal))
    data = "".join(
        json.dumps({"type": "cell", "mode": m, "boc": base64.b64encode(raw).decode()})
        + "\n"
        for m, raw, _, _ in cases
    )
    lines = subprocess.check_output(
        [binary, "codec"], input=data.encode(), cwd=d
    ).splitlines()
    for (_, raw, obs, normal), line in zip(cases, lines, strict=True):
        expected = (
            {"outcome": "rejected", "reason": "boc", "root_hashes": [], "facts": {}}
            if obs is None
            else {
                "outcome": "accepted",
                "root_hashes": [v[:32].hex().upper() for v in obs],
                "facts": {"canonical": raw == normal, "roots": len(obs)},
                "reserialized_sha256": hashlib.sha256(normal).hexdigest(),
            }
        )
        if json.loads(line) != expected:
            raise ValueError((binary, line, expected))


def storage(d, rows):
    folder = Path(os.environ["CODEC_TOOLS"]) / "readers"
    readers.verify(folder, readers.TOOLS)
    inputs = [base64.b64encode(raw) for _, raw, *_ in rows]
    expected = [
        b"".join(
            f"{int.from_bytes(r[32:], 'big')}/{r[:32].hex().upper()},".encode()
            for r in obs
        )
        for _, _, obs, _, _ in rows
    ]
    bins = [folder / t for t in readers.TOOLS]
    encoded = [
        readers.packets(expected, readers.invoke(d, exe, "pack", inputs))
        for exe in bins
    ]
    readers.same_structure(*encoded)
    for lines in encoded:
        for binary in bins:
            readers.decoded(expected, readers.invoke(d, binary, "unpack", lines))
