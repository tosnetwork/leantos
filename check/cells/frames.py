"""Independent fixed-width frame and canonical-width replay for reindexing."""

import base64
import json
import subprocess
from collections import Counter

from cells.cases import checksum

MODES = (0, 1, 2, 3, 17, 19)


def encode(raw, w, z, mode):
    # Only one-byte unindexed layouts from the normalization profiles.
    if raw[4:6] != b"\x01\x01" or raw[8] != 0:
        raise ValueError("projection header")
    n, r = raw[6:8]
    roots = raw[10 : 10 + r]
    uses = Counter(roots)
    at = 10 + r
    body = bytearray()
    ends = []
    for _ in range(n):
        count, d = raw[at : at + 2]
        end = at + 2 + (d + 1) // 2
        refs = raw[end : end + count]
        uses.update(refs)
        body.extend(raw[at:end])
        for ref in refs:
            body.extend(ref.to_bytes(w, "big"))
        ends.append(len(body))
        at = end + count
    if at != len(raw):
        raise ValueError("projection body")
    index = bytearray()
    if mode & 1:
        for i, end in enumerate(ends):
            x = 2 * end + (uses[i] > 1) if mode & 16 else end
            index.extend(x.to_bytes(z, "big"))
    flags = w + 128 * (mode & 1) + 32 * (mode & 2) + 2 * (mode & 16)
    data = (
        raw[:4]
        + bytes([flags, z])
        + n.to_bytes(w, "big")
        + r.to_bytes(w, "big")
        + bytes(w)
        + len(body).to_bytes(z, "big")
        + b"".join(x.to_bytes(w, "big") for x in roots)
        + index
        + body
    )
    return data + (checksum(data) if mode & 2 else b"")


def pairs(order, shared, chains):
    shapes = [
        next(
            (a, b)
            for a, b in group.items()
            if a != b and a[6] - b[6] == drop and a[7] == roots
        )
        for group, drop, roots in (
            (order, 0, 2),
            (order, 1, 3),
            (shared, 0, 1),
            (shared, 1, 1),
            (shared, 2, 1),
            (chains, 0, 1),
        )
    ]
    for a, b in shapes:
        for w in range(1, 5):
            for z in range(1, 9):
                for mode in MODES:
                    left = encode(a, w, z, mode)
                    right = encode(b, w, z, mode)
                    normal = encode(b, 1, 1, mode)
                    yield mode, left, b, right, normal


def native(d, binary, rows, roots, sha):
    data = "".join(
        json.dumps(
            {"type": "cell", "mode": mode, "boc": base64.b64encode(raw).decode()}
        )
        + "\n"
        for mode, left, _, right, _ in rows
        for raw in (left, right)
    ).encode()
    lines = subprocess.check_output([binary, "codec"], input=data, cwd=d).splitlines()
    expected = (
        (raw, normal) for _, left, _, right, normal in rows for raw in (left, right)
    )
    for (raw, normal), line in zip(expected, lines, strict=True):
        hashes = roots(normal)
        if roots(raw) != hashes or json.loads(line) != {
            "outcome": "accepted",
            "root_hashes": hashes,
            "facts": {"canonical": raw == normal, "roots": len(hashes)},
            "reserialized_sha256": sha(normal),
        }:
            raise ValueError((binary, raw.hex(), line))


def replay(d, oracle, rows):
    cases = [
        (mode, left, b, [*right, 256, *normal]) for mode, left, b, right, normal in rows
    ]
    if len(rows) != 1152 or len(set(rows)) != 1152:
        raise ValueError("frame profiles")
    for mode, left, b, _, _ in rows[:6]:
        for wrong in (left[:-1], left + b"\x00"):
            cases.append((mode, wrong, b, [256]))
        cases.append((mode, left, b[:-1] + bytes([b[-1] ^ 1]), [256]))
        if mode & 2:
            cases.append((mode, left[:-1] + bytes([left[-1] ^ 1]), b, [256]))
        if mode & 1:
            core = bytearray(left[:-4] if mode & 2 else left)
            core[10 + left[7]] ^= 1
            cases.append(
                (mode, bytes(core) + (checksum(core) if mode & 2 else b""), b, [256])
            )
    if len(cases) != 1177:
        raise ValueError("frame controls")
    data = "".join(
        " ".join(map(str, [mode, *left, 256, *target])) + "\n"
        for mode, left, target, _ in cases
    ).encode()
    lines = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle], input=data, cwd=d
    ).splitlines()
    for (mode, left, _, expected), line in zip(cases, lines, strict=True):
        if list(map(int, line.split())) != expected:
            raise ValueError((mode, left.hex(), line))
    print("PASS whole frames 1152 reindexings 25 refusals 4 cache boundaries")
