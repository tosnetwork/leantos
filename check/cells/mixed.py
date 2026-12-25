"""Shared and split level-zero proofs and updates with equivalent ordered trees."""

import hashlib
import subprocess

from cells.frames import MODES
from cells.visit import pack

from cells import admission


def graphs(update, odd, defect):
    leaf = bytes([8, 66, 2]) + bytes(range(32))
    digest = hashlib.sha256(leaf).digest()
    count = 2 if update else 1
    payload = bytearray([count + 2]) + digest * count + bytes(2 * count)
    if defect:
        payload[-1 if defect == 2 else 1] ^= 1
    parent = bytes([8 + count, 2 * len(payload)]) + payload
    root = bytes([3, 2 - odd, 6])
    # Both parents see identical contents but different physical library rows.
    # The first two root patterns force incompatible direct slot mappings.
    suffix = [(parent, [3] * count), (parent, [4] * count), (leaf, []), (leaf, [])]
    return (
        [(root, [1, 1, 2]), *suffix],
        [(root, [1, 2, 2]), *suffix],
        [(root, [1] * 3), (parent, [2] * count), (leaf, [])],
    )


def samples(roots):
    for update in (0, 1):
        for odd in (0, 1):
            for defect in (0, 1, 2):
                for m in MODES:
                    cases = [
                        admission.wire(rows, m) for rows in graphs(update, odd, defect)
                    ]
                    normal = cases[-1]
                    for raw in cases:
                        aux = roots(raw, observations=True)
                        if aux[:34] != roots(normal, observations=True)[:34]:
                            raise ValueError("mixed root")
                        yield m, raw, aux, not defect, normal


def native(d, binary, rows, legacy):
    expanded = [(m, raw, aux, ok, not ok, normal) for m, raw, aux, ok, normal in rows]
    admission.check_native(d, binary, expanded, legacy)


def replay(d, oracle, roots):
    rows = list(samples(roots))
    if (len(rows), len({r[1] for r in rows}), sum(r[3] for r in rows)) != (
        216,
        216,
        72,
    ):
        raise ValueError("mixed inventory")
    triples = [
        (a[1], b[1], c[1])
        for a, b, c in zip(rows[::3], rows[1::3], rows[2::3], strict=True)
    ]
    data = pack(([len(a), len(b), *a, *b, *c] for a, b, c in triples))
    lines = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle], input=data, cwd=d
    ).splitlines()
    if lines != [b"checked"] * 72:
        raise ValueError("mixed triples")
    if admission.check_rows(d, oracle.with_name("Admission.lean"), roots, rows) != 936:
        raise ValueError("mixed observations")
    admission.storage(d, rows)
    return rows
