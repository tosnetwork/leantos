"""Whole-frame admission after normalizing an ordinary cell graph."""

import base64
import hashlib
import json
import subprocess

from cells.admission import wire
from cells.frames import MODES
from cells.minimum import HISTORICAL
from cells.visit import pack

MODEL = "PASS readback 24 normalizations 48 structural reads 6 complete-frame refusals"
NATIVE = "PASS native readback 48 ordered codec replies per engine"


def cases():
    # One chain with 254 links, an independent leaf and an unreachable row.
    # After dropping the row the body is 1021 or 1022 bytes at width two.
    empty = (b"\0\0", [])
    dead = (b"\0\x06xxx", [])
    links = [(b"\1\0", [i + 1]) for i in range(255)]
    for mode in MODES:
        for size in (1, 2):
            leaf = (bytes([0, 2 * size]) + b"A" * size, [])
            raw = wire([*links[:254], empty, leaf, dead], mode, [0, 255])
            normal = wire([leaf, *links[1:], empty], mode, [1, 0])
            yield mode, raw, normal, size == 2
        # A repeated root also appears as a child. One extra link pays
        # for the short payload. The canonical body now has 1023 bytes.
        leaf = (b"\0\2A", [])
        raw = [(b"\2\0", [1, 255]), *links[1:254], empty, leaf, dead]
        normal = [(b"\2\0", [1, 2]), links[2], leaf, *links[3:], empty]
        yield mode, wire(raw, mode, [255, 0, 255]), wire(normal, mode, [2, 0, 2]), True
        # Equal leaf content must become a repeated reference.
        raw = [(b"\2\0", [1, 2]), leaf, leaf]
        normal = [(b"\2\0", [1, 1]), leaf]
        yield mode, wire(raw, mode), wire(normal, mode), True


def inventory():
    rows = [
        (mode, src, dst, accepted, stable)
        for mode, raw, dst, stable in cases()
        for src, accepted in ((raw, True), (dst, stable))
    ]
    if (
        len(rows) != 48
        or len({src for _, src, *_ in rows}) != 48
        or sum(not accepted for _, _, _, accepted, _ in rows) != 6
        or sum(not stable for *_, stable in rows) != 12
    ):
        raise ValueError("readback coverage")
    return rows


def verify(rows, lines):
    for (_, _, dst, accepted, stable), line in zip(rows, lines, strict=True):
        if list(map(int, line.split())) != [int(accepted), int(stable), *dst]:
            raise ValueError("readback prediction or canonical bytes")


def replay(d, folder, binary):
    rows = inventory()
    data = pack(src for _, src, *_ in rows)

    def lean(name):
        return subprocess.check_output(
            ["lean", "-DwarningAsError=true", "--run", folder / name],
            input=data,
            cwd=d,
            timeout=90,
        ).splitlines()

    verify(rows, lean("Readback.lean"))
    for (_, src, _, accepted, _), line in zip(rows, lean("Oracle.lean"), strict=True):
        expected = list(src) if accepted else [256]
        actual = subprocess.check_output([binary, *map(str, src)], cwd=d, timeout=15)
        if any(list(map(int, x.split())) != expected for x in (line, actual)):
            raise ValueError("readback driver verdict")
    print(MODEL)


def verify_native(rows, lines, pin, roots):
    for (_, src, dst, accepted, _), line in zip(rows, lines, strict=True):
        hashes = roots(src)
        if hashes != roots(dst):
            raise ValueError("readback root order")
        expected = {
            "outcome": "rejected",
            "reason": "boc",
            "root_hashes": [],
            "facts": {},
        }
        if accepted or pin in HISTORICAL:
            expected = {
                "outcome": "accepted",
                "root_hashes": hashes,
                "facts": {"roots": len(hashes), "canonical": src == dst},
                "reserialized_sha256": hashlib.sha256(dst).hexdigest(),
            }
        if json.loads(line) != expected:
            raise ValueError(("native readback", pin, hashlib.sha256(src).hexdigest()))


def native(d, binary, pin, roots):
    rows = inventory()
    data = "".join(
        json.dumps(
            {"type": "cell", "mode": mode, "boc": base64.b64encode(src).decode()}
        )
        + "\n"
        for mode, src, *_ in rows
    ).encode()
    output = subprocess.check_output([binary, "codec"], input=data, cwd=d, timeout=90)
    verify_native(rows, output.splitlines(), pin, roots)
