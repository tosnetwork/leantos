"""Decode both native packet streams and check independently generated match blocks."""

import base64
import subprocess
from collections import Counter

from cells.visit import pack

from cells import admission, compressed, readers


def reference(packet, counts):
    # A byte-at-a-time history, independent of Lean's periodic source slice.
    raw = iter(packet[5:])
    out = bytearray()

    def length(n):
        if n == 15:
            while True:
                a = next(raw)
                n += a
                if a != 255:
                    break
        return n

    while True:
        token = next(raw)
        for _ in range(length(token >> 4)):
            out.append(next(raw))
        low = next(raw, None)
        if low is None:
            break
        offset = low + 256 * next(raw)
        size = 4 + length(token & 15)
        if not 0 < offset <= len(out) or size + len(out) > 65536:
            raise ValueError("history")
        counts["matches"] += 1
        counts["overlap"] += int(size > offset)
        for _ in range(size):
            out.append(out[-offset])
    if not 0 < len(out) == int.from_bytes(packet[1:5], "big"):
        raise ValueError("native size")
    return bytes(out)


def extension(n):
    if n < 15:
        return b""
    q, r = divmod(n - 15, 255)
    return b"\xff" * q + bytes([r])


def block(raw, steps):
    parts = bytearray()
    at = 0
    for start, offset, size in steps:
        n = start - at
        if (
            n < 0
            or size < 4
            or not 0 < offset <= start
            or raw[start : start + size] != raw[start - offset : start - offset + size]
        ):
            raise ValueError("bad test match")
        parts.append(16 * min(15, n) + min(15, size - 4))
        parts += (
            extension(n)
            + raw[at:start]
            + offset.to_bytes(2, "little")
            + extension(size - 4)
        )
        at = start + size
    n = len(raw) - at
    parts.append(16 * min(15, n))
    return parts + extension(n) + raw[at:]


def samples(roots):
    for cells in (1, 3, 7):
        for period in (1, 3, 7, 32):
            payload = (bytes(range(period)) * 127)[:127]
            rows = [(b"\1\xfe" + payload, [i + 1]) for i in range(cells - 1)] + [
                (b"\0\xfe" + payload, [])
            ]
            raw = admission.wire(rows, 0)
            want = roots(raw, with_depth=True)
            for size in (4, 18, 19, 62):
                at = len(raw) - 127 + period
                steps = [(at, period, size)]
                if cells > 1:
                    steps.insert(0, (at - 260, period, 35))
                yield raw, steps, want
            if cells > 1:
                yield raw, [(len(raw) - 127, 260, 101)], want
            yield raw, [], want


def replay(d, oracle, tools, encoded, roots):
    readers.verify(readers.HERE, readers.SOURCES)
    readers.verify(tools, readers.TOOLS)
    counts = Counter()
    rows = {}
    for stream in encoded:
        for line in stream:
            packet = base64.b64decode(line, validate=True)
            body = reference(packet, counts)
            rows[packet] = body
    if (
        len(encoded) != 2
        or any(len(group) != 2340 for group in encoded)
        or counts != {"matches": 2316, "overlap": 2308}
        or Counter(p[0] for p in rows) != {0: 80, 1: 40}
    ):
        raise ValueError(("producer inventory", counts, len(rows)))
    valid = []
    invalid = []
    expected = []
    for raw, steps, want in samples(roots):
        packed = block(raw, steps)
        for change in (-1, 0, 1):
            packet = b"\0" + compressed.word(len(raw) + change) + packed
            rows[packet] = raw if change >= 0 else None
            line = base64.b64encode(packet)
            if change >= 0:
                valid.append(line)
                expected.append(want)
            else:
                invalid.append(line)
    if (len(rows), len(valid), len(invalid)) != (324, 136, 68):
        raise ValueError("match inventory")
    # Truncated runs, unavailable history, half offset and missing final sequence.
    for tag in (0, 1):
        for body in (
            b"\xf0",
            b"\xf0\xff",
            b"\xf0\xff\xff",
            b"\x10",
            b"\x10X\1",
            b"\x10X\2\0\x50ABCDE",
            b"\x1fX\1\0\xff",
            b"\x10X\1\0",
        ):
            packet = bytes([tag]) + compressed.word(24) + body
            invalid.append(base64.b64encode(packet))
            rows[packet] = None
    if len(rows) != 340:
        raise ValueError("truncated inventory")
    lines = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        input=pack([list(x) for x in rows]),
        cwd=d,
        timeout=90,
    ).splitlines()
    for (packet, body), line in zip(rows.items(), lines, strict=True):
        if bytes(map(int, line.split())) != (
            b"\1" + body if body is not None else b"\0"
        ):
            raise ValueError(("lz profile", packet.hex()))
    compressed.verify_packets(d, tools, valid, invalid, expected)


def proof_cases():
    from cells.direct import direct, trace_fields

    for update in (False, True):
        for depth in (71, 128, 140, 267, 512):
            for damage in (None, (1, 1), (0, 34)):
                graph, table = admission.graph(depth, update, damage)
                raw = direct(depth, update, graph)
                wire = (
                    b"\1"
                    + compressed.word(len(raw))
                    + block(raw, [(18, 2, (depth - 3) * 2)])
                )
                ok = damage is None
                expected = [
                    int(ok),
                    *(table[:34] if ok else b""),
                    *trace_fields(graph, table),
                ]
                receipt = (
                    f"{depth}/{table[:32].hex().upper()},".encode() if ok else None
                )
                yield wire, table, expected, receipt


def proofs(d, oracle, tools):
    data = list(proof_cases())
    lines = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        input=pack([[len(w), *w, *t] for w, t, _, _ in data]),
        cwd=d,
        timeout=90,
    ).splitlines()
    valid = []
    invalid = []
    expected = []
    for (wire, _, want, obs), line in zip(data, lines, strict=True):
        if list(map(int, line.split())) != want:
            raise ValueError("direct graph")
        packet = base64.b64encode(wire)
        if obs is None:
            invalid.append(packet)
        else:
            valid.append(packet)
            expected.append(obs)
    if (len(valid), len(invalid), len(set(valid + invalid))) != (10, 20, 30):
        raise ValueError("direct match inventory")
    compressed.verify_packets(d, tools, valid, invalid, expected)
