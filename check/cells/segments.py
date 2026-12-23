"""Stateless improved BOCs with variable-length cells and split payloads."""

import base64
import subprocess

from cells.visit import pack

from cells import admission, compressed, deltas, lz_blocks, readers


def octets(bits):
    if len(bits) % 8:
        raise ValueError("misalignment")
    return int(bits or "0", 2).to_bytes(len(bits) // 8, "big")


def frame(payloads, refs, library=False):
    edges = [(i, j) for i, row in enumerate(refs) for j in row]
    meta = bytearray()
    part = ""
    body = ""
    rows = []
    expected = [1, 1, 0, len(refs)]
    for i, (bits, children) in enumerate(zip(payloads, refs, strict=True)):
        n = len(bits)
        d = len(children)
        if library and i == len(refs) - 1:
            d += 16
        expected.extend([d, n, *map(int, bits)])
        if n < 128:
            meta.extend([d, 128 + n])
            part += bits[: n % 8]
            body += bits[n % 8 :]
        else:
            meta.extend([d, (n // 8 + 1) % 128])
            body += "0" * (7 - n % 8) + "1" + bits
        wire = bits + ("1" + "0" * (7 - n % 8) if n % 8 else "")
        rows.append(
            (
                bytes([d % 16 + 8 * (d // 16), n // 8 + (n + 7) // 8]) + octets(wire),
                children,
            )
        )
    prefix = compressed.word(1) + compressed.word(0) + compressed.word(len(refs)) + meta
    data = prefix + octets(deltas.encode(len(refs), 0, edges, part) + body)
    expected.extend(k for e in edges for k in e)
    return data, expected, admission.wire(rows, 0)


def packet(raw):
    return b"\1" + compressed.word(len(raw)) + lz_blocks.block(raw, [])


def cases(roots):
    for n in range(1024):
        bits = ("1011000110110" * 80)[:n]
        data, expected, plain = frame([bits], [[]])
        yield packet(data), expected, roots(plain, with_depth=True)
        if n in (
            0,
            1,
            7,
            8,
            9,
            126,
            127,
            128,
            129,
            135,
            136,
            255,
            256,
            1015,
            1016,
            1023,
        ):
            yield packet(data[:-1]), [0], None
            yield packet(data + b"\0"), [0], None
            if n >= 128:
                yield packet(data[:14] + bytes(len(data) - 14)), [0], None
    for rem in range(8):
        for length in (16, 120, 128, 1016):
            for library in (False, True):
                leaf = "00000010" + "10110110" * 32 if library else "1" * 127
                data, expected, plain = frame(
                    ["1" * (length + rem), "0" * (7 - rem), "10" * 131, leaf],
                    [[1, 3, 2], [2], [3], []],
                    library,
                )
                yield packet(data), expected, roots(plain, with_depth=True)
    for d in (5, 15, 21, 31):
        yield (
            packet(
                compressed.word(1)
                + compressed.word(0)
                + compressed.word(1)
                + bytes([d, 128])
            ),
            [0],
            None,
        )


def replay(d, oracle, tools, roots):
    readers.verify(readers.HERE, readers.SOURCES)
    readers.verify(tools, readers.TOOLS)
    rows = list(cases(roots))
    lines = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        input=pack([list(r[0]) for r in rows]),
        cwd=d,
        timeout=90,
    ).splitlines()
    for (wire, want, _), line in zip(rows, lines, strict=True):
        if list(map(int, line.split())) != want:
            raise ValueError(("segment", wire[:25], line[:40]))
    valid = [base64.b64encode(x) for x, _, v in rows if v is not None]
    invalid = [base64.b64encode(x) for x, _, v in rows if v is None]
    expected = [v for _, _, v in rows if v is not None]
    invalid = list(dict.fromkeys(invalid))
    if (len(valid), len(invalid), len(set(valid + invalid))) != (1088, 42, 1130):
        raise ValueError("payload inventory")
    compressed.verify_packets(d, tools, valid, invalid, expected)
