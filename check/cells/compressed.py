"""Canonical single-sequence LZ4 envelopes and stateless reader verdicts."""

import base64
import subprocess

from cells.visit import pack

from cells import admission, readers


def word(n):
    return n.to_bytes(4, "big")


def packet(tag, body, change=0):
    n = len(body)
    if not 0 < n < 270:
        raise ValueError("literal size")
    token = bytes([n * 16]) if n < 15 else bytes([240, n - 15])
    return bytes([tag]) + word(n + change) + token + body


def samples(roots):
    for n in (0, 1, 3, 15, 16, 32, 64, 127):
        data = bytes(range(n))
        cell = admission.wire([(bytes([0, 2 * n]) + data, [])], 0)
        want = roots(cell, with_depth=True)
        for limit in (len(cell), len(cell) + 1, 65536):
            yield packet(0, cell, limit - len(cell)), [1, *cell], want
        if n < 2:
            tail = bytes([0, 128 + 8 * n]) + data
            stream = word(1) + word(0) + word(1) + tail
            yield packet(1, stream), [2, 1, 0, 1, *tail], want
            yield packet(1, stream, 1), [0], None
        if n:
            continue
        for tag, raw in enumerate((cell, stream)):
            for limit in (0, len(raw) - 1, 65537):
                yield packet(tag, raw, limit - len(raw)), [0], None
            for size in range(1, 6):
                yield packet(tag, raw)[:size], [0], None
        for tag in (2, 3, 255):
            yield packet(tag, stream), [0], None
        for size in range(1, 12):
            yield packet(1, stream[:size]), [0], None
        for idx in (1, 2, 65536):
            yield packet(1, word(1) + word(idx) + word(1) + tail), [0], None
        for offset, val in ((0, 0), (0, 15), (0, 16385), (8, 0), (8, 15), (8, 1048577)):
            yield (
                packet(1, stream[:offset] + word(val) + stream[offset + 4 :]),
                [0],
                None,
            )


def replay(d, oracle, roots, tools):
    readers.verify(readers.HERE, readers.SOURCES)
    readers.verify(tools, readers.TOOLS)
    cases = list(samples(roots))
    lines = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        cwd=d,
        input=pack([list(x) for x, _, _ in cases]),
        timeout=60,
    ).splitlines()
    for line, (x, expected, _) in zip(lines, cases, strict=True):
        if list(map(int, line.split())) != expected:
            raise ValueError(("literal envelope", x.hex()))
    valid = [base64.b64encode(x) for x, _, want in cases if want is not None]
    expected = [want for _, _, want in cases if want is not None]
    invalid = [base64.b64encode(x) for x, _, want in cases if want is None]
    if (len(valid), len(invalid), len(set(valid + invalid))) != (26, 41, 67):
        raise ValueError("literal inventory")
    verify_packets(d, tools, valid, invalid, expected)


def verify_packets(d, tools, valid, invalid, expected):
    for name in readers.TOOLS:
        binary = (tools / name).resolve()
        if readers.invoke(d, binary, "unpack", valid) != expected:
            raise ValueError(("literal roots", name))
        for row in invalid:
            result = subprocess.run(
                [binary, "unpack"],
                input=row + b"\n",
                cwd=d,
                capture_output=True,
                timeout=5,
                check=False,
            )
            refused = (
                result.returncode == 5
                if name == "reader-cpp"
                else result.returncode == 1 and result.stderr.startswith(b"Error: ")
            )
            if result.stdout or not refused:
                raise ValueError(("reader refusal", name, row, result))
