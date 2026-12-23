"""Improved structure edge section independent of the chosen graph order."""

import base64
import subprocess
from collections import Counter

from cells.visit import pack

from cells import admission, compressed, lz_blocks, readers


def graph(n, t):
    rows = [[i + 1] for i in range(n - 1)] + [[]]
    rows[0].extend([t, n - 1])
    return rows


def encode(n, p, edges, part="", loose=False, stats=None):
    bits = "".join("1" if j == i + 1 else "0" for i, j in edges) + part
    for i, j in edges:
        if j == i + 1 or n <= i + 3:
            continue
        w = (n - i - 3).bit_length()
        avail = 8 - (p + len(bits) + 1) % 8
        x = j - i - 2
        event = "short"
        if w > avail:
            if x < 2**avail and not loose:
                bits += "1"
                w = avail
                event = "compact"
            else:
                bits += "0"
                event = "full"
        if stats is not None:
            stats[event] += 1
        bits += format(x, f"0{w}b")
    return bits + "0" * (-(p + len(bits)) % 8)


def model():
    for w in range(1, 21):
        n = (1 << w) + 2 if w < 20 else 1048576
        for p in range(8):
            for j in (2, n - 1):
                for loose in (False, True):
                    edges = [(0, j), (n - 3, n - 1), (n - 2, n - 1)]
                    part = "11001"
                    rest = "101"
                    wire = encode(n, p, edges, part, loose)
                    canonical = encode(n, p, edges, part)
                    head = [n, p, len(edges), len(part), *(i for i, _ in edges)]
                    yield (
                        [*head, *map(int, wire + rest)],
                        [
                            1,
                            len(rest),
                            *(j for _, j in edges),
                            *map(int, part + rest + canonical),
                        ],
                    )
                    yield [*head, *map(int, wire[:-1])], [0]
    for n in (1, 2, 255, 65536, 1048576):
        for bit in (0, 1):
            yield [n, 0, 1, 0, n - 1, bit, *([0] * 7)], [0]


def fixtures(roots, stats):
    for n in [*range(4, 36), 65, 130, 257, 512]:
        for t in (2, n - 1):
            rows = graph(n, t)
            edges = [(i, j) for i, rr in enumerate(rows) for j in rr]
            plain = admission.wire([(bytes([len(rr), 0]), rr) for rr in rows], 0)
            want = roots(plain, with_depth=True)
            prefix = (
                compressed.word(1)
                + compressed.word(0)
                + compressed.word(n)
                + b"".join(bytes([len(rr), 128]) for rr in rows)
            )
            strict = encode(n, 0, edges, stats=stats)
            loose = encode(n, 0, edges, loose=True)
            bad = [strict[:-8]]
            if (n - 2).bit_length() == (n - 3).bit_length():
                bad.append(encode(n, 0, [(0, 1), (0, n), *edges[2:]]))
            for wire in dict.fromkeys([strict, loose, *bad]):
                payload = prefix + int(wire or "0", 2).to_bytes(len(wire) // 8, "big")
                packet = (
                    b"\1" + compressed.word(len(payload)) + lz_blocks.block(payload, [])
                )
                fields = [
                    n,
                    8 * len(prefix),
                    len(edges),
                    0,
                    *(i for i, _ in edges),
                    *map(int, wire),
                ]
                expected = [1, 0, *(j for _, j in edges), *map(int, strict)]
                if wire in bad:
                    yield fields, [0], base64.b64encode(packet), None
                else:
                    yield fields, expected, base64.b64encode(packet), want


def replay(d, oracle, tools, roots):
    readers.verify(readers.HERE, readers.SOURCES)
    readers.verify(tools, readers.TOOLS)
    counts = Counter()
    packets = list(fixtures(roots, counts))
    trials = list(model()) + [(fields, want) for fields, want, _, _ in packets]
    valid = [z for z in packets if z[3] is not None]
    invalid = list(dict.fromkeys(z[2] for z in packets if z[3] is None))
    for fields, want, line, _ in packets:
        m = fields[2]
        trace = (
            [
                1,
                *[
                    k
                    for e in zip(fields[4 : 4 + m], want[2 : 2 + m], strict=True)
                    for k in e
                ],
            ]
            if want[0]
            else [0]
        )
        trials.append(([0, 0, 0, 0, *base64.b64decode(line)], trace))
    if (
        counts,
        len(packets),
        len(trials),
        len(valid),
        len(invalid),
        len({z[2] for z in valid}),
    ) != ({"short": 78, "full": 49, "compact": 17}, 221, 1732, 89, 99, 89):
        raise ValueError("delta inventory")
    lines = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        cwd=d,
        input=pack([x for x, _ in trials]),
        timeout=90,
    ).splitlines()
    for (fields, want), line in zip(trials, lines, strict=True):
        if list(map(int, line.split())) != want:
            raise ValueError(("delta", fields[:25], want[:25], line[:32]))
    compressed.verify_packets(
        d, tools, [r[2] for r in valid], invalid, [r[3] for r in valid]
    )
