"""Exercise a general Lean reindexing certificate with native-checked pairs."""

import subprocess

from cells.cases import bag, chain, wide


def controls():
    # The two roots share a child. Two C records merge, E disappears,
    # roots reverse their physical slots and a root occurs twice.
    src = [
        (b"A", [2, 3, 4]),
        (b"B", [4]),
        (b"C", []),
        (b"C", []),
        (b"D", []),
        (b"E", []),
    ]
    dst = [(b"B", [2]), (b"A", [3, 3, 2]), (b"D", []), (b"C", [])]
    left = wide(1, 1, [0, 1, 0], src)
    right = wide(1, 1, [1, 0, 1], dst)
    for w in range(1, 5):
        for z in range(1, 9):
            yield wide(w, z, [0, 1, 0], src), wide(5 - w, 9 - z, [1, 0, 1], dst), b"++1"
    for rs in ([1, 0], [0, 1, 0], [1, 0, 0], [1, 0, 1, 1], [1, 0, 4]):
        yield left, wide(1, 1, rs, dst), b"++0"
    for refs in ([2, 3, 3], [3, 2], [3, 3, 2, 2], [3, 3, 4], [3, 3, 1]):
        yield left, wide(1, 1, [1, 0, 1], [dst[0], (b"A", refs), *dst[2:]]), b"++0"
    yield left, wide(1, 1, [1, 0, 1], dst + [(b"E", [])]), b"++0"
    yield left, wide(1, 1, [1, 0, 1], dst[:-1] + [(b"F", [])]), b"++0"
    yield left, right[:-1], b"+-0"
    yield left[:-1], right, b"-+0"
    # A single shared source record cannot be split across equal copies.
    yield wide(1, 1, [0, 0], [(b"C", [])]), wide(1, 1, [0, 1], [(b"C", [])] * 2), b"++0"
    yield bag([bytes([0, 1, 64])]), bag([bytes([0, 2, 64])]), b"++0"
    special = bag([bytes([8, 66, 2]) + bytes(32)])
    yield special, special, b"++0"


def malformed():
    for w in range(1, 5):
        for z in range(1, 9):
            raw = wide(w, z, [0], [(b"A", [1]), (b"B", [])])
            yield raw[:-1]
            yield raw + b"Z"
            for offset in (
                0,
                5 + w,
                5 + 2 * w,
                5 + 3 * w,
                5 + 3 * w + z,
                6 + 4 * w + z,
            ):
                bad = bytearray(raw)
                bad[offset] ^= 16
                yield bytes(bad)


def replay(d, oracle, profiles):
    rows = [(a, b, b"++1") for profile in profiles for a, b in profile.items()]
    if len(rows) != 12035:
        raise ValueError("layout profiles")
    extra = list(controls())
    if len(set(extra)) != 49 or sum(g == b"++1" for _, _, g in extra) != 32:
        raise ValueError("layout controls")
    rows.extend(extra)
    bad = list(malformed())
    if len(set(bad)) != 256:
        raise ValueError("plain control inventory")
    rows.extend((x, y, b"--0") for x, y in zip(bad[::2], bad[1::2], strict=True))
    data = "".join(
        " ".join(map(str, [*a, 256, *b])) + "\n" for a, b, _ in rows
    ).encode()
    out = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle], input=data, cwd=d
    )
    for i, ((_, _, ok), line) in enumerate(zip(rows, out.splitlines(), strict=True)):
        if line != ok:
            raise ValueError(("layout certificate", i, ok, line))
    print("PASS plain readers 24168 layout inputs 256 malformed inputs")
    print("PASS reindex certificates 12035 projections 32 width pairs 17 refusals")


def graphs():
    leaf = bytes([0, 0])
    small = bag([leaf])
    for byte in range(256):
        odd = bytes([0, 1, byte])
        raw = bag([odd])
        ok = byte % 128 != 0
        yield 0, raw, raw, b"111" if ok else b"100"
        yield 0, bag([leaf, odd]), small, b"111" if ok else b"101"
    for w in range(1, 5):
        for z in range(1, 9):
            raw = wide(w, z, [0, 0], [(b"", [1, 1]), (b"", [])])
            other = wide(5 - w, 9 - z, [0, 0], [(b"", [1, 1]), (b"", [])])
            yield 0, raw, other, b"100"
            yield 1, raw, other, b"111"
            dead = wide(w, z, [0], [(b"", []), (b"", [2]), (b"", [])])
            yield 0, dead, small, b"101"
    for n in (1023, 1024, 1025):
        raw = chain(n)
        yield 1024, raw, raw, b"111" if n <= 1024 else b"100"
        # A root at the last record makes the deeper prefix unreachable.
        yield (
            1024,
            raw[:14] + n.to_bytes(2, "big") + raw[16:],
            small,
            (b"111" if n <= 1024 else b"101"),
        )
    for rejected in (
        wide(1, 1, [], []),
        wide(1, 1, [], [(b"", [])]),
        wide(1, 1, [1], [(b"", [])]),
        wide(1, 1, [0], [(b"", [0])]),
        wide(1, 1, [0], [(b"", [1])]),
        wide(1, 1, [1], [(b"", []), (b"", [0])]),
    ):
        yield 1024, rejected, rejected, b"000"


def admission(d, oracle):
    rows = list(graphs())
    if len(rows) != 620 or len(set(rows)) != len(rows):
        raise ValueError("graph inventory")
    data = "".join(
        " ".join(map(str, [b, *x, 256, *y])) + "\n" for b, x, y, _ in rows
    ).encode()
    out = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle], input=data, cwd=d
    )
    for i, ((_, _, _, ok), line) in enumerate(zip(rows, out.splitlines(), strict=True)):
        if line != ok:
            raise ValueError(("graph admission", i, ok, line))
    print(
        "PASS graph admission 512 completion pairs 96 width pairs 6 depth pairs 6 refusals"
    )
