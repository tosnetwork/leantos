"""Exercise a general Lean reindexing certificate with native-checked pairs."""

import subprocess

from cells.cases import bag, wide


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
            yield wide(w, z, [0, 1, 0], src), wide(5 - w, 9 - z, [1, 0, 1], dst), True
    for rs in ([1, 0], [0, 1, 0], [1, 0, 0], [1, 0, 1, 1], [1, 0, 4]):
        yield left, wide(1, 1, rs, dst), False
    for refs in ([2, 3, 3], [3, 2], [3, 3, 2, 2], [3, 3, 4], [3, 3, 1]):
        yield left, wide(1, 1, [1, 0, 1], [dst[0], (b"A", refs), *dst[2:]]), False
    yield left, wide(1, 1, [1, 0, 1], dst + [(b"E", [])]), False
    yield left, wide(1, 1, [1, 0, 1], dst[:-1] + [(b"F", [])]), False
    yield left, right[:-1], False
    yield left[:-1], right, False
    # A single shared source record cannot be split across equal copies.
    yield wide(1, 1, [0, 0], [(b"C", [])]), wide(1, 1, [0, 1], [(b"C", [])] * 2), False
    yield bag([bytes([0, 1, 64])]), bag([bytes([0, 2, 64])]), False
    special = bag([bytes([8, 66, 2]) + bytes(32)])
    yield special, special, False


def replay(d, oracle, profiles):
    rows = [(a, b, True) for profile in profiles for a, b in profile.items()]
    if len(rows) != 12035:
        raise ValueError("layout profiles")
    extra = list(controls())
    if len(set(extra)) != 49 or sum(g for _, _, g in extra) != 32:
        raise ValueError("layout controls")
    rows.extend(extra)
    data = "".join(
        " ".join(map(str, [*a, 256, *b])) + "\n" for a, b, _ in rows
    ).encode()
    out = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle], input=data, cwd=d
    )
    for i, ((_, _, ok), line) in enumerate(zip(rows, out.splitlines(), strict=True)):
        if line != (b"1" if ok else b"0"):
            raise ValueError(("layout certificate", i, ok, line))
    print("PASS reindex certificates 12035 projections 32 width pairs 17 refusals")
