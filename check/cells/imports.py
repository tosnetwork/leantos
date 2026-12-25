"""Compare structural postorder compaction with early memoization."""

import itertools
import subprocess

from cells.frames import MODES, encode
from cells.payload import HERE, RUST, load
from cells.visit import pack
from round2 import TOS


def wire(roots, rows):
    body = b"".join(
        bytes([len(refs), 1 if odd else 2, payload, *refs])
        for odd, payload, refs in rows
    )
    return (
        bytes.fromhex("b5ee9c720101")
        + bytes([len(rows), len(roots), 0, len(body), *roots])
        + body
    )


def samples():
    for roots, flags in itertools.product(
        ((0, 1), (1, 0, 1), (0, 1, 0, 2)), range(128)
    ):

        def flag(n, flags=flags):
            return (flags >> n) & 1

        rows = [
            (0, 11, [2, 4]),
            (0, 11 + flag(0), [3, 5]),
            (0, 21, [4, 6]),
            (0, 21, [7, 5] if flag(1) else [5, 7]),
            (0, 31, [6] * 4),
            (0, 31, [7] * (4 - flag(2))),
            (0, 41, [8] * 4),
            (0, 41, [9] * 4),
            (flag(3), 42, []),
            (flag(4), 42 + flag(5), []),
        ]
        if flag(6):
            rows[7] = (0, 41, [8] * 4)
        yield roots, rows


def intern(roots, rows):
    # Precompute exact content identities with ordered child identifiers.
    keys = {}
    ids = [0] * len(rows)
    for i in reversed(range(len(rows))):
        odd, payload, refs = rows[i]
        key = (odd, payload, tuple(ids[j] for j in refs))
        ids[i] = keys.setdefault(key, len(keys))
    order = []
    slots = {}
    hits = []

    def visit(i):
        if ids[i] in slots:
            hits.append(ids[i])
            return
        for j in rows[i][2]:
            visit(j)
        slots[ids[i]] = len(order)
        order.append(i)

    for i in roots:
        visit(i)

    def move(i):
        return len(order) - 1 - slots[ids[i]]

    result = [
        (rows[i][0], rows[i][1], [move(j) for j in rows[i][2]]) for i in reversed(order)
    ]
    trace = [slots[ids[i]] for i in roots]
    for i in order:
        refs = rows[i][2]
        trace.extend(
            [ids[i], int(ids[i] in hits), len(refs), *(slots[ids[j]] for j in refs)]
        )
    return (
        wire([move(i) for i in roots], result),
        ids,
        trace,
        [ids[i] for i in reversed(order)],
        hits[::-1],
    )


def replay(d, oracle):
    cases = list(samples())
    raw = [wire(*case) for case in cases]
    out = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle], cwd=d, input=pack(raw)
    ).splitlines()
    pairs = []
    inputs = []
    expected = []
    hit_count = marked = 0
    matching = shrunk = dead = 0
    for case, original, line in zip(cases, raw, out, strict=True):
        middle, ids, trace, tokens, expected_hits = intern(*case)
        roots, rows = case
        inputs.append(
            [
                len(roots),
                *roots,
                *(
                    v
                    for token, (_, _, refs) in zip(ids, rows, strict=True)
                    for v in (token, len(refs), *refs)
                ),
            ]
        )
        expected.append(trace)
        parts = [[]]
        for x in map(int, line.split()):
            if x == 256:
                parts.append([])
            else:
                parts[-1].append(x)
        actual, dst, hits, flags, cached = map(bytes, parts)
        if actual != middle or [tokens[i] for i in hits] != expected_hits:
            raise ValueError(("early order", case))
        if cached != encode(dst, 1, 1, 19):
            raise ValueError(("cache cycle", case))
        start = 10 + dst[7]
        if flags != encode(dst, 1, 1, 17)[start : start + dst[6]]:
            raise ValueError(("early cache", case))
        hit_count += len(hits)
        marked += len(set(hits))
        matching += original == dst
        shrunk += dst[6] < original[6]
        dead += len(set(ids)) > dst[6]
        for mode in MODES:
            left = encode(original, 1, 1, mode)
            normal = encode(dst, 1, 1, mode)
            pairs.append((mode, left, middle, normal, normal))
    inventory = (
        len(raw),
        len(set(raw)),
        matching,
        shrunk,
        dead,
        len({p[3] for p in pairs}),
    )
    if inventory != (384, 384, 0, 240, 144, 1152):
        raise ValueError(("import inventory", inventory))
    compare(d, pack(inputs), expected)
    if (hit_count, marked) != (5406, 2118):
        raise ValueError(("cache inventory", hit_count, marked))
    print(
        "PASS early 5406 hits 2118 cache flags 2 additional edits rejected and restored"
    )
    print(
        "PASS fixed 384 plain normalizations 384 repeated encodings 384 checksummed cache cycles"
    )
    return pairs


def compare(d, data, expected):
    cpp = load(
        "FEE_TOS",
        TOS,
        "crypto/vm/boc.cpp",
        "6fb2af0f9ad01fe5c8c3206a5f3c12f6299c5025fb15542094b49cc4bfdd3bd9",
    )
    boc = load(
        "FEE_RTOS",
        RUST,
        "block/src/boc.rs",
        "e0ed2a8177c0657e84764102315b33fdfecb809ec00b250f49897eb6b0c3845a",
    )
    cxx = (
        (HERE / "import.cpp.in")
        .read_text()
        .replace("@HIT@", cpp(220, 225))
        .replace("@APPEND@", cpp(237, 254))
        .replace("@WEIGHT@", cpp(256, 256))
        .replace("@RETURN@", cpp(259, 259))
    )
    rust = (
        (HERE / "import.rs.in")
        .read_text()
        .replace("@BOUND@", boc(33, 33))
        .replace("@FLAGS@", boc(310, 312) + boc(314, 314) + boc(322, 331))
        .replace("@WALK@", boc(993, 1028))
    )
    for kind, src, command, edits in (
        (
            "cpp",
            cxx,
            ["g++", "-std=c++20", "-O2", "import.cpp", "-o", "import-cpp"],
            (
                (
                    "cell_list_[pos].should_cache = true;",
                    "cell_list_[pos].should_cache = false;",
                ),
                ("    return pos;", "    return 0;"),
                ("cs.prefetch_ref(i)", "cs.prefetch_ref(cs.size_refs()-1-i)"),
            ),
        ),
        (
            "rs",
            rust,
            [
                "rustc",
                "--edition=2021",
                "-C",
                "overflow-checks=yes",
                "import.rs",
                "-o",
                "import-rs",
            ],
            (
                (
                    "self.cells[i as usize].flags |= CellInfoFlags::SHOULD_CACHE;",
                    "self.cells[i as usize].flags |= CellInfoFlags(0);",
                ),
                ("return Ok(i);", "return Ok(0);"),
                ("refs[i] = child_rev_index;", "refs[i] = 0;"),
            ),
        ),
    ):

        def run(variant, kind=kind, command=command):
            (d / ("import." + kind)).write_text(variant)
            subprocess.run(command, cwd=d, check=True)
            return [
                list(map(int, line.split()))
                for line in subprocess.check_output(
                    ["./import-" + kind], cwd=d, input=data
                ).splitlines()
            ]

        for before, after in edits:
            if src.count(before) != 1:
                raise ValueError(before)
            actual = run(src.replace(before, after))
            if len(actual) != len(expected) or actual[0] == expected[0]:
                raise ValueError(("import control", kind, before))
        if run(src) != expected:
            raise ValueError(kind)
