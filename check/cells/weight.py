"""Cross-check seeded, capped and final weights with native cell ordering."""

import subprocess

from cells.cases import wide
from cells.payload import HERE, RUST, load
from cells.visit import pack
from round2 import TOS


def programs():
    cpp = load(
        "FEE_TOS",
        TOS,
        "crypto/vm/boc.cpp",
        "6fb2af0f9ad01fe5c8c3206a5f3c12f6299c5025fb15542094b49cc4bfdd3bd9",
    )
    header = load(
        "FEE_TOS",
        TOS,
        "crypto/vm/boc.h",
        "07e4b405838ca5cfb1574368f6270aa7e076ecde7f89c4692c89f74fe1c046c8",
    )
    boc = load(
        "FEE_RTOS",
        RUST,
        "block/src/boc.rs",
        "e0ed2a8177c0657e84764102315b33fdfecb809ec00b250f49897eb6b0c3845a",
    )
    cxx = (
        (HERE / "weight.cpp.in")
        .read_text()
        .replace("@BOUND@", header(265, 265))
        .replace("@SEED@", cpp(256, 256))
        .replace("@FIRST@", cpp(263, 288))
        .replace("@SECOND@", cpp(289, 302))
    )
    first = boc(720, 754).replace(
        "smallvec::SmallVec::<[usize; MAX_REFERENCES_COUNT]>::new()",
        "Vec::<usize>::new()",
    )
    seed = boc(1017, 1017).split(", ")[1]
    rust = (
        (HERE / "weight.rs.in")
        .read_text()
        .replace("@BOUNDS@", boc(33, 34))
        .replace("@FIRST@", first)
        .replace("@SECOND@", boc(756, 782))
        .replace("@SEED@", seed)
    )
    return cxx, rust


def postorder(roots, edges):
    order = []

    def visit(i):
        if i in order:
            return
        for j in edges[i]:
            visit(j)
        order.append(i)

    for i in roots:
        visit(i)
    return order


def tables():
    for seed in range(384):
        # Generate ten distinct identities. DFS import visits each child
        # once, preserving every occurrence in reference and root lists.
        roots = [0] if seed % 3 == 0 else [0, 1] if seed % 3 == 1 else [1, 0, 1]
        edges = []
        state = seed
        for i in range(9):
            refs = [] if len(roots) > 1 and i == 0 else [i + 1]
            state = (state * 1664525 + 1013904223) % 2**32
            for _ in range((state >> 16) % 4):
                state = (state * 1664525 + 1013904223) % 2**32
                refs.append(i + 1 + ((state >> 16) % (9 - i)))
            if state & 1:
                refs.reverse()
            edges.append(refs)
        edges.append([])
        order = postorder(roots, edges)
        order.reverse()
        remap = {i: j for j, i in enumerate(order)}
        ordered = [[remap[j] for j in edges[i]] for i in order]
        original = wide(
            1, 1, roots, [(bytes([i]), refs) for i, refs in enumerate(edges)]
        )
        wire = wide(
            1,
            1,
            [remap[i] for i in roots],
            [(bytes([i]), refs) for i, refs in zip(order, ordered, strict=True)],
        )
        yield original, wire, ordered


def replay(d, oracle):
    rows = list(tables())
    data = pack(
        [10, *(x for refs in edges for x in (len(refs), *refs))] for _, _, edges in rows
    )

    def invoke(stdin, *cmd):
        return [
            list(map(int, line.split()))
            for line in subprocess.check_output(cmd, input=stdin, cwd=d).splitlines()
        ]

    out = invoke(
        pack(raw for _, raw, _ in rows),
        "lean",
        "-DwarningAsError=true",
        "--run",
        oracle,
    )
    want = [x[:30] for x in out]
    pairs = [
        (0, original, wire, bytes(x[30:]), bytes(x[30:]))
        for (original, wire, _), x in zip(rows, out, strict=True)
    ]
    counts = (
        len({p[1] for p in pairs}),
        sum(p[1] != p[3] for p in pairs),
        sum(255 in x[::3] for x in want),
        sum(0 in x[2::3] for x in want),
        sum(64 in x[2::3] for x in want),
    )
    if len(rows) != 384 or counts != (384, 106, 69, 329, 3):
        raise ValueError(("weight coverage", counts))
    cpp, rust = programs()
    for kind, src, command, edits in (
        (
            "cpp",
            cpp,
            ["g++", "-std=c++20", "-O2", "weight.cpp", "-o", "weight-cpp"],
            (
                ("sum++ / c", "sum / c", 0),
                ("sum <= dci.wt", "sum < dci.wt", 0),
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
                "weight.rs",
                "-o",
                "weight-rs",
            ],
            (
                (
                    "MAX_CELL_DISTR_WEIGHT - 1 + j as u32",
                    "MAX_CELL_DISTR_WEIGHT - 1",
                    156,
                ),
                ("weight.min(MAX_CELL_WEIGHT)", "weight.min(MAX_CELL_WEIGHT-1)", 7),
            ),
        ),
    ):

        def run(variant, kind=kind, command=command):
            (d / ("weight." + kind)).write_text(variant)
            subprocess.run(command, cwd=d, check=True)
            return invoke(data, "./weight-" + kind)

        for before, after, first in edits:
            if src.count(before) != 1:
                raise ValueError(before)
            actual = run(src.replace(before, after))
            if (
                len(actual) != len(want)
                or actual[:first] != want[:first]
                or actual[first] == want[first]
            ):
                raise ValueError(("weight control", kind, before))
        got = run(src)
        if got != want:
            raise ValueError(kind)
    return pairs
