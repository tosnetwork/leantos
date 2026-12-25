"""Compare the three visitation phases on already imported tables."""

import subprocess

from cells.cases import wide
from cells.payload import HERE, RUST, load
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
        (HERE / "visit.cpp.in")
        .read_text()
        .replace("@SPECIAL@", header(327, 329))
        .replace("@ORDER@", cpp(313, 335))
        .replace("@WALK@", cpp(341, 385))
    )
    rust = (
        (HERE / "visit.rs.in")
        .read_text()
        .replace("@STATUS@", boc(300, 305) + "\n" + boc(333, 335))
        .replace("@ARRANGED@", boc(374, 376))
        .replace("@WALK@", boc(802, 927).replace("$cell_info_type", "Row"))
    )
    return cxx, rust


def tables():
    for roots, edges in (
        ([0], [[1, 2, 3, 1], [4, 5], [5], [6], [6], [], []]),
        ([0, 1, 0], [[2, 3], [3, 4], [5], [5, 6], [6], [], []]),
        ([1, 0, 1, 2], [[2, 5], [2, 3], [3, 4], [5, 6], [6], [6], []]),
        ([0, 2], [[1], [2], [3], [4], [5], [6], []]),
        ([2, 1, 0], [[3], [4], [5, 6], [], [], [], []]),
        ([0, 1], [[2, 2, 3, 4], [5, 6], [4, 5], [6], [5], [], []]),
    ):
        for mask in range(128):
            yield roots, edges, mask


def pack(rows):
    return "".join(" ".join(map(str, row)) + "\n" for row in rows).encode()


def replay(d, oracle):
    rows = list(tables())
    wire = pack(
        [mask, *wide(1, 1, roots, [(bytes([i]), refs) for i, refs in enumerate(edges)])]
        for roots, edges, mask in rows
    )
    data = pack(
        [
            7,
            len(roots),
            mask,
            *roots,
            *(x for refs in edges for x in (len(refs), *refs)),
        ]
        for roots, edges, mask in rows
    )

    def invoke(stdin, *cmd):
        return [
            list(map(int, line.split()))
            for line in subprocess.check_output(cmd, input=stdin, cwd=d).splitlines()
        ]

    want = invoke(wire, "lean", "-DwarningAsError=true", "--run", oracle)
    if (
        len(want) != 768
        or len({tuple(r) for r in want}) != 10
        or len(set(wire.splitlines())) != 768
    ):
        raise ValueError("visit inventory")
    cpp, rust = programs()
    for kind, src, command, edits in (
        (
            "cpp",
            cpp,
            ["g++", "-std=c++20", "-O2", "visit.cpp", "-o", "visit-cpp"],
            (
                ("cell_list_[child_idx].is_special()", "false"),
                (
                    "dci.ref_idx[j] = revisit(dci.ref_idx[j], 2);",
                    "revisit(dci.ref_idx[j], 2);",
                ),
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
                "visit.rs",
                "-o",
                "visit-rs",
            ],
            (
                (
                    "self.cells[child_index].weight == 0",
                    "self.cells[child_index].weight != 0",
                ),
                (
                    "new_roots_indexes.push(new_root_index as usize);",
                    "new_roots_indexes.push(root_index);",
                ),
            ),
        ),
    ):

        def run(variant, kind=kind, command=command):
            (d / ("visit." + kind)).write_text(variant)
            subprocess.run(command, cwd=d, check=True)
            return invoke(data, "./visit-" + kind)

        for (before, after), first in zip(edits, (4, 0), strict=True):
            if src.count(before) != 1:
                raise ValueError(before)
            actual = run(src.replace(before, after))
            if (
                len(actual) != len(want)
                or actual[:first] != want[:first]
                or actual[first] == want[first]
            ):
                raise ValueError(("visit control", kind, before))
        if run(src) != want:
            raise ValueError(kind)
    print("PASS visit 768 tables 10 layouts 4 edits rejected and restored")
