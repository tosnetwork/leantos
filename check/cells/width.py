"""Compare pinned generic BOC width decisions on aggregate counters."""

import subprocess

from cells.payload import HERE, RUST, load
from round2 import TOS


def programs():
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
    cxx = (HERE / "width.cpp.in").read_text().replace("@SIZE@", cpp(388, 412))
    rust = (
        (HERE / "width.rs.in")
        .read_text()
        .replace("@PARAMS@", boc(622, 632))
        .replace("@DIGITS@", boc(937, 947))
    )
    return cxx, rust


def counters():
    counts = [1, 2, 2**31 - 1] + [256**w + d for w in (1, 2, 3) for d in (-1, 0, 1)]
    for mode in (0, 1, 2, 3, 17, 19):
        for n in counts:
            for r in counts:
                yield mode, n, r, 2 * n, n - 1
        # Synthetic counters isolate each offset transition, including a
        # carried reference byte. These need not describe attainable graphs.
        for z in range(1, 7):
            threshold = 256**z // (2 if mode & 16 else 1)
            for delta in (-1, 0, 1):
                for n, r in ((2, 1), (2, 256), (256, 1)):
                    yield mode, n, r, threshold + delta - 1, 1


def expected(row, maximum):
    mode, n, r, data, refs = row
    w = ((max(n, r) if maximum else n).bit_length() + 7) // 8
    size = data + refs * w
    z = ((size * (2 if mode & 16 else 1)).bit_length() + 7) // 8
    return f"{w} {size} {z}"


def replay(d, oracle):
    rows = list(counters())
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows).encode()
    cpp = [expected(row, False) for row in rows]
    rust = [expected(row, True) for row in rows]
    both = [a + " " + b for a, b in zip(cpp, rust, strict=True)]
    if (
        len(set(rows)) != 1188
        or len(rows) != 1188
        or sum(a != b for a, b in zip(cpp, rust, strict=True)) != 432
    ):
        raise ValueError("width inventory")

    def invoke(*cmd):
        return subprocess.check_output(cmd, input=data, cwd=d).decode().splitlines()

    if invoke("lean", "-DwarningAsError=true", "--run", oracle) != both:
        raise ValueError("width model")
    cxx, rs = programs()
    for kind, src, want, command, edits in (
        (
            "cpp",
            cxx,
            cpp,
            ["g++", "-std=c++20", "-O2", "width.cpp", "-o", "size-cpp"],
            (
                ("while (cell_count >=", "while (cell_count >", 0),
                ("data_bytes_adj * 2", "data_bytes_adj * 1", 938),
            ),
        ),
        (
            "rs",
            rs,
            rust,
            [
                "rustc",
                "--edition=2021",
                "-C",
                "overflow-checks=yes",
                "width.rs",
                "-o",
                "size-rs",
            ],
            (
                (
                    ".max(self.roots_count())",
                    ".max(self.roots_count().min(self.cells_count()))",
                    2,
                ),
                ("self.references * ref_size", "self.references", 14),
            ),
        ),
    ):

        def run(variant, kind=kind, command=command):
            (d / ("width." + kind)).write_text(variant)
            subprocess.run(command, cwd=d, check=True)
            return invoke("./size-" + kind)

        for before, after, first in edits:
            if src.count(before) != 1:
                raise ValueError(before)
            got = run(src.replace(before, after))
            if (
                len(got) != len(want)
                or got[:first] != want[:first]
                or got[first] == want[first]
            ):
                raise ValueError(("width mutation", before))
        if run(src) != want:
            raise ValueError(("width restoration", kind))
    print(
        "PASS width counters 1188 checks 432 root differences 4 edits rejected and restored"
    )
