"""Compare level-zero special layouts and the grouped Merkle fields."""

import subprocess
from pathlib import Path

from cells.payload import RUST, load
from cells.visit import pack
from round2 import TOS

HERE = Path(__file__).parent


def cases():
    # Each observation is a digest followed by its big-endian depth.
    for d in (0, 1, 255, 256, 257, 1023, 1024, 32767, 32768, 65534, 65535):
        a = bytes((i * 17 + d) % 256 for i in range(32)) + d.to_bytes(2, "big")
        b = bytes((i * 13 + d + 1) % 256 for i in range(32)) + (65535 - d).to_bytes(
            2, "big"
        )
        pool = (a, b)
        for refs in ((0,), (1,), (0, 0), (1, 1), (0, 1), (1, 0)):
            payload = (
                bytes([2 + len(refs)])
                + b"".join(pool[i][:32] for i in refs)
                + b"".join(pool[i][32:] for i in refs)
            )
            start = [8 * len(payload), len(refs), *refs, *a, *b]
            yield [*start, *payload], 1
            for i in range(1, len(payload)):
                bad = bytearray(payload)
                bad[i] ^= 128
                yield [*start, *bad], 0
    # All nonempty special payload lengths, including non-byte-aligned ones.
    for tag in (2, 3, 4):
        for bits in range(8, 1024):
            for n in range(5):
                payload = bytearray((bits + 7) // 8)
                payload[0] = tag
                if bits % 8:
                    payload[-1] = 128 >> (bits % 8)
                ok = bits == {2: 264, 3: 280, 4: 552}[tag] and n == tag - 2
                yield [bits, n, *([0] * (n + 68)), *payload], int(ok)


def programs():
    cpp = load(
        "FEE_TOS",
        TOS,
        "crypto/vm/cells/DataCell.cpp",
        "80bdb2f6c0e0e005588f87c2138dc2b574da6f408e77813ed378c125b710771c",
    )
    cell = load(
        "FEE_RTOS",
        RUST,
        "block/src/cell/mod.rs",
        "4750d31dd36f14b26c6e4bfa181e1b34a2b9d7ec4fa6c05afeae7d94b5b90dbf",
    )
    reader = load(
        "FEE_RTOS",
        RUST,
        "block/src/boc.rs",
        "e0ed2a8177c0657e84764102315b33fdfecb809ec00b250f49897eb6b0c3845a",
    )
    builder = load(
        "FEE_RTOS",
        RUST,
        "block/src/cell/builder.rs",
        "033f0b24d73edc232ee99874887edf6982dc78a02b66c60e40c88d9137ff886e",
    )
    return [
        (
            "cpp",
            (HERE / "special.cpp.in")
            .read_text()
            .replace("@LAYOUT@", cpp(208, 229))
            .replace("@MERKLE@", cpp(238, 267)),
            ["g++", "-std=c++20", "-O2"],
            [
                ("refs_cnt_ != 0", "refs_cnt_ == 0"),
                ("stored_hash !=", "stored_hash =="),
                ("stored_depth !=", "stored_depth =="),
                ("1 + 2 * hash_bytes + 2", "1 + 2 * hash_bytes"),
                ("check_merkle_child(1,", "check_merkle_child(0,"),
            ],
        ),
        (
            "rs",
            (HERE / "special.rs.in")
            .read_text()
            .replace("@LAYOUT@", cell(1877, 1907))
            .replace("@READER@", reader(2270, 2299))
            .replace("@BUILDER@", builder(214, 246)),
            ["rustc", "--edition=2021", "-C", "overflow-checks=yes"],
            [
                ("refs_count != 0", "refs_count == 0"),
                ("depth.to_be_bytes()", "depth.to_le_bytes()"),
                ("depths[i]", "depths[0]"),
                ("child = cell.reference(i)?;", "child = cell.reference(0)?;"),
                ("child.depth(0).to_be_bytes()", "child.depth(0).to_le_bytes()"),
                ("child.hash(0).as_slice() !=", "child.hash(0).as_slice() =="),
            ],
        ),
    ]


def replay(d, oracle):
    rows, expect = zip(*cases(), strict=True)
    if (len(rows), sum(expect)) != (19046, 69):
        raise ValueError(("special count", len(rows), sum(expect)))
    data = pack(rows)
    result = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle], cwd=d, input=data
    )
    if tuple(map(int, result.splitlines())) != expect:
        raise ValueError("special model")
    for ext, src, compiler, edits in programs():
        path = d / ("special." + ext)
        out = d / ("special-" + ext)
        expected = [(i,) * (1 if ext == "cpp" else 3) for i in expect]

        def check(source, compiler=compiler, path=path, out=out):
            path.write_text(source)
            subprocess.run([*compiler, path, "-o", out], check=True, cwd=d)
            lines = subprocess.check_output([out], cwd=d, input=data).splitlines()
            return [tuple(map(int, line.split())) for line in lines]

        changes = []
        for before, after in edits:
            if src.count(before) != 1:
                raise ValueError(before)
            actual = check(src.replace(before, after))
            channels = {
                i
                for row, truth in zip(actual, expected, strict=True)
                for i, (left, right) in enumerate(zip(row, truth, strict=True))
                if left != right
            }
            changes.append(channels)
            if not channels:
                raise ValueError(("special edit", before))
        if changes != (
            [{0}] * 5 if ext == "cpp" else [{0, 1, 2}, {0, 1}, {1}, {0}, {2}, {2}]
        ):
            raise ValueError(("special channels", ext, changes))
        if check(src) != expected:
            raise ValueError(("special source", ext))
    print(
        "PASS special 19046 layouts and child fields 69 matches 11 edits rejected and restored"
    )
