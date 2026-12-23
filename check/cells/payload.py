"""Replay descriptor and bit-length excerpts over all final-byte classes."""

import hashlib
import os
import subprocess
from pathlib import Path

from cells.cases import bag
from compare import run, source
from round2 import TOS

HERE = Path(__file__).parent
RUST = "bb4349ba51d46784bbb4e040598f987956dfd2a2"
MARKERS = [
    "PASS payload lengths f076bc6d bb4349ba 65281 classes 130049 rows signed unsigned and Rust",
    "PASS payload excerpts 3 edits rejected and restored",
]


def load(env, rev, path, digest):
    raw = source(os.environ[env], rev, path)
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(("payload source", path))
    lines = raw.decode().splitlines()
    return lambda start, end: "\n".join(lines[start - 1 : end])


def guard(line):
    line = line.strip()
    if not line.startswith("if ") or not line.endswith(" {"):
        raise ValueError(line)
    return line[3:-2]


def programs():
    cpp = load(
        "FEE_TOS",
        TOS,
        "crypto/vm/boc.cpp",
        "6fb2af0f9ad01fe5c8c3206a5f3c12f6299c5025fb15542094b49cc4bfdd3bd9",
    )
    cell = load(
        "FEE_RTOS",
        RUST,
        "block/src/cell/mod.rs",
        "4750d31dd36f14b26c6e4bfa181e1b34a2b9d7ec4fa6c05afeae7d94b5b90dbf",
    )
    boc = load(
        "FEE_RTOS",
        RUST,
        "block/src/boc.rs",
        "e0ed2a8177c0657e84764102315b33fdfecb809ec00b250f49897eb6b0c3845a",
    )
    cxx = (
        (HERE / "payload.cpp.in")
        .read_text()
        .replace("@LENGTH@", cpp(74, 75))
        .replace("@BITS@", cpp(82, 93))
    )
    functions = [cell(241, 252), cell(301, 303), cell(354, 367), cell(375, 380)]
    rust = (
        (HERE / "payload.rs.in")
        .read_text()
        .replace("@FUNCTIONS@", "\n".join(functions))
        .replace("@DIRECT@", guard(boc(1854, 1854)))
        .replace("@FILE@", guard(boc(2251, 2251)))
        .replace("@STREAM@", guard(cell(2360, 2360)))
    )
    return cxx, rust


def length(d, x):
    # Locate the least significant set bit using the isolated low bit.
    bits = (d + 1) // 2 * 8
    if not d % 2:
        return bits
    if x in (0, 128):
        return None
    return bits - (x & -x).bit_length()


def expected():
    result = bytearray()
    classes = refused = 0
    for d in range(256):
        n = (d + 1) // 2
        for fill in range(2 if n > 1 else 1):
            for x in range(256 if n else 1):
                classes += fill == 0
                bits = length(d, x)
                if bits is None:
                    bits = 65535
                    refused += 1
                result.append(n)
                result.extend(bits.to_bytes(2, "little"))
    if (classes, refused, len(result)) != (65281, 510, 130049 * 3):
        raise ValueError("payload inventory")
    return bytes(result)


def replay(d):
    want = expected()
    if run(d, "lean", "-DwarningAsError=true", "--run", HERE / "Payload.lean") != want:
        raise ValueError("Lean payload lengths")
    cxx, rust = programs()

    def cpp(src, flag="-fsigned-char"):
        (d / "payload.cpp").write_text(src)
        run(d, "g++", "-std=c++20", "-O2", flag, "payload.cpp", "-o", "payload-cpp")
        return subprocess.check_output(["./payload-cpp"], cwd=d)

    def rs(src):
        (d / "payload.rs").write_text(src)
        run(
            d,
            "rustc",
            "--edition=2021",
            "-C",
            "overflow-checks=yes",
            "payload.rs",
            "-o",
            "payload-rust",
        )
        return subprocess.check_output(["./payload-rust"], cwd=d)

    for build, src, before, after, first in (
        (cpp, cxx, "last & 0x7f", "last & 0xff", 129),
        (cpp, cxx, "data_len * 8", "data_len * 7", 257),
        (
            rs,
            rust,
            "x.trailing_zeros() as usize;",
            "x.trailing_zeros() as usize / 2;",
            3,
        ),
    ):
        if src.count(before) != 1:
            raise ValueError(before)
        actual = build(src.replace(before, after))
        if (
            len(actual) != len(want)
            or actual[: first * 3] != want[: first * 3]
            or actual[3 * first : 3 * first + 3] == want[3 * first : 3 * first + 3]
        ):
            raise ValueError(("payload control", before))
    if cpp(cxx) != want or cpp(cxx, "-funsigned-char") != want or rs(rust) != want:
        raise ValueError("native payload lengths")
    for marker in MARKERS:
        print(marker)


def compare_lengths(actual):
    rows = ((d, x) for d in range(256) for x in range(256))
    for (d, x), value in zip(rows, actual, strict=True):
        bits = length(d, x)
        if value != (1024 if bits is None else bits):
            raise ValueError(("payload bits", d, x, bits, value))


def frames():
    # Short odd, longest aligned and longest partial records.
    for d in (1, 254, 255):
        for x in range(256):
            data = bytes([85]) * ((d + 1) // 2 - 1) + bytes([x])
            raw = bag([bytes([0, d]) + data])
            yield "payload", raw, length(d, x) is not None


def rattle(d, binary):
    compare_lengths(map(int, run(d, binary, "261").splitlines()))
    print("PASS Rattle payload decisions 65536 inputs and 768 ordinary frames")
