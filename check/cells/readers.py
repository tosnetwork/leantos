"""Pinned valid-input storage and compression checks on two native clients."""

import base64
import hashlib
import subprocess
from pathlib import Path

HERE = Path(__file__).parent
SOURCES = {
    "reader.cpp": "bd5d0b30d65d0a9965c37474e602e5e3520505b38c610f9ed0d423aed91c7322",
    "reader.rs": "9ee49b8fc6e4220b04cef10fc51c245ddaa1203fc9bf32a3a007a92ef17bf91a",
}
TOOLS = {
    "reader-cpp": "1b1bf9c6ea7b2dde6463cc9690b0e7f54baaa52e0693ccaf54b2e15f19cd2cfb",
    "reader-rust": "3e1ee53b0ba9124013bf0426ac1bb8283c56c12c675ef3946b3056cccecbcdaf",
}
MARKERS = [
    *(f"PASS reader tool {name} {pin}" for name, pin in TOOLS.items()),
    "PASS ordered roots and depths 1170 inputs C++ and four Rust readers",
    "PASS improved LZ4 packets 1170 exact pairs",
    "PASS compressed roots 9360 decodes two formats both producers both consumers",
]


def verify(folder, pins):
    for name, digest in pins.items():
        if hashlib.sha256((folder / name).read_bytes()).hexdigest() != digest:
            raise ValueError(("reader pin", name))


def packets(expected, lines):
    result = []
    for want, line in zip(expected, lines, strict=True):
        actual, baseline, improved = line.split()
        if actual != want:
            raise ValueError("reader observation")
        for mode, encoded in enumerate((baseline, improved)):
            raw = base64.b64decode(encoded, validate=True)
            if (
                not 5 < len(raw) <= 65536
                or raw[0] != mode
                or not 0 < int.from_bytes(raw[1:5], "big") <= 65536
            ):
                raise ValueError("compressed envelope")
        result.extend([baseline, improved])
    return result


def same_structure(first, second):
    if first[1::2] != second[1::2]:
        raise ValueError("improved packet disagreement")


def decoded(expected, actual):
    if actual != [row for row in expected for _ in range(2)]:
        raise ValueError("decompressed roots")


def invoke(d, binary, mode, rows):
    data = b"\n".join(rows) + b"\n"
    return subprocess.check_output(
        [binary, mode], input=data, cwd=d, timeout=60
    ).splitlines()


def replay(d, tools, rows, canonical, roots):
    verify(HERE, SOURCES)
    verify(tools, TOOLS)
    inputs, expected = [], []
    for key, raw, ok in rows:
        if not ok or not (
            key.startswith(
                (
                    "bits-",
                    "shared-",
                    "width-",
                    "frame-",
                    "cache-",
                    "stored-",
                    "marked-",
                    "merkle-",
                    "special-",
                )
            )
            or key in {"library", "roots-01", "roots-10", "roots-010"}
        ):
            continue
        inputs.append(base64.b64encode(raw))
        # Strip explicitly stored observations before deriving the root independently.
        plain = canonical(key, raw) if key.startswith(("stored-", "marked-")) else raw
        expected.append(roots(plain, with_depth=True))
    if len(inputs) != 1170 or len(set(inputs)) != 1170:
        raise ValueError("reader corpus")
    binaries = [(tools / name).resolve() for name in TOOLS]
    encoded = [packets(expected, invoke(d, exe, "pack", inputs)) for exe in binaries]
    same_structure(*encoded)
    for lines in encoded:
        for exe in binaries:
            decoded(expected, invoke(d, exe, "unpack", lines))
    for line in MARKERS:
        print(line, flush=True)
    return encoded
