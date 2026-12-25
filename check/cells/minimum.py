"""Minimum declared cell bytes for complete BOCs with two distinct root slots."""

import base64
import hashlib
import itertools
import json
import subprocess

from cells.frames import MODES, encode
from cells.visit import pack


def cases():
    for w, z, mode, n, delta in itertools.product(
        range(1, 5), range(1, 9), MODES, (2, 3), (-1, 0, 1)
    ):
        # Two root descriptors and a variable payload. The three-cell
        # version also has one actual edge, which takes w bytes on the wire.
        size = w + delta
        body = bytes([0, 0, n - 2, 2 * size]) + b"M" * size
        if n == 3:
            body += bytes([2, 0, 0])
        start = bytes.fromhex("b5ee9c720101") + bytes([n, 2, 0, len(body), 0, 1]) + body
        yield encode(start, w, z, mode), delta


MODEL = "PASS minimum body 1152 frames 384 short 384 exact 384 longer"
NATIVE = "PASS native body minimum 1152 ordered replies per codec"
# These reviewed executables predate the switch from distinct roots to a
# single reference discount. Future binaries must match the C++ transcript.
HISTORICAL = {
    "0a8a88f75aa224ab21f2e4b3590d4eac65aee0e60d49516464f420bda06ebdfb",
    "0bb791f99f45557a9d0fda7932168968f635f377b73dcdc4c0eb44bafa20e367",
    "0d1b0b4c0ccaed01ea08fddd5eba67987c15d0b1fa0779a35df2a1c7cd9279d2",
    "219162a32e8afd0dd05092f63fbeef2d47ba84c29a47e12047eae34ff1647993",
    "4488bde3cf8b2d65a7de322797964468455d969666fec56d7f4c7f6eb56095c0",
    "664bc1423a1fc0bc34a7f551bdc5bb5f3729414a090568d98a766813b7a4cb41",
    "7a911117f22b4806141d750e435e6cbd9c69ec16dbb8e76ce1caad8a28ea5a4c",
    "a171f9987497121f59012645be38a3ac2abb7c891c4fc29b991dcba671216d22",
    "c6c0ef9b09f04a6928a52c3882695a18be8eb457db1cf197f919eeadb3bd88ae",
    "cb53a51639bff2f2359709d48073a49f070ea6119263477ee87a415d450a1586",
    "e78d4fc1fc57197b2c3bfed0223152c1e3f172b42619988bdc094379bedf3e88",
}
ACCEPT_ALL = "673c4a3ca20d3537f090d2daa485f29e2fe09f02d5959c12a8d2b226c6ed8f69"
REFERENCE = "8aba0e4be13d4b776ed604840434094ef19ed53026f5ea87d8aa6808bf274612"


def inventory():
    rows = list(cases())
    if (
        len(rows) != 1152
        or len({raw for raw, _ in rows}) != 1152
        or [sum(d == delta for _, d in rows) for delta in (-1, 0, 1)] != [384] * 3
    ):
        raise ValueError("minimum body coverage")
    return rows


def verify(rows, lines):
    for (raw, delta), line in zip(rows, lines, strict=True):
        expected = list(raw) if delta >= 0 else [256]
        if list(map(int, line.split())) != expected:
            raise ValueError(("minimum body", delta, raw.hex(), line))


def replay(d, oracle, binary):
    rows = inventory()
    data = pack(raw for raw, _ in rows)
    output = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        input=data,
        cwd=d,
        timeout=90,
    )
    verify(rows, output.splitlines())
    verify(
        rows,
        (
            subprocess.check_output([binary, *map(str, raw)], cwd=d, timeout=15)
            for raw, _ in rows
        ),
    )
    print(MODEL)


def native(d, binary, pin):
    rows = inventory()
    data = "".join(
        json.dumps({"type": "cell", "mode": 0, "boc": base64.b64encode(raw).decode()})
        + "\n"
        for raw, _ in rows
    ).encode()
    output = subprocess.check_output([binary, "codec"], input=data, cwd=d, timeout=90)
    replies = list(map(json.loads, output.splitlines()))
    historical = pin in HISTORICAL
    for (raw, delta), reply in zip(rows, replies, strict=True):
        expected = "accepted" if historical or delta >= 0 else "rejected"
        if reply["outcome"] != expected:
            raise ValueError(("minimum body outcome", pin, raw.hex(), reply))
    # Bind both ordered roots and normalized bytes, including historical
    # replies on the 384 inputs the current clients reject.
    canonical = json.dumps(replies, sort_keys=True, separators=(",", ":")).encode()
    if hashlib.sha256(canonical).hexdigest() != (
        ACCEPT_ALL if historical else REFERENCE
    ):
        raise ValueError(("minimum body transcript", pin))
    print("Minimum body differences vs C++", pin, 384 if historical else 0)
