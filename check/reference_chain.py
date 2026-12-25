"""Straight-line ordinary continuations with reused child references."""

import base64
import hashlib
import json
import os
import subprocess
from pathlib import Path

from cells.cases import bag
from window_cases import TREE, VM, check_results


def programs(space):
    # The suffix is PUSHINT 9, an implicit reference, or JMPREF.
    yield b"\x79", ()
    if not space:
        return
    for k in (1, 2):
        yield b"", (k,)
        yield b"\xdb\x3d\x79", (k,)
    for n in (1, 2):
        if n > space:
            continue
        for bs, ks in programs(space - n):
            for k in (1, 2):
                if n == 1:
                    yield b"\xdb\x3c" + bs, (k, *ks)
                    for b in (0, 1):
                        for sense in (0, 1):
                            yield bytes([0x70 + b, 0xE3, sense]) + bs, (k, *ks)
                else:
                    for b in (0, 1):
                        for j in (1, 2):
                            yield bytes([0x70 + b, 0xE3, 15]) + bs, (k, j, *ks)


def samples():
    for code, ks in programs(4):
        yield 800, code, ks
    for code, ks in [
        ("db3cdb3c79", (1, 1)),
        ("db3cdb3d79", (1, 1)),
        ("db3c", (1, 1)),
        ("db3c", (1, 2)),
        ("70e300db3c79", (1, 1)),
        ("71e301db3c79", (1, 1)),
        ("71e30fdb3c79", (1, 2, 1)),
        ("70e30fdb3c79", (1, 2, 1)),
        ("db3cdb3cdb3cdb3c79", (1, 2, 1, 2)),
        ("71e30f70e30f79", (2, 1, 1, 2)),
        ("70e30f70e30f79", (1, 2, 1, 2)),
    ]:
        for gas in range(551):
            yield gas, bytes.fromhex(code), ks


def request(row, v):
    gas, code, ks = row
    ids = sorted(set(ks))
    head = bytes([len(ks), 2 * len(code)]) + code + bytes(ids.index(k) + 1 for k in ks)
    data = bag([head, *[bytes([0, 2, 0x76 + k]) for k in ids]])
    return (
        json.dumps(
            {
                "code": base64.b64encode(data).decode(),
                "global_version": v,
                "stack": [],
                "gas": {"max": gas, "limit": gas},
            }
        )
        + "\n"
    )


def reference_chains(d):
    cases = list(samples())
    if len(cases) != 24920 or len(set(cases)) != 24920:
        raise ValueError("reference chain inventory")
    oracle = Path(__file__).parent / "vm/References.lean"
    lines = "".join(
        " ".join(map(str, [i, g, len(code), *code, *ks])) + "\n"
        for i, (g, code, ks) in enumerate(cases)
    )
    results = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        input=lines.encode(),
        cwd=d,
        timeout=90,
    ).splitlines()
    expected = []
    for i, line in enumerate(results):
        key, status, gas, *vals = map(int, line.split())
        if key != i:
            raise ValueError("sequence index")
        expected.append(
            (-14 if status == 14 else status, gas, status == 0, list(map(str, vals)))
        )
    if len(expected) != len(cases) or any(
        (s == 0 and gas > row[0])
        or (s == -14 and (gas <= row[0] or stack != [str(gas)]))
        for row, (s, gas, _, stack) in zip(cases, expected, strict=True)
    ):
        raise ValueError("reference charge boundary")
    if (
        sum(s == 0 for s, *_ in expected) != 21894
        or sum(s == -14 for s, *_ in expected) != 3026
    ):
        raise ValueError("reference outcomes")
    if any(s != 0 for s, *_ in expected[:18859]):
        raise ValueError("unexpected high-budget refusal")
    rust = Path(os.environ["LEANTOS_MAIN_TOOLS"]) / TREE / "conformance"
    if hashlib.sha256(rust.read_bytes()).hexdigest() != VM:
        raise ValueError(rust)
    for v in (16, 17):
        seen = set()
        for i in range(0, len(cases), 1024):
            block = cases[i : i + 1024]
            payload = [request(row, v).encode() for row in block]
            seen.update(hashlib.sha256(x).digest() for x in payload)
            data = b"".join(payload)
            cpp, rs = (
                [
                    json.loads(x)
                    for x in subprocess.check_output(
                        [client, "vm"], input=data, cwd=d, timeout=90
                    ).splitlines()
                ]
                for client in (os.environ["TRANSFER_CLI"], rust)
            )
            check_results(v, block, cpp, rs, expected[i : i + 1024])
        if len(seen) != len(cases):
            raise ValueError("distinct reference chains")
    print(
        "PASS reference chains per client",
        len(cases) * 2,
        "18859 programs 6061 budget rows per version",
        TREE,
        VM,
    )
