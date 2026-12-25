"""Nested inline CALLXARGS programs and repeated SETCONTARGS bindings."""

import base64
import hashlib
import json
import os
import subprocess
from pathlib import Path

from cells.cases import bag
from param_cases import integer
from window_cases import TREE, VM, check_results


def samples():
    # CALLXARGS uses the complete outer byte and selected nested pairs.
    for n in (0, 1, 2, 15, 32, 33, 255):
        for outer in range(256):
            for inner in (0, 1, 17, 255):
                yield 0, n, 800, outer, inner
    for n in (15, 32, 33, 255):
        for codes in (
            (255, 255),
            (241, 17, 1),
            (240, 0, 1, 1),
            (15, 0, 0),
            (0, 0, 16),
            (0, 15, 17, 255),
        ):
            for g in range(1, 361):
                yield 0, n, g, *codes

    # Demand stays unrestricted until the final SETCONTARGS.
    for n in (0, 1, 15, 16, 31, 32, 33, 34, 45, 46, 64, 255):
        for prefix in ((15,), (31,), (255, 255, 255), (255, 255, 63, 15)):
            for last in range(256):
                yield 1, n, 800, *prefix, last
    for n in (33, 34, 45, 46, 64, 255):
        for codes in ((255, 255, 63, 0), (255, 255, 255, 15), (255, 255, 63, 15, 16)):
            for g in range(1, 481):
                yield 1, n, g, *codes


def request(row, v):
    kind, n, g, *codes = row
    if kind:
        raw = (
            bytes([0x91, 0x77])
            + b"".join(bytes([0xEC, x]) for x in codes)
            + bytes([0xD9])
        )
    else:
        raw = bytes([0x77])
        for x in reversed(codes):
            raw = bytes([0x90 + len(raw)]) + raw + bytes([0xDA, x, 0x79])
    return (
        json.dumps(
            {
                "code": base64.b64encode(
                    bag([bytes([0, 2 * len(raw)]) + raw])
                ).decode(),
                "global_version": v,
                "stack": [integer(100 + i) for i in range(n)],
                "gas": {"max": g, "limit": g},
            }
        )
        + "\n"
    )


def call_chains(d):
    cases = list(samples())
    oracle = Path(__file__).parent / "vm/Arguments.lean"
    lines = "".join(" ".join(map(str, [i, *row])) + "\n" for i, row in enumerate(cases))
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
    inventory = tuple(
        tuple(
            sum(
                row[0] == k and outcome[0] == status
                for row, outcome in zip(cases, expected, strict=True)
            )
            for status in (0, 2, -14)
        )
        for k in (0, 1)
    )
    if (
        len(cases) != 36736
        or len(set(cases)) != 36736
        or inventory != ((3204, 7068, 5536), (10182, 7327, 3419))
    ):
        raise ValueError(("argument chain coverage", inventory))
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
            raise ValueError("distinct call chains")
    print(
        "PASS argument chains per client",
        len(cases) * 2,
        "15808 calls 20928 bindings per version",
        TREE,
        VM,
    )
