"""Single-instruction integer literals. Compare signed values independently of encoding."""

import base64
import json
import os
import subprocess
from pathlib import Path

from compare import run


def codes():
    for op in range(112, 128):
        yield bytes([op]), 18
    for op in (128, 129, 131, 132, 133):
        size = 2 if op == 129 else 1
        for i in range(size):
            yield bytes([op]) + bytes(i), 18 + 8 * size
        for x in range(256**size):
            yield bytes([op]) + x.to_bytes(size, "big"), 18 + 8 * size
    yield b"\x82", 23
    for prefix in range(256):
        n = 2 + prefix // 8
        head = bytes([130, prefix])
        if n == 33:
            yield head, 10
            continue
        for tail in (bytes(n), bytes([255]) * n, bytes(range(1, n + 1)), bytes(n - 1)):
            yield head + tail, 23


def samples():
    for raw, cost in codes():
        yield raw, 1000
        if (
            len(raw) == 1
            or raw[-1] in (0, 1, 127, 128, 255)
            and (raw[0] != 129 or raw[1] in (0, 127, 128, 255))
        ):
            for g in (cost - 1, cost, cost + 4, cost + 5, cost + 49, cost + 50):
                yield raw, g


def request(raw, gas, v):
    boc = (
        bytes.fromhex("b5ee9c720101010100")
        + bytes([len(raw) + 2, 0, 0, len(raw) * 2])
        + raw
    )
    return (
        json.dumps(
            {
                "code": base64.b64encode(boc).decode(),
                "global_version": v,
                "gas": {"max": gas, "limit": gas},
                "stack": [{"type": "int", "value": "777"}],
            }
        )
        + "\n"
    )


def literals(d, binary, native):
    cases = list(samples())
    if len(set(cases)) != 72431 or len(cases) != 72431:
        raise ValueError("literal coverage")
    rows = [
        " ".join(map(str, [i, 2000, g, len(raw), *raw]))
        for i, (raw, g) in enumerate(cases)
    ]
    lean = (
        subprocess.check_output(
            [
                "lean",
                "-DwarningAsError=true",
                "--run",
                Path(__file__).parent / "vm/Literals.lean",
            ],
            input=("\n".join(rows) + "\n").encode(),
            cwd=d,
        )
        .decode()
        .splitlines()
    )
    for start in range(0, len(rows), 512):
        subset = cases[start : start + 512]
        results = run(
            d, binary, *" ".join(rows[start : start + 512]).split()
        ).splitlines()
        expected = []
        for i, ((raw, g), line) in enumerate(zip(subset, results, strict=True), start):
            key, status, gas, *data = map(int, line.split())
            if key != i or len(data) not in ((1,) if status else (0, 33)):
                raise ValueError((raw, line))
            value = (
                str(int.from_bytes(bytes(data), "big", signed=True)) if data else "NaN"
            )
            if lean[i] != f"{i} {status} {gas} {value}":
                raise ValueError((raw, g, line, lean[i]))
            expected.append(
                (
                    -14 if status == 14 else status,
                    gas,
                    status == 0,
                    ["777", value] if not status else [value],
                )
            )
        if native:
            for v in (16, 17):
                inputs = "".join(request(raw, g, v) for raw, g in subset).encode()
                cpp, rust = (
                    [
                        json.loads(x)
                        for x in subprocess.check_output(
                            [os.environ[name], "vm"], input=inputs, cwd=d
                        ).splitlines()
                    ]
                    for name in ("TRANSFER_CLI", "ELECTOR_VM")
                )
                for j, (c, r, obs) in enumerate(zip(cpp, rust, expected, strict=True)):
                    if (
                        c != r
                        or (c["exit_code"], c["gas_used"], c["committed"], c["stack"])
                        != obs
                    ):
                        raise ValueError((v, subset[j], c, r, obs))
    if len(lean) != len(rows):
        raise ValueError("extra literal output")
    print("PASS literal rows", len(rows))
    if native:
        print("PASS literal native calls per client", len(rows) * 2)
