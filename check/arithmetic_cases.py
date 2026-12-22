"""Signed arithmetic, comparison and NaN on either side of a binary operator."""

import base64
import itertools
import json
import os
import subprocess
from pathlib import Path

from compare import run

LIMIT = 2**256
VALUES = (
    -LIMIT,
    -LIMIT + 1,
    -(2**128),
    -129,
    -1,
    0,
    1,
    127,
    2**128,
    LIMIT - 2,
    LIMIT - 1,
)


def cases():
    for quiet, op in itertools.product(
        (0, 1),
        [
            *range(9),
            *range(10, 15),
            *range(16, 22),
            *range(24, 38),
            *range(40, 44),
            *range(48, 52),
        ],
    ):
        if quiet and op in (36, 37):
            continue
        binary = (
            op in (0, 1, 2, 8, 12, 13, 16, 17, 18, 40, 41, 48, 49, 50) or 25 <= op <= 31
        )
        immediate = op in (6, 7, 10, 11, 20, 21) or 32 <= op <= 35
        for imm in range(256 if immediate else 1):
            cost = 18 + 8 * (quiet + (immediate or op >= 40))
            inputs = [
                (3 if binary else 0, 3, x, y)
                for x in (VALUES if binary else (0,))
                for y in VALUES
            ]
            if op in (20, 21):
                bound = 2 ** (imm + int(op == 21))
                inputs.extend(
                    (0, 3, 0, n)
                    for n in (-bound - 1, -bound, bound - 1, bound)
                    if -LIMIT <= n < LIMIT and n not in VALUES
                )
            if op in (12, 13, 40, 41):
                inputs.extend(
                    (3, 3, x, n) for x in VALUES for n in range(1024) if n not in VALUES
                )
                inputs.extend([(3, 3, 1, 1024), (1, 3, 0, 1024), (1, 3, 0, -1)])
            if op in (12, 13, 14, 40, 41):
                # A null tag must override any unused integer payload.
                inputs.append((3 if binary else 0, 1, 0, -LIMIT))
            if op == 14:
                inputs.extend((0, 3, 0, n) for n in range(1025) if n not in VALUES)
            if op in (42, 43):
                inputs.extend(
                    (0, 3, 0, n)
                    for k in range(256)
                    for n in [2**k, -(2**k) - 1]
                    if n not in VALUES
                )
            if 32 <= op <= 35:
                k = imm if imm < 128 else imm - 256
                inputs.extend(
                    (0, 3, 0, n) for n in (k - 1, k, k + 1) if n not in VALUES
                )
            edge = imm in (0, 1, 127, 128, 255)
            if edge:
                inputs.extend([(0, 0, 0, 0), (0, 1, 0, 0), (0, 2, 0, 0)])
                if binary:
                    inputs.extend(
                        [
                            (0, 3, 0, 1),
                            (1, 1, 0, 0),
                            (1, 3, 0, 1),
                            (3, 1, 1, 0),
                            (3, 2, 1, 0),
                            (2, 3, 0, 1),
                            (2, 2, 0, 0),
                            (2, 1, 0, 0),
                            (1, 2, 0, 0),
                        ]
                    )
            for left, top, x, y in inputs:
                budgets = [1000]
                if (
                    edge
                    and left != 2
                    and top != 2
                    and x in (0, 1)
                    and y in (0, 1, -LIMIT, LIMIT - 1)
                ):
                    budgets.extend(
                        [cost - 1, cost, cost + 4, cost + 5, cost + 49, cost + 50]
                    )
                for gas in budgets:
                    yield op, quiet, imm, gas, left, top, x, y


def wire(row, version):
    op, q, imm, g, left, top, x, y = row
    raw = (
        (b"\x83\xff" if top == 2 else b"")
        + (b"\xb7" if q else b"")
        + (bytes([182, op - 40]) if op >= 40 else bytes([160 + op]))
    )
    if op in (6, 7, 10, 11, 20, 21) or 32 <= op <= 35:
        raw += bytes([imm])
    if left == 2:
        raw = bytes.fromhex("83ff" if top == 2 else "83ff01") + raw
    cell = (
        bytes.fromhex("b5ee9c720101010100")
        + bytes([len(raw) + 2, 0, 0, len(raw) * 2])
        + raw
    )
    stack = [
        {"type": "int", "value": str(n)} if kind == 3 else {"type": "null"}
        for kind, n in ((left, x), (top, y))
        if kind in (1, 3)
    ]
    return (
        json.dumps(
            {
                "code": base64.b64encode(cell).decode(),
                "global_version": version,
                "stack": stack,
                "gas": {"max": g, "limit": g},
            }
        )
        + "\n"
    )


def arithmetic(d, binary, native):
    rows = list(cases())
    if len(rows) != 174466 or len(set(rows)) != 174466:
        raise ValueError("signed integer operations coverage")
    data = "".join(" ".join(map(str, [i, *row])) + "\n" for i, row in enumerate(rows))
    lean = (
        subprocess.check_output(
            [
                "lean",
                "-DwarningAsError=true",
                "--run",
                Path(__file__).parent / "vm/Arithmetic.lean",
            ],
            input=data.encode(),
            cwd=d,
        )
        .decode()
        .splitlines()
    )
    for start in range(0, len(rows), 160):
        subset = rows[start : start + 160]
        args = []
        for i, (*fields, x, y) in enumerate(subset, start):
            args.extend(
                map(
                    str,
                    [
                        i,
                        2001,
                        *fields,
                        *x.to_bytes(33, "little", signed=True),
                        *y.to_bytes(33, "little", signed=True),
                    ],
                )
            )
        results = run(d, binary, *args).splitlines()
        expected = []
        for i, (row, line) in enumerate(zip(subset, results, strict=True), start):
            key, status, gas, *digits = map(int, line.split())
            count = 2 if row[0] == 50 and status == 0 else 1
            if key != i or len(digits) not in ((1,) if status else (0, 65 * count)):
                raise ValueError((row, line))
            values = [
                str(int.from_bytes(bytes(digits[j : j + 65]), "little", signed=True))
                for j in range(0, len(digits), 65)
            ] or ["NaN"] * count
            if lean[i] != f"{i} {status} {gas} " + " ".join(values):
                raise ValueError((row, line, lean[i]))
            expected.append((-14 if status == 14 else status, gas, status == 0, values))
        if native:
            for v in (16, 17):
                inputs = "".join(wire(row, v) for row in subset).encode()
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
        raise ValueError("extra arithmetic output")
    print("PASS signed integer operations rows", len(rows))
    if native:
        print(
            "PASS signed integer operations native calls per client",
            len(rows) * 2,
        )
