"""C7 slice comparisons over ordinary, independently encoded cells."""

import base64
import itertools
import json
import os
import subprocess
from pathlib import Path

from cells.cases import bag
from compare import run

OPS = (*range(6), *range(8, 20))


def samples():
    for n in range(5):
        for bits in itertools.product("01", repeat=n):
            yield "".join(bits), 0
    for size in (7, 8, 9, 257, 1023):
        for bit in ("0", "1"):
            yield bit * size, 0
            yield bit * (size - 1) + str(1 - int(bit)), 0
    for refs in range(1, 5):
        yield "", refs
        yield "01", refs


def cases():
    values = list(samples())
    for op in OPS:
        binary = 4 <= op < 16
        for a, b in itertools.product(values if binary else [None], values):
            yield op, 1000, a, b
        for g in (25, 26, 30, 31, 75, 76, 1000):
            for a, b in [(None, None), (None, False), (None, ("1", 0))]:
                if not binary and b and g == 1000:
                    continue
                yield op, g, a, b
            if binary:
                for a, b in [
                    (False, False),
                    (False, ("", 0)),
                    (("1", 0), False),
                    (("", 1), ("1", 2)),
                ]:
                    yield op, g, a, b


def item(sample):
    if sample is False:
        return {"type": "null"}
    bits, refs = sample
    n = len(bits)
    padded = bits if n % 8 == 0 else bits + "1" + "0" * (7 - n % 8)
    body = bytes(int(padded[i : i + 8], 2) for i in range(0, len(padded), 8))
    record = bytes([refs, n // 8 + len(body)]) + body + bytes([1]) * refs
    raw = bag([record] + ([bytes([0, 0])] if refs else []))
    return {"type": "slice", "boc": base64.b64encode(raw).decode()}


def wire(row, v):
    op, g, a, b = row
    return (
        json.dumps(
            {
                "code": base64.b64encode(bag([bytes([0, 4, 199, op])])).decode(),
                "gas": {"limit": g, "max": g},
                "global_version": v,
                "stack": [item(x) for x in (a, b) if x is not None],
            }
        )
        + "\n"
    )


def model_line(i, row):
    op, g, a, b = row

    def tag(x):
        return 0 if x is None else 1 if x is False else 2

    x, y = (a or ("", 0))[0], (b or ("", 0))[0]
    return (
        " ".join(
            map(
                str,
                [
                    i,
                    2002,
                    op,
                    g,
                    tag(a),
                    tag(b),
                    b[1] if b else 0,
                    len(x),
                    *x,
                    len(y),
                    *y,
                ],
            )
        )
        + "\n"
    )


def capacities():
    # Only the combined check caps its reference argument at four.
    for k in (1, 2, 3, 5, 6, 7, 9, 10, 11):
        count = 0 if k >= 9 else 2 if k % 4 == 3 else 1
        for b, r in itertools.product((0, 1, 8, 1023), range(5)):
            for x in (1, 2, 3, 4, 7, 8, 11, 1026, 1027) if count else (0,):
                for y in (1, 2, 3, 4, 7, 8) if count == 2 else (0,):
                    yield k, 1000, 2, b, r, x, y
        for budget in (25, 26, 30, 31, 75, 76):
            for tag in (0, 1, 2):
                for x in (0, 1, 4, 1027) if count else (0,):
                    for y in (0, 1, 4, 8) if count == 2 else (0,):
                        yield k, budget, tag, int(tag == 2), 0, x, y
            if count:
                yield k, budget, 2, 0, 0, 3, 3 if count == 2 else 0


def size_wire(row, v):
    k, budget, tag, bits, refs, x, y = row
    stack = []
    if tag:
        stack.append(item(("1" * bits, refs) if tag == 2 else False))
    for t in (x, y):
        if t:
            stack.append(
                {"type": "null"} if t == 1 else {"type": "int", "value": str(t - 3)}
            )
    return (
        json.dumps(
            {
                "code": base64.b64encode(bag([bytes([0, 4, 0xD7, 0x40 + k])])).decode(),
                "gas": {"limit": budget, "max": budget},
                "global_version": v,
                "stack": stack,
            }
        )
        + "\n"
    )


def slices(d, binary, native):
    rows = list(cases())
    if len(rows) != 35932 or len(set(rows)) != len(rows):
        raise ValueError("slice inventory")
    lines = [model_line(i, r) for i, r in enumerate(rows)]
    compare_cases(d, binary, native, rows, lines, "Slices", wire)
    print("PASS slice comparisons", len(rows))
    if native:
        print("PASS slice comparison calls per client", len(rows) * 2)
    rows = list(capacities())
    if len(rows) != 3894 or len(set(rows)) != len(rows):
        raise ValueError("capacity inventory")
    lines = [" ".join(map(str, [i, 2003, *r])) + "\n" for i, r in enumerate(rows)]
    compare_cases(d, binary, native, rows, lines, "Capacity", size_wire)
    print("PASS slice capacity", len(rows))
    if native:
        print("PASS slice capacity calls per client", len(rows) * 2)


def compare_cases(d, binary, native, rows, lines, oracle, encode):
    lean = subprocess.check_output(
        [
            "lean",
            "-DwarningAsError=true",
            "--run",
            Path(__file__).parent / f"vm/{oracle}.lean",
        ],
        input="".join(lines).encode(),
        cwd=d,
    ).splitlines()
    if len(lean) != len(rows):
        raise ValueError("slice rows")
    for start in range(0, len(rows), 64):
        chunk = rows[start : start + 64]
        output = run(
            d, binary, *"".join(lines[start : start + 64]).split()
        ).splitlines()
        expected = []
        for i, (model, actual) in enumerate(
            zip(lean[start : start + 64], output, strict=True), start
        ):
            key, status, gas, *values = map(int, model.split())
            if key != i or model != actual:
                raise ValueError((i, rows[i], model, actual))
            expected.append(
                (
                    -14 if status == 14 else status,
                    gas,
                    status == 0,
                    list(map(str, values)),
                )
            )
        if native:
            for version in (16, 17):
                data = "".join(encode(r, version) for r in chunk).encode()
                cpp, rust = (
                    [
                        json.loads(x)
                        for x in subprocess.check_output(
                            [os.environ[name], "vm"], input=data, cwd=d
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
                        raise ValueError((version, start + j, c, r, obs))
