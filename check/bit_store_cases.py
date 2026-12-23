"""Repeated bits and inline references or slices in ordinary builders."""

import base64
import json

from builder_cases import NEW, STORE, source
from cells.cases import bag
from read_cases import cell
from slice_replay import replay, reproduce
from store_cases import builder, digest, leaves
from window_cases import TREE, VM

ZERO, ONE, SAME = 0x40, 0x41, 0x42
REF, PAIR, SLICE = 0x20, 0x21, 0x80
FILL = (ZERO, ONE, SAME)


def number(t):
    return {"type": "int", "value": str(t - 2)} if t else {"type": "null"}


def request(row, v):
    k, g, tag, n, r, x, y, z, raw = row
    prefix = bytearray()
    stack = []
    if tag and k in FILL:
        stack.append(number(x))
        if k == SAME:
            stack.append(number(y))
    if tag == 2:
        stack.append(source(n, r))
        prefix.extend([NEW, STORE])
    elif tag == 1:
        stack.append({"type": "null"})
    if tag in (1, 2) and k in FILL:
        prefix.append(0x59 if k == SAME else 1)
    code = "".join(f"{b:08b}" for b in prefix)
    if k == SLICE:
        # x holds the three-bit word count. The sentinel 2**width
        # denotes a truncated literal (only the 14-bit header for x == 0).
        width = 8 * x + 2
        code += f"{0x19F:09b}{y:02b}{x:03b}"
        code += "0" * (width - 8) if raw == 1 << width else f"{raw:0{width}b}"
    else:
        code += f"11001111{k:08b}"
    head, _ = cell((code, z))
    encoded = bag(
        [head + bytes(range(1, z + 1)), *(bytes([0, 2, 0xB0 + i]) for i in range(z))]
    )
    return (
        json.dumps(
            {
                "code": base64.b64encode(encoded).decode(),
                "stack": stack,
                "gas": {"limit": g, "max": g},
                "global_version": v,
            }
        )
        + "\n"
    )


def rows():
    for k in FILL:
        for n in range(1024):
            for b in [2, 3] if k == SAME else [0]:
                for used in sorted({0, 1023 - n, min(1023, 1024 - n)}):
                    yield k, 1000, 2, used, n % 5, n + 2, b, 0, 0
        for tag in range(4):
            for x in [0, 1, 2, 3, 1025, 1026] if tag else [0]:
                for y in range(5) if tag and k == SAME else [0]:
                    yield k, 1000, tag, 0, 0, x, y, 0, 0
    for k in [REF, PAIR]:
        for z in range(k - REF + 2):
            for tag in range(3):
                for n in [0, 7, 1023] if tag == 2 else [0]:
                    for r in range(5) if tag == 2 else [0]:
                        yield k, 1000, tag, n, r, 0, 0, z, 0
    for x in range(8):
        width = 8 * x + 2
        for y in range(4):
            for z in range(y + 1):
                for tag in range(3):
                    for raw in [0, 1, 1 << width]:
                        yield SLICE, 1000, tag, 0, 0, x, y, z, raw
            for size in range(width):
                for pattern in sorted(
                    {0, (1 << size) - 1, int(("10" * 30)[:size] or "0", 2)}
                ):
                    raw = (2 * pattern + 1) << (width - size - 1)
                    for n in sorted({0, 1023 - size, min(1023, 1024 - size)}):
                        for r in sorted({0, 4 - y, min(4, 5 - y)}):
                            yield SLICE, 1000, 2, n, r, x, y, y, raw
    for k in (ZERO, ONE):
        for x in (1, 1026):
            for g in (0, 17, 18, 43, 44, 93, 94):
                yield k, g, 1, 0, 0, x, 0, 0, 0
    for k, x, y, z, raw in [
        (ZERO, 3, 0, 0, 0),
        (ONE, 3, 0, 0, 0),
        (SAME, 3, 3, 0, 0),
        (SAME, 3, 4, 0, 0),
        (REF, 0, 0, 1, 0),
        (PAIR, 0, 0, 2, 0),
        (PAIR, 0, 0, 1, 0),
        (SLICE, 0, 1, 1, 3),
        (SLICE, 0, 0, 0, 4),
        (SLICE, 7, 3, 2, 1),
    ]:
        for tag, n, r in [(0, 0, 0), (1, 0, 0), (2, 0, 0), (2, 1023, 4)]:
            steps = [18, 36] if tag == 2 else []
            if tag and k in FILL:
                steps.append(54 if tag == 2 else 18)
            paid = (steps[-1] if steps else 0) + (24 if k == SLICE else 26)
            for g in sorted(
                {
                    0,
                    *(
                        a - j
                        for a in [*steps, paid, paid + 5, paid + 50]
                        for j in (0, 1)
                    ),
                }
            ):
                if tag == 0 and k in FILL:
                    yield k, g, tag, n, r, 0, 0, z, raw
                else:
                    yield k, g, tag, n, r, x, y, z, raw


def model(i, row):
    *args, raw = row
    return " ".join(map(str, [i, 2014, *args, raw % (1 << 32), raw >> 32])) + "\n"


def observation(row, status, gas, values):
    if status:
        if values != [gas if status == 14 else 0]:
            raise ValueError("bit store exception")
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    _, _, tag, n, r, _, _, z, _ = row
    refs, *payload = values
    if (
        tag != 2
        or refs != z
        or r + refs > 4
        or n + len(payload) > 1023
        or not set(payload) <= {0, 1}
    ):
        raise ValueError("bit store bounds")
    bits = ("10" * 512)[:n] + "".join(map(str, payload))
    out = builder(
        len(bits), r + refs, digest(bits, leaves(0xA0, r) + leaves(0xB0, refs))
    )
    return 0, gas, True, [out]


def discrepancy(row):
    k, g, tag, _, _, x, *_ = row
    return k in (ZERO, ONE) and tag == 1 and (x == 1 or x > 1025) and g >= 94


def check_gap(v, row, c, r, expected):
    if (
        not discrepancy(row)
        or expected != (5, 94, False, ["0"])
        or (c["exit_code"], c["gas_used"], c["committed"], c["stack"]) != expected
        or r != {**c, "exit_code": 7}
    ):
        raise ValueError((v, row, c, r, expected))


def bit_stores(d, binary, native):
    all_rows = list(dict.fromkeys(rows()))
    known = [row for row in all_rows if discrepancy(row)]
    matched = [row for row in all_rows if not discrepancy(row)]
    args = {
        "model": model,
        "request": request,
        "observation": observation,
        "oracle_name": "BitStore",
    }
    replay(
        d,
        binary,
        native,
        cases=matched,
        count=36455,
        name="bit store",
        plural="bit store rows",
        **args,
    )
    expected = replay(
        d,
        binary,
        False,
        cases=known,
        count=8,
        name="fill errors",
        plural="fill priority model rows",
        **args,
    )
    if native:
        reproduce(d, all_rows, known, expected, request, check_gap)
        print(
            "OPEN STZEROES STONES discrepancies 16 operand priority v16 v17", TREE, VM
        )
