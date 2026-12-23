"""TRY and TRYARGS with normal, exceptional and failed handler returns."""

import base64
import json

from cells.cases import bag
from slice_replay import replay


def rows():
    for k in range(257):
        count = k // 16 if k < 256 else 0
        for n in sorted({0, 3, 15, 16, 17, max(0, count - 1), count, count + 1}):
            for mode in range(9):
                yield k, n, mode, 1000
                if k in (0, 17, 19, 20, 255, 256) and n in (0, 3, 17):
                    for g in range(238):
                        yield k, n, mode, g


def push(body):
    return bytes([0x90 + len(body)]) + body


def request(row, version):
    k, n, m, g = row
    body = b"\xf2\x0b" if m in (1, 2, 4, 6) else b"\x77"
    handler = b"\xf2\x0c" if m == 2 else b"\x78"
    code = b""
    if m != 8:
        code += b"\x6d" if m == 5 else push(body)
    if m < 7:
        code += b"\x6d" if m == 6 else push(handler)
    code += b"\xf2\xff" if k == 256 else bytes([0xF3, k])
    # A final THROW must escape to the original c2 after either return.
    code += b"\xf2\x0d" if m in (3, 4) else b"\x79"
    data = bag([bytes([0, 2 * len(code)]) + code])
    return (
        json.dumps(
            {
                "stack": [{"type": "int", "value": str(100 + i)} for i in range(n)],
                "gas": {"max": g, "limit": g},
                "global_version": version,
                "code": base64.b64encode(data).decode(),
            }
        )
        + "\n"
    )


def model(i, row):
    return " ".join(map(str, [i, 2026, *row])) + "\n"


def expected_stack(k, n, m):
    params, results = divmod(k, 16) if k < 256 else (0, None)
    if n < params + max(0, m - 6):
        return 2, [0]
    if m >= 5:
        return 7, [0]
    if m == 2:
        return 12, [0]
    incoming = list(range(100, 100 + n))
    split = n - params if k < 256 else 0
    returned = incoming[split:] + [7]
    if m in (1, 4):
        returned = [0, 11, 8]
    elif results is not None and results > len(returned):
        returned = [0, 2, 8]
    if results is not None:
        if results > len(returned):
            return 2, [0]
        returned = returned[len(returned) - results :]
    if m in (3, 4):
        return 13, [0]
    return 0, incoming[:split] + returned + [9]


def observation(row, status, gas, values):
    k, n, m, g = row
    if status == 14 and gas > g and values == [gas]:
        return -14, gas, False, [str(gas)]
    if not 0 < gas <= g:
        raise ValueError("TRY gas")
    if (status, values) != expected_stack(k, n, m):
        raise ValueError("TRY exception or stack")
    return status, gas, status == 0, list(map(str, values))


def catches(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(rows()),
        count=55746,
        model=model,
        request=request,
        observation=observation,
        oracle_name="CatchFlow",
        name="catch flow",
        plural="catch flow rows",
    )
