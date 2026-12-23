"""GETGLOB and SETGLOB. The suffix exposes the full c7 tuple."""

import base64
import json

from cells.cases import bag
from slice_replay import replay


def integer(x):
    return {"type": "int", "value": str(x)}


def request(row, version):
    k, i, n, s, g = row
    code = bytes([0xF8, (0x60 if k >= 2 else 0x40) + (i if k % 2 else 0), 0xED, 0x47])
    stack = [] if k < 2 else [integer(999) if s != 1 else {"type": "null"}]
    if not k % 2:
        stack.append(
            {"type": "null"}
            if s == 2
            else integer(-1 if s == 3 else 255 if s == 4 else i)
        )
    if s == 5:
        stack = []
    if s == 6:
        stack = [{"type": "null"}]
    return (
        json.dumps(
            {
                "stack": stack,
                "global_version": version,
                "code": base64.b64encode(
                    bag([bytes([0, 2 * len(code)]) + code])
                ).decode(),
                "gas": {"max": 1000, "limit": g},
                "c7": {"type": "tuple", "items": [integer(x + 1) for x in range(n)]},
            }
        )
        + "\n"
    )


def shapes():
    for k in range(4):
        for i in range(1, 32) if k % 2 else range(255):
            for n in sorted({0, i, i + 1, 255}):
                for s in range(2 if k >= 2 else 1):
                    yield k, i, n, s
        for s in (
            ([] if k == 1 else [5]) if k % 2 else [2, 3, 4, 5] + ([6] if k == 2 else [])
        ):
            yield k, 1, 2, s


def rows():
    for k, i, n, s in shapes():
        limits = {1000}
        if s >= 2:
            limits.update([0, 25, 26, 75, 76])
        elif i in (0, 1, 2, 7, 15, 31, 32, 127, 254):
            extra = 0 if k < 2 or (s == 1 and i >= n) else max(n, i + 1)
            limits.update(
                [
                    0,
                    25,
                    26,
                    26 + extra - 1,
                    26 + extra,
                    51 + extra,
                    52 + extra,
                    56 + extra,
                    57 + extra,
                ]
            )
        for g in sorted(limits):
            yield k, i, n, s, g


def model(i, row):
    return " ".join(map(str, [i, 2031, *row])) + "\n"


def expected(row):
    k, i, n, s, g = row
    used = 0

    def charge(amount):
        nonlocal used
        used += amount
        if used > g:
            raise OverflowError

    try:
        charge(26)
        if s >= 2:
            charge(50)
            return (2 if s >= 5 else 7 if s == 2 else 5), used, [0]
        xs = list(range(1, n + 1))
        stack = []
        if k < 2:
            stack.append(xs[i] if i < n else 0)
        elif i < n or s == 0:
            if i >= n:
                xs.extend([0] * (i + 1 - n))
            xs[i] = 0 if s == 1 else 999
            charge(len(xs))
        charge(26)
        charge(5)
        return 0, used, [*stack, len(xs), *xs]
    except OverflowError:
        return -14, used, [used]


def scalar(x):
    return str(x) if x else "null"


def observation(row, status, gas, values):
    code = -14 if status == 14 else status
    if status < 0 or (code, gas, values) != expected(row):
        raise ValueError(("global register", row, status, gas, values))
    if code:
        return code, gas, False, list(map(str, values))
    off = int(row[0] < 2)
    stack = [scalar(values[0])] if off else []
    return (
        code,
        gas,
        True,
        [*stack, "(" + " ".join(map(scalar, values[off + 1 :])) + ")"],
    )


def global_regs(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(rows()),
        count=4779,
        model=model,
        observation=observation,
        request=request,
        oracle_name="GlobalReg",
        name="global register",
        plural="global register rows",
    )
