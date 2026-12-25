"""One CP0 child invocation over short integer stacks."""

import base64
import json

from cells.cases import bag
from config_cases import NULL, c7, root
from param_cases import integer
from read_cases import stack
from restore_cases import nested_calls
from slice_replay import replay
from store_cases import digest


def request(row, v):
    k, m, r, l, t, g = row
    raw = bytes([219, 80]) if k else bytes([219, 64 + m // 256, m % 256])
    code = stack(("01110111" if t != 6 else "1111001000001101", 0), 0)[0]
    args = [integer(99), integer(10), integer(11), integer(2), code]
    if t == 2:
        args[-1] = NULL
    if t == 3:
        args[-2] = integer(4)
    if m & 256:
        args.append(integer(r))
    if m & 4:
        args.append(root([bytes([0, 2, 171])]))
    if m & 16:
        args.append(c7(0))
    if m & 8:
        args.append(integer(l))
    if m & 64:
        args.append(integer(300))
    if t == 1:
        args = []
    if k:
        args.append(integer(m))
    if t == 4:
        args = []
    if t == 5:
        args = [NULL]
    return (
        json.dumps(
            {
                "code": base64.b64encode(
                    bag([bytes([0, 2 * len(raw)]) + raw])
                ).decode(),
                "global_version": v,
                "stack": args,
                "gas": {"max": 600, "limit": g},
            }
        )
        + "\n"
    )


def rows():
    for k in range(2):
        b = 26 if k else 34
        for m in range(512):
            yield k, m, 1, 300, 0, 600
        for m in (512, 4095):
            for g in (b - 1, b, b + 49, b + 50, 600):
                yield k, m, 1, 300, 0, g
        for m in (0, 3, 8, 44, 255, 256, 259, 300, 511):
            for t in (1, 2, 3, 6):
                for g in (b - 1, b, b + 39, b + 40, b + 89, b + 90, 600):
                    yield k, m, 1, 300, t, g
            for g in (
                b - 1,
                b,
                b + 39,
                b + 40,
                b + 41,
                b + 57,
                b + 58,
                b + 62,
                b + 63,
                b + 64,
                b + 67,
                b + 68,
            ):
                yield k, m, 1, 300, 0, g
            if m & 256:
                for r in (0, 2, 3, 4, 5):
                    yield k, m, r, 300, 0, 600
            if m & 8:
                for l in (0, 1, 17, 18, 19, 22, 23, 24):
                    yield k, m, 1, l, 0, 600
        if k:
            for t in (4, 5):
                for g in (25, 26, 75, 76, 600):
                    yield k, 0, 1, 300, t, g


def unique():
    return list(rows())


def model(index, row):
    return " ".join(map(str, [index, 2040, *row])) + "\n"


def expected(row):
    k, m, r, l, t, g = row
    used = 26 if k else 34
    e = 2 if t == 4 else 7 if t == 5 else 5 if m >= 512 else 0

    def over():
        return 14, used, [used]

    if used > g:
        return over()
    if not e:
        used += 40
        if used > g:
            return over()
        e = (0, 2, 7, 5, 0, 0, 0)[t]
    if e:
        used += 50
        return over() if used > g else (e, used, [0])
    limit = min(g - used, l if m & 8 else 600)
    actual = (26 if limit < 26 else 76) if t == 6 else (18 if limit < 18 else 23)
    used += min(actual, limit + 1)
    if used > g:
        return over()
    used += 5
    if used > g:
        return over()
    values = [10, 11] + ([0] if m % 4 == 3 else []) + [7]
    result = 0
    if limit < actual:
        result, values = 14, [actual]
    elif t == 6:
        result, values = 13, [0]
    elif m & 256:
        if r > len(values):
            result, values = 3, [0]
        else:
            values = values[len(values) - r :]
    slots = int(bool(m & 4)) + 2 * int(bool(m & 32)) + 4 * int(bool(m & 8))
    return 0, used, [result, actual, slots, *values]


def observation(row, status, gas, values):
    if (status, gas, values) != expected(row):
        raise ValueError(("child VM", row, status, gas, values, expected(row)))
    if status:
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    result, actual, slots, *returned = values
    out = ["99", *map(str, returned), str(-result if result in (3, 14) else result)]
    for bit, bits in ((1, "10101011"), (2, "")):
        if slots & bit:
            out.append(
                "cell:" + digest(bits, []).hex().upper() if result in (0, 3) else "null"
            )
    if slots & 4:
        out.append(str(actual))
    return 0, gas, True, out


def child_calls(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=unique(),
        count=1894,
        model=model,
        observation=observation,
        request=request,
        oracle_name="Child",
        name="child VM",
        plural="child VM rows",
    )
    if native:
        nested_calls(d)
