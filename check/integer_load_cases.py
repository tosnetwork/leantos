"""Integer loads, little-endian words and zero-filled preloads on ordinary slices."""

import base64
import json

from begins_cases import digest
from slice_cases import bag, item
from slice_replay import replay


def vectors():
    for k in (0xD2, 0xD3, *range(24), *range(80, 96)):
        dyn = k < 8
        fixed = k in (0xD2, 0xD3) or 8 <= k < 16
        pad = 16 <= k < 24
        widths = (
            range(258 - k % 2)
            if dyn
            else range(1, 257)
            if fixed
            else [(k - 15) * 32 if pad else 64 if k & 2 else 32]
        )
        for x in widths:
            t = x + 3 if dyn or fixed else 0
            for n in (max(0, x - 1), x, x + 3):
                bits = ("1010101100111010" * 65)[:n]
                yield k, 1000, (bits, x % 5), t
            if x in (
                0,
                1,
                7,
                8,
                9,
                15,
                16,
                24,
                31,
                32,
                33,
                63,
                64,
                65,
                127,
                128,
                129,
                255,
                256,
                257,
            ) or k in range(16, 24):
                for pattern in (
                    "0" * x,
                    "1" * x,
                    "0" + "1" * (x - 1),
                    "1" + "0" * (x - 1),
                    ("0010101110100000" * 17)[:x],
                ):
                    yield k, 1000, (pattern, 4), t
                if pad:
                    for n in range(x + 1):
                        yield k, 1000, (("11000010" * 32)[:n], n % 5), t
        for g in (0, 25, 26, 30, 31, 33, 34, 38, 39, 75, 76, 83, 84, 1000):
            for a in (None, False, ("", 0), ("101", 3), ("01" * 129, 2)):
                for t in (
                    [0, 1, 2, 3, 4, 259, 260, 261]
                    if dyn and a is not None
                    else [0]
                    if dyn
                    else [4, 260]
                    if fixed
                    else [0]
                ):
                    yield k, g, a, t


def rows():
    return dict.fromkeys(vectors())


def request(row, v):
    k, g, a, t = row
    code = bytes([k]) if k in (0xD2, 0xD3) else bytes([0xD7, k])
    if (k in (0xD2, 0xD3) or 8 <= k < 16) and t != 260:
        code += bytes([t - 4])
    stack = [item(a)] if a is not None else []
    if k < 8 and t:
        stack.append(
            {"type": "null"} if t == 1 else {"type": "int", "value": str(t - 3)}
        )
    return (
        json.dumps(
            {
                "global_version": v,
                "code": base64.b64encode(
                    bag([bytes([0, len(code) * 2]) + code])
                ).decode(),
                "gas": {"limit": g, "max": g},
                "stack": stack,
            }
        )
        + "\n"
    )


def model(i, row):
    k, g, a, t = row
    tag = 0 if a is None else 1 if a is False else 2
    bits, r = a or ("", 0)
    return " ".join(map(str, [i, 2008, k, g, tag, r, t, len(bits), *bits])) + "\n"


def observation(row, status, gas, values):
    if status:
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    k, _, a, _ = row
    bits, r = a
    pad = 16 <= k < 24
    little = 80 <= k < 96
    quiet = bool(k & 8) if little else k < 16 and bool(k & 4)
    pre = bool(k & 4) if little else k < 16 and bool(k & 2)
    flag = values[-1:] if quiet else []
    if quiet and flag not in ([0], [-1]):
        raise ValueError((row, values))
    result = []

    def take_slice():
        nonlocal values
        lo, hi, start, end, *values = values
        if not (0 <= lo <= hi == len(bits) and start == 0 and end == r):
            raise ValueError((row, values))
        result.append(f"slice:{digest(bits, r)}:{lo}-{hi}:{start}-{end}")

    if pad:
        take_slice()
    if flag != [0]:
        data, values = values[:33], values[33:]
        if len(data) != 33:
            raise ValueError((row, data))
        result.append(str(int.from_bytes(bytes(data), "big", signed=True)))
    if not pre and not pad:
        take_slice()
    if values != flag:
        raise ValueError((row, values))
    return 0, gas, True, result + list(map(str, flag))


def integers(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(rows()),
        count=23574,
        model=model,
        observation=observation,
        request=request,
        oracle_name="Numbers",
        name="integer load",
        plural="integer loads",
    )
