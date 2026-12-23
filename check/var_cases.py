"""FA00..FA07 variable-length integers for both length widths."""

import base64
import json

from arithmetic_cases import LIMIT
from begins_cases import digest as slice_digest
from builder_cases import NEW, STORE, source
from slice_cases import bag, item
from slice_replay import replay
from store_cases import builder, digest, leaves


def loads(k, width):
    for size in range(1 << width):
        prefix = f"{size:0{width}b}"
        n = size * 8
        for pattern in ["0", "1", "10000000", "01011100", "00110111"]:
            data = (pattern * n)[:n]
            for extra in ("", "101"):
                yield k, 1000, 2, size % 5, prefix + data + extra, 0
        for end in range(n):
            yield k, 1000, 2, size % 5, prefix + "1" * end, 0
    for i in range(width):
        yield k, 1000, 2, 4, "1" * i, 0
    for tag, bits in [(0, ""), (1, ""), (2, "1" * width), (2, "0" * width)]:
        for g in (0, 25, 26, 30, 31, 32, 33, 34, 35, 75, 76, 1000):
            yield k, g, tag, 0, bits, 0


def stores(k, width):
    signed = k & 1
    for size in range(1, 1 << width):
        limit = 1 << (size * 8 - signed)
        for x in (-limit - 1, -limit, -limit + 1, limit - 1, limit, limit + 1):
            for n in (0, 7, 1023 - width - 8 * size, 1024 - width - 8 * size):
                yield k, 1000, 2, size % 5, n, x
    for x in (0, 1, -1, -LIMIT, LIMIT - 1, 0x1234ABCD, -0x8877665544332211):
        for n in (0, 3, 1023 - width, 1024 - width, 1023):
            yield k, 1000, 2, 4, n, x
    for tag, n, x in [
        (0, 0, 0),
        (1, 0, 0),
        (2, 0, 0),
        (2, 1023, 0),
        (2, 1023, LIMIT - 1),
        (3, 0, 0),
        (4, 0, 0),
        (5, 0, 0),
        (5, 1023, 0),
    ]:
        for g in (
            0,
            17,
            18,
            25,
            26,
            30,
            31,
            33,
            34,
            35,
            36,
            43,
            44,
            53,
            54,
            61,
            62,
            67,
            68,
            75,
            76,
            79,
            80,
            84,
            85,
            86,
            87,
            88,
            89,
            129,
            130,
            1000,
        ):
            yield k, g, tag, 0, n, x


def rows():
    return list(
        dict.fromkeys(
            r for k in range(8) for r in (stores if k & 2 else loads)(k, 4 + (k >> 2))
        )
    )


def request(row, v):
    k, g, tag, r, data, x = row
    code = bytearray()
    null = {"type": "null"}
    if tag < 2:
        stack = [null] * tag
    elif k & 2:
        stack = []
        if tag != 5:
            stack.append(null if tag == 3 else {"type": "int", "value": str(x)})
        stack.append(null if tag == 4 else source(data, r))
        if tag != 4:
            code.extend([NEW, STORE])
        if tag == 5:
            code.extend([0x83, 0xFF])
        else:
            code.append(1)
    else:
        stack = [item((data, r))]
    code.extend([0xFA, k])
    return (
        json.dumps(
            {
                "code": base64.b64encode(
                    bag([bytes([0, 2 * len(code)]) + code])
                ).decode(),
                "stack": stack,
                "gas": {"limit": g, "max": g},
                "global_version": v,
            }
        )
        + "\n"
    )


def model(i, row):
    k, g, tag, r, data, x = row
    if k & 2:
        n = data
        values = x.to_bytes(33, "little", signed=True)
    else:
        n = len(data)
        values = data
    return " ".join(map(str, [i, 2024, k, g, tag, n, r, *values])) + "\n"


def charge(row):
    """Check the native program's first unpaid step, including its setup."""
    k, budget, tag, _, data, x = row
    w = 4 + (k >> 2)
    setup = []
    if k & 2:
        if tag >= 2:
            if tag != 4:
                setup += [18, 18]  # NEWC, STSLICE
            setup.append(26 if tag == 5 else 18)  # PUSHNAN or SWAP
        if tag < 2:
            fault = 2
        elif tag in (3, 4):
            fault = 7
        elif tag == 5 or (x < 0 and not k & 1):
            fault = 5
        else:
            width = (x if x >= 0 else ~x).bit_length() + int(bool(k & 1 and x))
            size = (width + 7) // 8
            fault = 5 if size >= 1 << w else 8 if data + w + 8 * size > 1023 else 0
    elif tag < 2:
        fault = 7 if tag else 2
    else:
        fault = 9 if len(data) < w or len(data) < w + 8 * int(data[:w], 2) else 0
    gas = 0
    for price in [*setup, 26, 50 if fault else 5]:
        gas += price
        if gas > budget:
            return 14, gas
    return fault, gas


def observation(row, status, gas, values):
    k, _, _, r, data, x = row
    if (status, gas) != charge(row):
        raise ValueError("variable integer status or gas")
    if status:
        if values != [gas if status == 14 else 0]:
            raise ValueError("variable integer fault")
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    w = 4 + (k >> 2)
    if k & 2:
        if not set(values) <= {0, 1} or len(values) < w or data + len(values) > 1023:
            raise ValueError("variable store bits")
        bits = "".join(map(str, values))
        size = int(bits[:w], 2)
        if len(bits) != w + 8 * size:
            raise ValueError("variable store extent")
        signed = bool(k & 1)
        raw = int(bits[w:] or "0", 2)
        if signed and size and bits[w] == "1":
            raw -= 1 << (size * 8)
        if raw != x or (
            size
            and (
                (-(1 << (8 * (size - 1))) <= 2 * x < 1 << (8 * (size - 1)))
                if signed
                else (0 <= x < 1 << (8 * (size - 1)))
            )
        ):
            raise ValueError("variable store minimal representation")
        bits = ("10" * 512)[:data] + bits
        result = [builder(len(bits), r, digest(bits, leaves(0xA0, r)))]
    else:
        if len(values) != 37 or len(data) < w:
            raise ValueError("variable load word")
        size = int(data[:w], 2)
        end = w + 8 * size
        if end > len(data) or values[-4:] != [end, len(data), 0, r]:
            raise ValueError("variable load cursor")
        value = int.from_bytes(bytes(values[:33]), "big", signed=True)
        raw = int(data[w:end] or "0", 2)
        if k & 1 and size and data[w] == "1":
            raw -= 1 << (8 * size)
        if value != raw:
            raise ValueError("variable load value")
        result = [str(value), f"slice:{slice_digest(data, r)}:{end}-{len(data)}:0-{r}"]
    return 0, gas, True, result


def variables(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=rows(),
        count=14488,
        model=model,
        observation=observation,
        request=request,
        oracle_name="VarInteger",
        name="variable integer",
        plural="variable integer rows",
    )
