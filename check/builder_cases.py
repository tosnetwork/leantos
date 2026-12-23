"""NEWC, STSLICE, ENDC, BTOS, builder observations and space checks."""

import base64
import hashlib
import json
from functools import cache

from cells.cases import bag
from read_cases import cell
from slice_replay import replay

NEW, END, STORE, BTOS = 0xC8, 0xC9, 0xCE, 0x50
FIXED = (0x38, 0x3C)
QUERY = (*range(0x30, 0x34), *range(0x35, 0x38))
CHECKS = tuple(range(0x38, 0x40))
# Include the edges of setup, abbreviated fields, exception and allocation.
GAS = (
    0,
    17,
    18,
    22,
    23,
    25,
    26,
    33,
    34,
    35,
    36,
    53,
    54,
    58,
    59,
    61,
    62,
    66,
    67,
    68,
    69,
    70,
    74,
    75,
    76,
    79,
    80,
    84,
    85,
    86,
    87,
    88,
    92,
    93,
    103,
    104,
    111,
    112,
    119,
    120,
    129,
    130,
    553,
    554,
    558,
    559,
    1000,
)


def arguments(k):
    if k in FIXED:
        return [(4, 0), (259, 0), (260, 0)]
    if k in CHECKS:
        return [
            (x, y)
            for x in ((1, 2, 3, 4, 1026, 1027) if k & 1 else [0])
            for y in ((1, 2, 3, 4, 7, 8, 10, 11) if k & 2 else [0])
        ]
    return [(0, 0)]


def rows():
    for g in GAS:
        yield NEW, g, 0, 0, 0, 0, 0
        for tag in (0, 1, 4, 5):
            yield STORE, g, tag, 0, 0, 0, 0
        for b, r, n, m in [
            (0, 0, 0, 0),
            (1022, 3, 1, 1),
            (1023, 0, 1, 0),
            (0, 4, 0, 1),
        ]:
            yield STORE, g, 3, b, r, n, m
    for b in (0, 1, 7, 8, 255, 256, 511, 512, 1022, 1023):
        for r in range(5):
            yield STORE, 1000, 2, b, r, 0, 0
            for n in (0, 1, 1023 - b, 1024 - b):
                for m in (0, 1, 4 - r, 5 - r):
                    if n <= 1023 and m <= 4:
                        yield STORE, 1000, 3, b, r, n, m
    for k in (END, BTOS, *QUERY, *CHECKS):
        for g in GAS:
            for tag in (0, 1, 2):
                for x, y in arguments(k):
                    yield k, g, tag, 1023 if tag == 2 else 0, 4 if tag == 2 else 0, x, y
                if k in CHECKS and k not in FIXED and tag == 0:
                    yield k, g, 0, 0, 0, 0, 0
        if k in FIXED:
            for n in range(1, 257):
                for free in (n - 1, n, n + 1):
                    yield k, 1000, 2, 1023 - free, 4, n + 3, 0
        elif k in CHECKS:
            if k & 1:
                for n in range(1024):
                    for free in (n - 1, n):
                        if free >= 0:
                            yield k, 1000, 2, 1023 - free, 3, n + 3, 4 if k & 2 else 0
            if k & 2:
                for r in range(5):
                    for req in range(8):
                        yield k, 1000, 2, 1019, r, 7 if k & 1 else 0, req + 3
        else:
            for n in (0, 1, 7, 8, 9, 255, 256, 257, 511, 512, 1022, 1023):
                for r in range(5):
                    yield k, 1000, 2, n, r, 0, 0


@cache
def source(n, r, extra=False):
    bits = (("01" if extra else "10") * 512)[:n]
    head, kids = cell((bits, r))
    if extra:
        kids = [bytes([0, 2, 0xB0 + i]) for i in range(r)]
    raw = bag([head + bytes(range(1, r + 1)), *kids])
    return {"type": "slice", "boc": base64.b64encode(raw).decode()}


def request(row, v):
    k, g, tag, n, r, x, y = row
    code = bytearray()
    stack = []
    if k in CHECKS and k not in FIXED:
        for word in (x, y):
            if word:
                stack.append(
                    {"type": "null"}
                    if word == 1
                    else {"type": "int", "value": str(word - 3)}
                )
    if tag in (2, 3):
        if tag == 3:
            stack.append(source(x, y, True))
        stack.append(source(n, r))
        code.extend([NEW, STORE])
        if k in CHECKS and k not in FIXED:
            code.append(0x59 if k & 3 == 3 else 1)
    if tag == 1:
        stack.insert(0, {"type": "null"})
    if tag in (4, 5):
        if tag == 5:
            stack.append({"type": "null"})
        code.append(NEW)
    if k != STORE or tag != 2:
        if k < NEW:
            code.append(0xCF)
        code.append(k)
        if k in FIXED and x != 260:
            code.append(x - 4)
    encoded = bag([bytes([0, 2 * len(code)]) + code])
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


def model(i, row):
    return " ".join(map(str, [i, 2011, *row])) + "\n"


def observation(row, status, gas, values):
    if status:
        if values != [gas if status == 14 else 0]:
            raise ValueError("builder exception")
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    k, _, tag, n, r, x, y = row
    if k not in (NEW, END, STORE, BTOS):
        return 0, gas, True, list(map(str, values))
    a, b = (x, y) if tag == 3 else (0, 0)
    if values != [n + a, r + b] or n + a > 1023 or r + b > 4:
        raise ValueError("builder extent")
    bits = ("10" * 512)[:n] + ("01" * 512)[:a]
    head, _ = cell((bits, r + b))
    kids = [
        bytes([0, 2, base + i])
        for base, count in ((0xA0, r), (0xB0, b))
        for i in range(count)
    ]
    raw = head + bytes(2 * (r + b)) + b"".join(hashlib.sha256(c).digest() for c in kids)
    digest = hashlib.sha256(raw).hexdigest().upper()
    if k == END:
        result = "cell:" + digest
    elif k == BTOS:
        result = f"slice:{digest}:0-{n}:0-{r}"
    else:
        result = f"builder:{n + a}:{r + b}:{digest}"
    return 0, gas, True, [result]


def builders(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(dict.fromkeys(rows())),
        count=31337,
        model=model,
        observation=observation,
        request=request,
        oracle_name="Builder",
        name="builder",
        plural="builder rows",
    )
