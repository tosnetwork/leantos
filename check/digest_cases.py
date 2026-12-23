"""Public deterministic samples for CP0 seed transitions and SHA-2 interfaces."""

import base64
import hashlib
import json

from cells.cases import bag
from config_cases import NULL, c7, root
from dict_read_cases import node
from param_cases import integer
from read_cases import stack
from slice_replay import replay
from store_cases import builder, digest

VALUES = (0, 1, 255, 2**256 - 1, -1, -255)
DATA = (b"", b"abc", bytes(range(127)))


def bits(b):
    return "".join(f"{v:08b}" for v in b)


def sample(x):
    if x < 3:
        return bits(DATA[x])
    return "101"


def sl(raw):
    return stack((raw, 0), 0)[0]


def request(row, v):
    k, s, x, t, g = row
    if k < 4:
        raw = bytes([248, (16, 17, 20, 21)[k], 248, 38])
        data = [] if k == 0 else [integer(VALUES[x])]
    elif k < 9:
        raw = bytes([249, (0, 1, 2, 3, 22)[k - 4]])
        data = [sl(sample(x))]
        if k == 4 or k == 7:
            data = (
                [root([node(sample(x))])]
                if x < 4
                else [root([node(bits(b"a"), 1), node(bits(b"bc"))])]
            )
        if k == 8 and not t:
            raw = bytes([200, 206]) + raw
    else:
        rev = s & 1
        append = (s >> 1) & 1
        var = (s >> 2) & 1
        kind = s >> 3
        raw = bytes([249, 4 + rev + 2 * append, 255 if var else kind])
        data = [sl(bits(b"abc")), sl(bits(b"xyz")), integer(2)]
        if append:
            raw = bytes([200, 3]) + raw
            data = [integer(2), *data[:2]]
        if var:
            if append:
                raw = raw[:-3] + bytes([112 + kind]) + raw[-3:]
            else:
                data.append(integer(kind))
    if t == 1:
        data = []
    if t == 2:
        data = [NULL]
    obj = {
        "code": base64.b64encode(bag([bytes([0, 2 * len(raw)]) + raw])).decode(),
        "global_version": v,
        "stack": data,
        "gas": {"max": 800, "limit": g},
    }
    if k < 4:
        obj["c7"] = c7(0)
    return json.dumps(obj) + "\n"


def rows():
    for k in range(10):
        if k > 0:
            for t in (1, 2):
                for g in (25, 26, 33, 34, 75, 76, 83, 84, 800):
                    yield k, 0, 0, t, g
        for s in range(16) if k == 9 else (0,):
            for x in range((1, 6, 6, 6, 4, 4, 4, 5, 4, 1)[k]):
                for b in (
                    18,
                    26,
                    31,
                    34,
                    35,
                    36,
                    41,
                    44,
                    45,
                    54,
                    62,
                    67,
                    70,
                    71,
                    72,
                    76,
                    77,
                    88,
                    89,
                    90,
                    95,
                    126,
                    127,
                    130,
                    132,
                    135,
                    176,
                    227,
                    228,
                    233,
                    526,
                    531,
                    800,
                ):
                    for step in (-1, 0):
                        yield k, s, x, 0, b + step


def unique():
    return list(dict.fromkeys(rows()))


def model(index, row):
    return " ".join(map(str, [index, 2041, *row])) + "\n"


def expected(row):
    k, s, x, t, g = row
    e = (0, 2, 7)[t]
    charges = []
    if not t and (k == 8 or k == 9 and s & 2):
        charges = [18, 18]
        if s & 4:
            charges.append(18)
    charges.append(34 if k == 9 else 26)
    if not e:
        if k <= 3:
            if k >= 2 and VALUES[x] < 0:
                e = 5
            else:
                charges.extend([18, 1, 26])
        if k == 5:
            charges.append(500)
        if k == 6 and x == 3:
            e = 9
        if k == 7:
            charges.append(100)
            if x == 3:
                e = 9
            elif x == 4:
                charges.extend([1, 100, 1])
            else:
                charges.append(1 + len(DATA[x]) // 33)
        if k == 9:
            charges.extend([1, 1])
    charges.append(50 if e else 5)
    used = 0
    for c in charges:
        used += c
        if used > g:
            return 14, used, [used]
    if e:
        return e, used, [0]
    route = (0, 1, 2, 3, 4, 4, 5, 5, 4, 6)[k]
    return 0, used, [route, s & 1, (s >> 1) & 1, 32 if s < 8 else 64]


def observation(row, status, gas, values):
    if (status, gas, values) != expected(row):
        raise ValueError(("digest API", row, status, gas, values, expected(row)))
    if status:
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    _, _, x, _, _ = row
    route, rev, append, size = values
    seed = (1).to_bytes(32, "big")

    def number(data):
        return int.from_bytes(data, "big")

    if route < 2:
        block = hashlib.sha512(seed).digest()
        y = number(block[32:])
        out = [
            str(y if route == 0 else (VALUES[x] * y) // 2**256),
            str(number(block[:32])),
        ]
    elif route == 2:
        out = [str(VALUES[x])]
    elif route == 3:
        out = [
            str(number(hashlib.sha256(seed + VALUES[x].to_bytes(32, "big")).digest()))
        ]
    elif route == 4:
        out = [str(number(digest(sample(x), [])))]
    elif route == 5:
        out = [str(number(hashlib.sha256(b"abc" if x == 4 else DATA[x]).digest()))]
    else:
        raw = b"xyzabc" if rev else b"abcxyz"
        h = (hashlib.sha256 if size == 32 else hashlib.sha512)(raw).digest()
        if append:
            out = [builder(size * 8, 0, digest(bits(h), []))]
        elif size == 32:
            out = [str(number(h))]
        else:
            out = [f"({number(h[:32])} {number(h[32:])})"]
    return 0, gas, True, out


def digests(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=unique(),
        count=3298,
        model=model,
        observation=observation,
        request=request,
        oracle_name="Digests",
        name="digest API",
        plural="digest API rows",
    )
