"""CP0 configuration queries in a fixed projection of the c7 transaction tuple."""

import base64
import json
from functools import lru_cache

from cells.cases import bag
from param_cases import integer, tup
from read_cases import cell, stack
from slice_replay import replay
from store_cases import digest

OPS = (
    "f832",
    "f833",
    "f83400",
    "f83401",
    "f83402",
    "f835",
    "f836",
    "f837",
    "f838",
    "f83a",
    "f83b",
    "f83c",
    "f880",
)
DEPTH = (1, 1, 0, 0, 0, 0, 2, 4, 3, 2, 2, 3, 1)
NULL = {"type": "null"}
GID = (0, 1, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF)


def words(*xs):
    return b"".join(x.to_bytes(8, "big") for x in xs)


def sl(raw):
    return stack(("".join(f"{i:08b}" for i in raw), 0), 0)[0]


def gas(mc):
    return sl(
        bytes([209])
        + words(3, 7)
        + bytes([222])
        + words(65537 if mc else 32767, 1000000, 2000000, 1000, 4000000, 10, 100)
    )


def msg(mc):
    return sl(
        bytes([234])
        + words(23 if mc else 17, 47 if mc else 31, 999 if mc else 443)
        + bytes(4)
        + (16384 if mc else 21845).to_bytes(2, "big")
        + bytes(2)
    )


def root(records):
    return {"type": "cell", "boc": base64.b64encode(bag(records)).decode()}


def history(n):
    return tup(list(map(integer, (-1, 1 << 63, n, n * 31, n * 37))))


@lru_cache(None)
def c7(profile):
    gid = GID[profile].to_bytes(4, "big")
    cfg = root(
        [
            bytes([1, 10, 160]) + bytes.fromhex("00000013") + bytes([1]),
            bytes([0, 8]) + gid,
        ]
    )
    extra = root([cell(("10100000" + f"{19:032b}" + "00001" + f"{123:08b}", 0))[0]])
    balance = tup([integer(1000), extra])
    prior = tup(
        [
            tup([history(101), history(100)]),
            history(75),
            tup([history(100), history(0)]),
        ]
    )
    storage = sl(bytes([204]) + bytes(4) + words(17, 23, 47, 101))
    unpacked = tup(
        [storage, sl(gid), gas(True), gas(False), msg(True), msg(False), NULL]
    )
    addr = stack(("100" + "0" * 264, 0), 0)[0]
    params = [
        *map(integer, [0x076EF1EA, 0, 0, 123456, 420, 430, 1]),
        balance,
        addr,
        cfg,
        NULL,
        tup([integer(0), NULL]),
        integer(0),
        prior,
        unpacked,
        integer(0),
        NULL,
        tup([]),
    ]
    return tup([tup(params)])


def request(row, v):
    k, p, a, x, mc, g = row
    code = bytes.fromhex(OPS[k])
    data = []
    if k <= 1 or k == 12:
        data = [integer(x)]
    if 6 <= k < 12:
        data = (
            [integer(x)]
            if k in (6, 9, 10)
            else [integer(x), integer(x + 1)] + ([integer(x + 2)] if k == 7 else [])
        ) + [integer(-mc)]
    if a == 1:
        data = []
    if a == 2:
        data[-1] = NULL
    if a == 3:
        data[0] = integer(-1)
    if a == 4:
        data[0] = integer(2**63)
    if a == 5:
        data[0] = NULL
    return (
        json.dumps(
            {
                "code": base64.b64encode(
                    bag([bytes([0, 2 * len(code)]) + code])
                ).decode(),
                "global_version": v,
                "gas": {"max": 250, "limit": g},
                "c7": c7(p),
                "stack": data,
            }
        )
        + "\n"
    )


def rows():
    for k in range(13):
        for mc in (0, 1) if 6 <= k < 12 else (0,):
            for p in range(5) if k in (0, 1, 5) else (0,):
                for a in range(6 if DEPTH[k] else 1):
                    for g in (
                        0,
                        25,
                        26,
                        30,
                        31,
                        33,
                        34,
                        38,
                        39,
                        75,
                        76,
                        83,
                        84,
                        125,
                        126,
                        130,
                        131,
                        175,
                        176,
                        250,
                    ):
                        yield k, p, a, 19, mc, g
                if DEPTH[k]:
                    for x in (0, 1, 2, 3, 4, 7, 8, 18, 19, 20, 255, 4096, 65533):
                        yield k, p, 0, x, mc, 250


def unique():
    return list({request(r, 16): r for r in rows()}.values())


def model(i, row):
    return " ".join(map(str, [i, 2035, *row])) + "\n"


def expected(row):
    k, p, a, x, mc, g = row
    cost = 34 if k in (2, 3, 4) else 26
    code = 0
    load = 0
    kind = 0
    value = 0
    if a == 1:
        code = 2
    elif a in (2, 5):
        code = 7
    elif a in (3, 4) and k > 1 and (k != 9 or a != 4):
        code = 5
    elif k in (0, 1, 12):
        key = -1 if a == 3 else 1 << 63 if a == 4 else x
        load = 100 if key < 2**31 else 0
        if key == 19:
            if k == 12:
                value = 123
            else:
                kind = 3 - k
                value = GID[p]
        elif k == 1:
            kind = 1
    elif k < 5:
        kind, value = 4, k - 2
    elif k == 5:
        kind, value = 5, GID[p]
    elif k in (6, 10):
        units = x if k == 10 else max(0, x - 3)
        value = (7 if k == 6 else 0) - (-(units * (65537 if mc else 32767)) // 65536)
    elif k == 7:
        per_bit, per_cell = (47, 101) if mc else (17, 23)
        value = -(-((x * per_cell + (x + 1) * per_bit) * (x + 2)) // 65536)
    elif k in (8, 11):
        lump, bit, unit = (23, 47, 999) if mc else (17, 31, 443)
        value = (lump if k == 8 else 0) - (-(x * unit + (x + 1) * bit) // 65536)
    elif k == 9:
        value = ((1 << 63 if a == 4 else x) << 16) // (65536 - (16384 if mc else 21845))
    used = 0
    for item in (cost, load, 50 if code else 5):
        used += item
        if g < used:
            return 14, used, [used]
    return code, used, [0] if code else [kind, value]


def observation(row, status, gas, values):
    if (status, gas, values) != expected(row):
        raise ValueError(("configuration", row, status, gas, values, expected(row)))
    if status:
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    kind, value = values
    if kind == 1:
        out = ["null"]
    elif kind in (2, 3):
        out = ["cell:" + digest(f"{value:032b}", []).hex().upper()]
        if kind == 3:
            out.append("-1")
    elif kind == 4:

        def render(item):
            if item["type"] == "tuple":
                return "(" + " ".join(map(render, item["items"])) + ")"
            return item["value"]

        out = [render(c7(0)["items"][0]["items"][13]["items"][value])]
    else:
        out = [str(value - (2**32 if kind == 5 and value >= 2**31 else 0))]
    return 0, gas, True, out


def config_queries(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=unique(),
        count=2736,
        model=model,
        observation=observation,
        request=request,
        oracle_name="ConfigQuery",
        name="configuration",
        plural="configuration rows",
    )
