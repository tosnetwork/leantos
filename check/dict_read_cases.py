"""CP0 dictionary reads and removals on empty, singleton and fork roots."""

import base64
import json
from functools import lru_cache

from cells.cases import bag
from param_cases import integer
from read_cases import cell, stack
from slice_replay import replay
from store_cases import digest

START = (10, 89, 98, 105, 116, 130, 138, 146, 154, 160, 188)
WIDTH = (6, 3, 6, 3, 12, 6, 6, 6, 6, 4, 4)
NULL = {"type": "null"}


def mode(k, i):
    if k in (1, 3):
        return i
    if k == 4:
        return i // 4
    if k >= 9:
        return (i % 2) + 1
    return i // 2


def ref(k, i):
    return k == 3 or k in (0, 2, 5, 6, 7, 8) and i % 2 == 1


def label(key, many):
    return "10111" + f"{key & 127:07b}" if many else "101000" + f"{key:08b}"


def value(key):
    return 119 + (key >> 7)


def node(bits, *links):
    return cell((bits, len(links)))[0] + bytes(links)


@lru_cache(None)
def source(n, link):
    if not n:
        return NULL
    cells = [] if n == 1 else [node("00", 1, 2)]
    for t in range(n):
        key = 42 + t * 128
        head = label(key, n == 2)
        cells.append(
            node(head, 2 * n - 1 + t) if link else node(head + f"{value(key):08b}")
        )
    if link:
        cells.extend(node(f"{119 + t:08b}") for t in range(n))
    return {"type": "cell", "boc": base64.b64encode(bag(cells)).decode()}


def request(row, v):
    k, i, n, x, t, g = row
    raw = bytes((244, START[k] + i)) + (bytes((118,)) if k >= 9 else b"")
    cells = source(n, ref(k, i))
    data = []
    if k < 5 or k >= 9:
        m = mode(k, i)
        data.append(
            stack((f"{x:08b}", 0), 0)[0]
            if m == 0
            else integer(x - 256 if m == 1 and x >= 128 else x)
        )
    data.extend([cells, integer(8)])
    if t == 1:
        data = []
    if t == 2:
        data[-1] = NULL
    if t == 3:
        data[-2] = integer(1)
    if t == 4:
        data[-1] = integer(-1)
    return (
        json.dumps(
            {
                "code": base64.b64encode(
                    bag([node("".join(f"{b:08b}" for b in raw))])
                ).decode(),
                "global_version": v,
                "stack": data,
                "gas": {"max": 1400, "limit": g},
            }
        )
        + "\n"
    )


def rows():
    for k, size in enumerate(WIDTH):
        for i in range(size):
            for t in range(1, 5):
                for g in (25, 26, 75, 76, 1400):
                    yield k, i, 0, 42, t, g
            for n in range(3):
                for x in (42,) if 5 <= k <= 8 else (0, 41, 42, 43, 169, 170, 171, 255):
                    yield k, i, n, x, 0, 1400
                    if x == 42:
                        for g in (
                            0,
                            25,
                            26,
                            30,
                            31,
                            43,
                            44,
                            48,
                            49,
                            125,
                            126,
                            130,
                            131,
                            143,
                            144,
                            148,
                            149,
                            150,
                            151,
                            225,
                            226,
                            230,
                            231,
                            243,
                            244,
                            248,
                            249,
                            250,
                            251,
                            266,
                            267,
                            271,
                            272,
                            275,
                            276,
                            325,
                            326,
                            330,
                            331,
                            375,
                            376,
                            625,
                            626,
                            630,
                            631,
                            650,
                            651,
                            655,
                            656,
                            725,
                            726,
                            730,
                            731,
                            825,
                            826,
                            830,
                            831,
                            875,
                            876,
                            880,
                            881,
                            1375,
                            1376,
                            1380,
                            1381,
                        ):
                            yield k, i, n, x, 0, g


def unique():
    return list(rows())


def model(index, row):
    return " ".join(map(str, [index, 2036, *row])) + "\n"


def keynum(m, x):
    return x - 256 if m == 1 and x >= 128 else x


def expected(row):
    k, i, n, x, t, g = row
    e = (0, 2, 7, 7, 5)[t]
    m = mode(k, i)
    remove = k in (1, 2, 7, 8)
    keys = sorted([42, 170][:n], key=lambda v: keynum(m, v))
    chosen = x if x in keys else None
    if k == 4:
        compare = lambda v: keynum(m, v) - keynum(m, x)
        if i & 2:
            chosen = next((v for v in reversed(keys) if compare(v) < (i & 1)), None)
        else:
            chosen = next((v for v in keys if compare(v) > -(i & 1)), None)
    if 5 <= k <= 8 and keys:
        chosen = keys[-1 if k % 2 == 0 else 0]
    charges = [26]
    if e:
        charges.append(50)
    else:
        charges.extend([100] * n)
        if chosen:
            if k == 4 and chosen != x:
                charges.append(100 if n == 2 and (x ^ chosen) & 128 else 25)
            if k in (7, 8):
                charges.extend([25] * n)
            if remove and n == 2:
                charges.extend([100, 500])
            if 4 <= k <= 8 and m == 0:
                charges.append(500)
        if k >= 9:
            charges.append(18)
            if chosen and i >= 2:
                charges.extend([5, 18])
        charges.append(5)
    used = 0
    for c in charges:
        used += c
        if used > g:
            return 14, used, [used]
    if e:
        return e, used, [0]
    hit = 0 if not chosen else (1 if chosen == 42 else 2)
    root = sum(1 if v == 42 else 2 for v in keys if v != chosen) if remove else 4
    val = (
        3
        if k == 3 and not hit
        else (1 + int(ref(k, i)) if hit and k not in (1, 9, 10) else 0)
    )
    key = m + 1 if hit and 4 <= k <= 8 else 0
    flag = 0 if k in (3, 9, 10) else 1 + int(bool(hit))
    route = 0 if k < 9 else (1 + int(i >= 2) if hit else k - 6)
    return 0, used, [hit, root, val, key, flag, route]


def leaf(key, fork, links):
    data = label(key, fork)
    result = f"{value(key):08b}"
    if links:
        return 1, digest(data, [(0, digest(result, []))])
    return 0, digest(data + result, [])


def observation(row, status, gas, values):
    if (status, gas, values) != expected(row):
        raise ValueError(("dictionary read", row, status, gas, values, expected(row)))
    if status:
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    k, i, n, x, _, _ = row
    hit, root, val, key, flag, route = values
    chosen = (0, 42, 170)[hit]
    out = []
    if root == 0:
        out.append("null")
    if root in (1, 2, 3):
        h = (
            digest("00", [leaf(v, True, ref(k, i)) for v in (42, 170)])
            if root == 3
            else leaf((0, 42, 170)[root], False, ref(k, i))[1]
        )
        out.append("cell:" + h.hex().upper())
    if val == 1:
        h = leaf(chosen, n == 2, False)[1].hex().upper()
        off = len(label(chosen, n == 2))
        out.append(f"slice:{h}:{off}-{off + 8}:0-0")
    if val == 2:
        out.append("cell:" + digest(f"{value(chosen):08b}", []).hex().upper())
    if val == 3:
        out.append("null")
    if key == 1:
        out.append("slice:" + digest(f"{chosen:08b}", []).hex().upper() + ":0-8:0-0")
    if key >= 2:
        out.append(str(keynum(key - 1, chosen)))
    if flag:
        out.append(str(1 - flag))
    if route in (1, 2):
        out.append(str(value(chosen) - 112))
    if route == 4:
        out.append(str(keynum(mode(k, i), x)))
    if route > 1:
        out.append("6")
    return 0, gas, True, out


def dict_reads(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=unique(),
        count=14314,
        model=model,
        observation=observation,
        request=request,
        oracle_name="DictRead",
        name="dictionary read",
        plural="dictionary read rows",
    )
