"""CP0 dictionary updates on at most two width-eight keys."""

import base64
import json

from cells.cases import bag
from dict_read_cases import NULL, keynum, label, leaf, node, source, value
from param_cases import integer
from read_cases import stack
from slice_replay import replay
from store_cases import digest

START = (18, 26, 34, 42, 50, 58, 65, 69, 73, 77, 81, 85, 109)


def request(row, v):
    k, i, n, x, t, g = row
    build = 6 <= k < 12 and t != 1
    raw = (bytes((200, 206, 3)) if build else b"") + bytes((244, START[k] + i))
    link = k == 12 or k < 6 and i % 2 == 1
    m = i if k >= 6 else i // 2
    key = stack((f"{x:08b}", 0), 0)[0] if m == 0 else integer(keynum(m, x))
    new = (
        NULL
        if t == 5
        else (
            {"type": "cell", "boc": base64.b64encode(bag([node("01111001")])).decode()}
            if link
            else stack(("01111001", 0), 0)[0]
        )
    )
    root = source(n, link)
    if t == 3:
        root = integer(1)
    length = NULL if t == 2 else integer(-1 if t == 4 else 8)
    data = (
        []
        if t == 1
        else [length, key, root, new]
        if build
        else [new, key, root, length]
    )
    return (
        json.dumps(
            {
                "code": base64.b64encode(
                    bag([node("".join(f"{b:08b}" for b in raw))])
                ).decode(),
                "global_version": v,
                "stack": data,
                "gas": {"max": 2400, "limit": g},
            }
        )
        + "\n"
    )


def rows():
    for k in range(13):
        for i in range(6 if k < 6 else 3):
            for t in range(1, 5):
                z = 54 if 6 <= k < 12 and t != 1 else 0
                for g in (25 + z, 26 + z, 75 + z, 76 + z, 2400):
                    yield k, i, 0, 42, t, g
            for t in (0, 5) if k == 12 else (0,):
                for n in range(3):
                    for x in (42, 170):
                        z = 54 if 6 <= k < 12 else 0
                        for g in (0, 2400, *([17, 18, 35, 36, 53, 54] if z else [])):
                            yield k, i, n, x, t, g
                        for b in (
                            26,
                            31,
                            126,
                            131,
                            226,
                            231,
                            326,
                            526,
                            531,
                            626,
                            631,
                            726,
                            826,
                            831,
                            1126,
                            1226,
                            1231,
                            1626,
                            1631,
                        ):
                            for h in (-1, 0):
                                yield k, i, n, x, t, b + z + h


def unique():
    return list(rows())


def model(index, row):
    return " ".join(map(str, [index, 2037, *row])) + "\n"


def expected(row):
    k, i, n, x, t, g = row
    e = (0, 2, 7, 7, 5, 0)[t]
    link = k == 12 or k < 6 and i % 2 == 1
    a = k % 6
    entries = set((42, 170)[:n])
    hit = x in entries
    alter = hit if t == 5 or a in (2, 3) else not hit if a in (4, 5) else True
    charges = [18] * 3 if 6 <= k < 12 and t != 1 else []
    charges.append(26)
    if e:
        charges.append(50)
    else:
        charges.extend([100] * n)
        if alter:
            if t == 5:
                entries.remove(x)
                if n == 2:
                    charges.extend([100, 500])
            else:
                entries.add(x)
                charges.extend([500] * (1 if len(entries) == 1 else 2 if n == 2 else 3))
        charges.append(5)
    used = 0
    for c in charges:
        used += c
        if used > g:
            return 14, used, [used]
    if e:
        return e, used, [0]
    root = sum(1 if v == 42 else 2 for v in entries)
    old = (
        3
        if k == 12 and not hit
        else 1 + int(link)
        if hit and (k == 12 or a % 2 == 1)
        else 0
    )
    flag = 0 if a == 0 else 1 + int(not hit if a >= 4 else hit)
    return 0, used, [root, int(alter and t != 5), old, flag]


def observation(row, status, gas, values):
    if (status, gas, values) != expected(row):
        raise ValueError(("dictionary write", row, status, gas, values, expected(row)))
    if status:
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    k, i, n, x, _, _ = row
    root, change, old, flag = values
    links = k == 12 or k < 6 and i % 2 == 1

    def item(v):
        if v != x or not change:
            return leaf(v, root == 3, links)
        prefix = label(v, root == 3)
        if links:
            return 1, digest(prefix, [(0, digest("01111001", []))])
        return 0, digest(prefix + "01111001", [])

    out = []
    if root:
        h = (
            digest("00", [item(42), item(170)])
            if root == 3
            else item((0, 42, 170)[root])[1]
        )
        out.append("cell:" + h.hex().upper())
    else:
        out.append("null")
    if old == 1:
        h = leaf(x, n == 2, False)[1].hex().upper()
        off = len(label(x, n == 2))
        out.append(f"slice:{h}:{off}-{off + 8}:0-0")
    if old == 2:
        out.append("cell:" + digest(f"{value(x):08b}", []).hex().upper())
    if old == 3:
        out.append("null")
    if flag:
        out.append(str(1 - flag))
    return 0, gas, True, out


def dict_writes(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=unique(),
        count=16188,
        model=model,
        observation=observation,
        request=request,
        oracle_name="DictWrite",
        name="dictionary write",
        plural="dictionary write rows",
    )
