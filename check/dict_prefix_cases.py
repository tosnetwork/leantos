"""Prefix dictionaries with two three-bit keys and one-bit subdictionary cuts."""

import base64
import json

from cells.cases import bag
from dict_read_cases import NULL, leaf, node, source
from param_cases import integer
from read_cases import stack
from slice_replay import replay
from store_cases import digest


def prefix(x, fork):
    return "0110100" if fork else "01110" + ("010" if x == 0 else "110") + "0"


def trie(n):
    cells = [node("001", 1, 2)] if n == 2 else []
    for j in range(n):
        cells.append(node(prefix(j, n == 2) + f"{119 + j:08b}"))
    return cells


def data(x):
    return ["010", "110", "010111", "110111", "01", "011", "111"][x]


def request(row, v):
    k, i, n, x, t, g = row
    cs = trie(n)
    raw = (
        bytes([244, 112 + k])
        if k < 4
        else bytes([244, 168 + k - 4])
        if k < 8
        else bytes([244, 164 if k == 8 else 172, 8])
        if k <= 9
        else bytes([244, 177 + 4 * (k - 10) + i])
    )
    if k in (6, 7, 9):
        raw += bytes([118])
    links = []
    key = stack((data(x), 0), 0)[0]
    root = {"type": "cell", "boc": base64.b64encode(bag(cs)).decode()} if cs else NULL
    values = ([stack(("01111001", 0), 0)[0]] if k < 3 else []) + [key, root, integer(8)]
    if k in (8, 9):
        values = [] if k == 8 else [key]
        links = cs if n == 1 else [node("001", 2, 3), *cs[1:]]
        if t == 4:
            links = []
        if t == 5:
            raw = raw[:2]
    if k >= 10:
        values = [
            stack((str(x), 0), 0)[0] if i == 0 else integer(-x if i == 1 else x),
            integer(1),
            source(n, False),
            integer(8),
        ]
    if t == 1:
        values = []
    if t == 2:
        values[-1] = NULL
    if t == 3:
        values[-1] = integer(-1)
    return (
        json.dumps(
            {
                "code": base64.b64encode(
                    bag(
                        [
                            node(
                                "".join(f"{b:08b}" for b in raw),
                                *([1] if links else []),
                            ),
                            *links,
                        ]
                    )
                ).decode(),
                "global_version": v,
                "stack": values,
                "gas": {"max": 2400, "limit": g},
            }
        )
        + "\n"
    )


def rows():
    for k in range(12):
        for i in range(3 if k >= 10 else 1):
            for t in (4, 5) if k == 8 else (1, 2, 4, 5) if k == 9 else (1, 2, 3):
                for g in (
                    (33, 34, 83, 84, 2400) if k in (8, 9) else (25, 26, 75, 76, 2400)
                ):
                    yield k, i, 1, 0, t, g
            for n in [1] if k == 8 else [1, 2] if k == 9 else range(3):
                for x in range(1 if k == 8 else 2 if k >= 10 else 7):
                    if k <= 3 and (x in (3, 5, 6) or n == 0 and x > 1):
                        continue
                    yield k, i, n, x, 0, 2400
                    for b in (
                        26,
                        31,
                        34,
                        39,
                        44,
                        49,
                        76,
                        126,
                        131,
                        134,
                        144,
                        149,
                        152,
                        157,
                        167,
                        172,
                        176,
                        226,
                        231,
                        234,
                        244,
                        249,
                        252,
                        257,
                        267,
                        272,
                        276,
                        326,
                        526,
                        531,
                        626,
                        631,
                        726,
                        731,
                        826,
                        831,
                        1126,
                        1226,
                        1231,
                        1626,
                        1631,
                    ):
                        for h in (-1, 0):
                            yield k, i, n, x, 0, b + h


def unique():
    return list(rows())


def model(index, row):
    return " ".join(map(str, [index, 2038, *row])) + "\n"


def expected(row):
    k, _, n, x, t, g = row
    e = (0, 2, 7, 5, 6, 6)[t]
    charges = [34 if k in (8, 9) else 26]
    if not e:
        if k != 8:
            charges.extend([100] * n)
        if k < 4:
            hit = x < n
            put = (k == 0 or k == 1 and hit or k == 2 and not hit) and x < 2
            erase = k == 3 and hit
            if erase and n == 2:
                charges.extend([100, 500])
            if put:
                charges.extend([500] * (n if hit else 1 + 2 * n))
            root = 2**n - 1
            if put:
                root |= 1 << x
            if erase:
                root ^= 1 << x
            values = [root, int(put), int(put or erase)]
        elif k == 8:
            values = [1, 8, 0]
        elif k < 10:
            hit = next((j + 1 for j in range(n) if data(x).startswith(data(j))), 0)
            if not hit and k in (5, 7):
                e = 9
            if k in (6, 7, 9) and not e:
                charges.extend([18, 5, 18] if k == 7 else [18])
            values = [
                hit,
                3 if hit else 0,
                (1 if hit else 0)
                if k in (4, 5)
                else (2 if not hit else 4 if k == 7 else 3),
            ]
        else:
            hit = x < n
            if hit and (k == 11 or n == 2):
                charges.append(500)
            values = [int(hit), x, int(k == 11)]
    charges.append(50 if e else 5)
    used = 0
    for c in charges:
        used += c
        if used > g:
            return 14, used, [used]
    if e:
        return e, used, [0]
    return 0, used, values


def observation(row, status, gas, values):
    if (status, gas, values) != expected(row):
        raise ValueError(("dictionary prefix", row, status, gas, values, expected(row)))
    if status:
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    k, _, n, x, _, _ = row
    out = []
    a, b, c = values

    def cell(h):
        return "cell:" + h.hex().upper()

    if k < 4:

        def item(v):
            return digest(
                prefix(v, a == 3) + f"{121 if b and v == x else 119 + v:08b}", []
            )

        if not a:
            out.append("null")
        else:
            out.append(
                cell(
                    digest("001", [(0, item(0)), (0, item(1))])
                    if a == 3
                    else item(a - 1)
                )
            )
        out.append(str(-c))
    elif k == 8:
        out = [cell(digest(prefix(0, False) + "01110111", [])), str(b)]
    elif k < 10:
        bits = data(x)
        h = digest(bits, []).hex().upper()
        if b:
            out.append(f"slice:{h}:0-{b}:0-0")
        if c == 1:
            pre = prefix(a - 1, n == 2)
            val = digest(pre + f"{118 + a:08b}", []).hex().upper()
            out.append(f"slice:{val}:{len(pre)}-{len(pre) + 8}:0-0")
        out.append(f"slice:{h}:{b}-{len(bits)}:0-0")
        if k == 4:
            out.append(str(-int(bool(a))))
        if c >= 3:
            out.append(str(a + 6))
        if c in (2, 4):
            out.append("6")
    else:
        out = [cell(leaf(42 + 128 * b, c, False)[1]) if a else "null"]
    return 0, gas, True, out


def dict_prefixes(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=unique(),
        count=14765,
        model=model,
        observation=observation,
        request=request,
        oracle_name="DictPrefix",
        name="dictionary prefix",
        plural="dictionary prefix rows",
    )
