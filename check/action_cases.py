"""CP0 output actions before action-phase processing."""

import base64
import json

from cells.cases import bag
from config_cases import c7, root
from dict_read_cases import NULL, node
from param_cases import integer
from slice_replay import replay
from store_cases import digest

OPS = (0, 2, 3, 4, 6, 7, 8)
AMOUNTS = (0, 1, 255, 256, 2**120 - 1, 2**120, -1)


def payload(x):
    return (
        "011000"
        + "100"
        + ("1" if x == 1 else "0") * 8
        + "0" * 255
        + "1"
        + "0" * 13
        + "0" * 96
        + "0"
        + str(int(x == 2))
    )


def content(k, x):
    if k in (0, 6):
        return payload(x)
    if k == 2:
        return "10100000" + f"{19:032b}" + "00001" + f"{123:08b}"
    return "01110111"


def request(row, v):
    k, m, x, t, g = row
    msg = (
        root([node(content(k, x), 1), node("01110111")])
        if k in (0, 6) and x == 2
        else root([node(content(k, x))])
    )
    if k in (1, 2):
        data = [integer(AMOUNTS[x])] + ([msg if t == 4 else NULL] if k == 2 else [])
    elif k == 5:
        data = [integer((0, 1, 2**256 - 1, -1)[x])]
    else:
        data = [msg]
    if k != 3:
        data.append(integer(m))
    if t == 1:
        data = []
    if t == 2:
        data[-1] = NULL
    if t == 3:
        data[0] = NULL
    obj = {
        "code": base64.b64encode(bag([bytes([0, 4, 251, OPS[k]])])).decode(),
        "global_version": v,
        "stack": data,
        "gas": {"max": 1200, "limit": g},
    }
    if k == 6:
        obj["c7"] = c7(0)
    return json.dumps(obj) + "\n"


def rows():
    for k in range(7):
        for t in (1, 2) if k == 3 else (1, 2, 3):
            for m in (0, 256) if t == 3 else (0,):
                for g in (25, 26, 75, 76, 1200):
                    yield k, m, 0, t, g
        for x in range((3, 7, 7, 1, 1, 4, 3)[k]):
            for t in (0, 4) if k == 2 else (0,):
                for m in (
                    (0,)
                    if k == 3
                    else (
                        0,
                        1,
                        2,
                        3,
                        15,
                        16,
                        17,
                        18,
                        19,
                        31,
                        32,
                        64,
                        128,
                        255,
                        256,
                        1023,
                        1024,
                        1025,
                        1279,
                        1280,
                        2047,
                        2048,
                    )
                ):
                    yield k, m, x, t, 1200
                    if m in (0, 1024):
                        for b in (
                            (26, 76, 126, 151, 156, 226, 251, 256, 651, 656, 751, 756)
                            if k == 6
                            else (26, 76, 526, 531)
                        ):
                            for u in (-1, 0):
                                yield k, m, x, t, b + u


def unique():
    return list(rows())


def model(index, row):
    return " ".join(map(str, [index, 2039, *row])) + "\n"


def expected(row):
    k, m, x, t, g = row
    bad = m >= 256
    if k in (1, 2):
        bad = m > 31
    if k in (4, 5):
        bad = m not in (0, 1, 2, 16, 17, 18)
    if k == 6:
        bad = m & ~1279 != 0
    if t == 1:
        e = 2
    elif t == 2:
        e = 7
    elif bad:
        e = 5
    elif t == 3:
        e = 7
    elif k in (1, 2) and x >= 5:
        e = 8 if x == 5 else 5
    elif k == 5 and x == 3:
        e = 5
    else:
        e = 0
    send = k != 6 or m < 1024
    charges = [26]
    if e:
        charges.append(50)
    else:
        if k == 6:
            charges.extend([100, 25] + ([100] if x == 2 else []))
        if send:
            charges.append(500)
        charges.append(5)
    used = 0
    for c in charges:
        used += c
        if used > g:
            return 14, used, [used]
    if e:
        return e, used, [0]
    mode = m * 2 + int(k == 4) if k in (4, 5) else m % 256
    fee = (17, 23, 18)[x] if k == 6 else 0
    tag = (
        0x0EC3C86D,
        0x36E6B809,
        0x36E6B809,
        0xAD4DE08E,
        0x26FA1DD4,
        0x26FA1DD4,
        0x0EC3C86D,
    )[k]
    size = (AMOUNTS[x].bit_length() + 7) // 8 if k in (1, 2) else 0
    return 0, used, [int(send), mode, fee, tag, size]


def observation(row, status, gas, values):
    if (status, gas, values) != expected(row):
        raise ValueError(("action", row, status, gas, values, expected(row)))
    if status:
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    return 0, gas, True, [str(values[2])] if values[2] else []


def output(row, obs, receipt):
    k, m, x, t, _ = row
    empty = digest("", [])
    if not obs[2]:
        h = None
    elif k == 6 and m >= 1024:
        h = empty
    else:
        tag, size = expected(row)[2][3:]
        raw = f"{tag:032b}"
        if k != 3:
            raw += f"{expected(row)[2][1]:08b}"
        refs = [(0, empty)]
        if k in (1, 2):
            y = AMOUNTS[x]
            raw += (
                f"{size:04b}" + (f"{y:0{size * 8}b}" if size else "") + str(int(t == 4))
            )
        if k == 5:
            raw += f"{(0, 1, 2**256 - 1)[x]:0256b}"
        if k in (0, 3, 4, 6) or t == 4:
            inner = [(0, digest("01110111", []))] if k in (0, 6) and x == 2 else []
            refs.append((len(inner), digest(content(k, x), inner)))
        h = digest(raw, refs)
    expected_hash = h.hex().upper() if h else None
    if receipt["c5_hash"] != expected_hash or receipt["c4_hash"] != (
        empty.hex().upper() if obs[2] else None
    ):
        raise ValueError((row, receipt, expected_hash))


def actions(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=unique(),
        count=1451,
        model=model,
        observation=observation,
        request=request,
        oracle_name="Action",
        name="action",
        plural="action rows",
        check_native=output,
    )
