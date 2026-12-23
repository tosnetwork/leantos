"""F400..F407. Encode or consume the one-bit HashmapE wrapper."""

import base64
import json

from builder_cases import NEW, STORE, source
from cells.cases import bag
from read_cases import stack
from slice_replay import replay
from store_cases import builder, digest, leaves


def rows():
    limits = (0, 25, 26, 30, 31, 75, 76, 200)
    store_limits = (0, 17, 18, 35, 36, 61, 62, 66, 67, 111, 112, 200)
    for t in range(4):
        for g in limits:
            yield 0, t, 0, 0, 0, 0, g
            if t:
                yield 0, t, 0, 0, 0, 2, g
        for n in (0, 1, 7, 8, 1022, 1023) if t >= 2 else (0,):
            for r in range(5) if t >= 2 else (0,):
                for g in store_limits:
                    yield 0, t, n, r, 0, 1, g
    for k in range(1, 8):
        for t in range(3):
            for g in limits:
                yield k, t, 0, 0, 0, 0, g
        for n in (0, 1, 2, 7, 8, 9, 255, 256, 1022, 1023):
            for r in range(5):
                for bit in range(2 if n else 1):
                    for g in limits:
                        yield k, 3, n, r, bit, 0, g


def payload(n, bit):
    return (str(bit) + "01100101" * 128)[:n]


def request(row, v):
    k, t, n, r, bit, b, g = row
    code = bytearray()
    data = []
    if t == 1:
        data.append({"type": "int", "value": "7"})
    if t == 2:
        data.append({"type": "null"})
    if t == 3:
        if k:
            data = stack((payload(n, bit), r), 0)
        else:
            data.append({**source(8, 0, True), "type": "cell"})
    if b == 1:
        data.append(source(n, r))
        code.extend((NEW, STORE))
    elif b == 2:
        data.append({"type": "null"})
    code.extend((0xF4, k))
    return (
        json.dumps(
            {
                "code": base64.b64encode(
                    bag([bytes([0, len(code) * 2]) + code])
                ).decode(),
                "stack": data,
                "global_version": v,
                "gas": {"max": 200, "limit": g},
            }
        )
        + "\n"
    )


def model(i, row):
    return " ".join(map(str, [i, 2033, *row])) + "\n"


def expected(row):
    k, t, n, r, bit, b, g = row
    flag = 0
    code = 0
    present = int(t == 3) if k == 0 else bit
    if not t or (not k and not b):
        code = 2
    elif b == 2 or t == 1 or (k and t == 2):
        code = 7
    elif not k:
        if n >= 1023 or r + present > 4:
            code = 8
        else:
            return_values = [1, n + 1, r + present, 0]
    elif not n or bit > r:
        if k < 6:
            code = 9
        else:
            return_values = [2 if k == 6 else 0, 0, 0, 1]
    else:
        # A tag names the stack layout. The two counts mark the
        # consumed bit and reference prefix of the original slice.
        flag = 2 if k >= 6 else 0
        return_values = [min(k, 4 + k % 2) + 2, 1, bit, flag]
    used = 0
    for x in ([18, 18] if b == 1 else []) + [26, 50 if code else 5]:
        used += x
        if used > g:
            return 14, used, [used]
    return code, used, [0] if code else return_values


def observation(row, status, gas, values):
    if (status, gas, values) != expected(row):
        raise ValueError(("dictionary wrapper", row, status, gas, values))
    if status:
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    _, t, n, r, bit, _, _ = row
    kind, x, y, flag = values
    children = leaves(0xA0, r)
    out = []
    if kind == 1:
        data = ("10" * 512)[:n] + str(int(t == 3))
        if t == 3:
            children.append((0, digest("01010101", [])))
        out.append(builder(x, y, digest(data, children)))
    else:
        h = digest(payload(n, bit), children).hex().upper()
        if kind in (4, 5):
            out.append(f"slice:{h}:0-{x}:0-{y}")
        if kind in (6, 7):
            out.append("cell:" + children[0][1].hex().upper() if y else "null")
        if kind in (2, 3, 4, 6):
            out.append(f"slice:{h}:{x}-{n}:{y}-{r}")
    if flag:
        out.append(str(1 - flag))
    return 0, gas, True, out


def dict_wires(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(rows()),
        count=6288,
        model=model,
        observation=observation,
        request=request,
        oracle_name="DictWire",
        name="dictionary wrapper",
        plural="dictionary wrapper rows",
    )
