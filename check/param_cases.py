"""TVM c7 reads with exact register shapes and gas boundaries."""

import base64
import json

from cells.cases import bag
from slice_replay import replay


def fields(op):
    if op < 16:
        return f"f82{op:x}", op
    if op == 16:
        return "f839", 16
    if op == 17:
        return "f830", 9
    if op < 273:
        return f"f881{op - 18:02x}", op - 18
    return f"f89{op - 273:x}", 17


def integer(i):
    return {"type": "int", "value": str(i)}


def tup(items):
    return {"type": "tuple", "items": items}


def request(row, version):
    op, shape, gas = row
    code, idx = fields(op)
    null = {"type": "null"}
    params = [integer(1000 + i) for i in range(idx)]
    if shape == 4:
        params.append(null)
    if shape == 5:
        params.append(integer(1000 + idx))
    if shape >= 6:
        items = [integer(2000 + i) for i in range(op - 273)]
        if shape == 7:
            items.append(null)
        if shape == 8:
            items.append(integer(2000 + op - 273))
        params.append(tup(items))
    outer = [[], [null], [integer(42)]][shape] if shape < 3 else [tup(params)]
    raw = bytes.fromhex(code)
    return (
        json.dumps(
            {
                "code": base64.b64encode(
                    bag([bytes([0, 2 * len(raw)]) + raw])
                ).decode(),
                "global_version": version,
                "stack": [integer(55)],
                "gas": {"max": 300, "limit": gas},
                "c7": tup(outer),
            }
        )
        + "\n"
    )


def rows():
    for op in range(289):
        for shape in range(9 if op >= 273 else 6):
            cost = 34 if 18 <= op < 273 else 26
            for gas in (
                0,
                cost - 1,
                cost,
                cost + 4,
                cost + 5,
                cost + 49,
                cost + 50,
                100,
            ):
                yield op, shape, gas


def model(i, row):
    return " ".join(map(str, [i, 2030, *row])) + "\n"


def expected(row):
    op, _, gas = row
    code, index = fields(op)
    # Walk the actual witness independently of the proof's shape codes.
    root = json.loads(request(row, 16))["c7"]
    cost = 10 + 4 * len(code)
    if cost > gas:
        return -14, cost, [cost]
    value = root
    path = [0, index]
    if op >= 273:
        path.append(op - 273)
    for offset in path:
        if value["type"] != "tuple" or offset >= len(value["items"]):
            error = 7 if value["type"] != "tuple" else 5
            cost += 50
            return (-14, cost, [cost]) if cost > gas else (error, cost, [0])
        value = value["items"][offset]
    cost += 5
    if cost > gas:
        return -14, cost, [cost]
    n = 0 if value["type"] == "null" else int(value["value"])
    return 0, cost, [55, n] + ([32] if code == "f830" else [])


def observation(row, status, gas, values):
    code = -14 if status == 14 else status
    if status < 0 or (code, gas, values) != expected(row):
        raise ValueError(("parameter read", row, status, gas, values))
    stack = list(map(str, values))
    if code == 0 and values[1] == 0:
        stack[1] = "null"
    return code, gas, code == 0, stack


def param_reads(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(rows()),
        count=14256,
        model=model,
        observation=observation,
        request=request,
        oracle_name="ParamRead",
        name="parameter read",
        plural="parameter read rows",
    )
