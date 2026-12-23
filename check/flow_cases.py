"""Control flow with initial c0/c1, short literal continuations and an observable suffix."""

import base64
import itertools
import json

from cells.cases import bag
from slice_replay import replay

OPS = [
    "d8",
    "d9",
    "db30",
    "db31",
    "db32",
    "dc",
    "dd",
    "e308",
    "e309",
    "de",
    "df",
    "e0",
    "e1",
    "e2",
    "e304",
    "e305",
]
VALUES = ("0", "1", "-1", "null", str(2**255), str(-(2**256)), "42", "7", "8", "9")


def rows():
    for k, op in enumerate(OPS):
        required = 2 if k == 13 else int(k < 2 or 9 <= k <= 12)
        for count in range(required + 1):
            width = 10 + 4 * len(op)
            start = count * 18 + width
            edges = {18 * i for i in range(1, count + 1)}
            edges.update(start + x for x in (0, 18, 23, 41, 46, 50))
            budgets = sorted({0, 1000, *(x - i for x in edges for i in (0, 1))})
            stacks = [(), (6,), (6, 3), (6, 3, 1)]
            for cond in range(6):
                if k < 14:
                    stacks.extend([(cond,), (6, cond)])
                else:
                    for x, y in itertools.product((1, 2, 3), repeat=2):
                        stacks.extend([(cond, x, y), (6, cond, x, y)])
            for args in dict.fromkeys(stacks):
                for gas in budgets:
                    yield k, count, args, gas


def request(row, version):
    k, count, args, gas = row
    code = bytes.fromhex("91779178"[: 4 * count] + OPS[k] + "79")
    data = bag([bytes([0, 2 * len(code)]) + code])
    return (
        json.dumps(
            {
                "stack": [
                    {"type": "null"} if x == 3 else {"type": "int", "value": VALUES[x]}
                    for x in args
                ],
                "gas": {"max": gas, "limit": gas},
                "global_version": version,
                "code": base64.b64encode(data).decode(),
            }
        )
        + "\n"
    )


def model(i, row):
    k, count, args, gas = row
    return " ".join(map(str, [i, 2017, gas, k, count, len(args), *args])) + "\n"


def observation(row, status, gas, values):
    if status == 14 and values == [gas] and gas > row[3]:
        return -14, gas, False, [str(gas)]
    if status in (2, 7) and values == [0] and gas <= row[3]:
        return status, gas, False, ["0"]
    if (
        status not in (0, 1)
        or gas > row[3]
        or any(x < 0 or x >= len(VALUES) for x in values)
    ):
        raise ValueError("flow result")
    return status, gas, True, [VALUES[x] for x in values]


def flows(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(rows()),
        count=8026,
        model=model,
        request=request,
        observation=observation,
        oracle_name="Flow",
        name="control flow",
        plural="control flow rows",
    )
