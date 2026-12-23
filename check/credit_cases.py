"""Two gas control instructions with initial external-message credit."""

import base64
import itertools
import json

from cells.cases import bag
from slice_replay import replay


# 0 ACCEPT, 1 COMMIT, n+2 SETGASLIMIT n. Stack arguments are top last.
def request(row, v):
    a, b, t, c, m = row
    code = bytes.fromhex(
        "".join("f800" if k == 0 else "f80f" if k == 1 else "f801" for k in [a, b])
        + ("f210" if t else "f807")
    )
    args = [{"type": "int", "value": str(k - 2)} for k in (b, a) if k >= 2]
    return (
        json.dumps(
            {
                "global_version": v,
                "gas": {"max": m, "limit": 0, "credit": c},
                "stack": args,
                "code": base64.b64encode(
                    bag([bytes([0, len(code) * 2]) + code])
                ).decode(),
            }
        )
        + "\n"
    )


def unique():
    xs = [0, 1] + [
        n + 2 for n in (0, 25, 26, 27, 51, 52, 53, 77, 78, 82, 83, 127, 128, 10001)
    ]
    return [
        (a, b, t, c, m)
        for a, b, t in itertools.product(xs, xs, (0, 1))
        for c in (1, 25, 26, 27, 51, 52, 53, 77, 78, 82, 83, 127, 128, 10000)
        for m in sorted({c, 10000})
    ]


def model(index, row):
    return " ".join(map(str, [index, 2047, *row])) + "\n"


def expected(row):
    a, b, t, c, m = row
    available = c
    committed = 0
    gas = 0

    def fault():
        return 14, gas, [committed, c, available, gas]

    for op in [a, b]:
        gas += 26
        if gas > available:
            return fault()
        if op == 1:
            committed = 1
        else:
            limit = m if op == 0 else min(m, op - 2)
            if limit < gas:
                return fault()
            available = limit
            c = 0
    gas += 26
    if gas > available:
        return fault()
    gas += 50 if t else 5
    if gas > available:
        return fault()
    if t:
        return 16, gas, [committed, c, available, 0]
    return 0, gas, [1, c, available, 78]


def observation(row, status, gas, values):
    if (status, gas, values) != expected(row):
        raise ValueError(("credit", row, status, gas, values, expected(row)))
    return (
        -14 if status == 14 else status,
        gas,
        bool(values[0]),
        list(map(str, values[3:])),
    )


def credits(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=unique(),
        count=13824,
        model=model,
        observation=observation,
        request=request,
        oracle_name="Credit",
        name="credit",
        plural="credit rows",
    )
