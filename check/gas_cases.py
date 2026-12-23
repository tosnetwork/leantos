"""Basic gas instructions, explicit commit and abnormal termination."""

import base64
import json

from cells.cases import bag
from slice_replay import replay


def request(row, version):
    op, x, pre, post, g, m = row
    code = bytes.fromhex(
        ["", "f80730", "f80f", "83ff"][pre]
        + ["f800", "f801", "f807", "f80f"][op]
        + ["", "f807", "f210", "f807f210", "f80ff210"][post]
    )
    stack = (
        []
        if pre == 3 or x == 0
        else [{"type": "null"}]
        if x == 1
        else [
            {"type": "int", "value": str(-1 if x == 2 else 2**200 if x == 3 else x - 4)}
        ]
    )
    return (
        json.dumps(
            {
                "stack": stack,
                "global_version": version,
                "code": base64.b64encode(
                    bag([bytes([0, len(code) * 2]) + code])
                ).decode(),
                "gas": {"max": m, "limit": g},
            }
        )
        + "\n"
    )


def rows():
    # Preludes can make two programs identical. Emit each encoding once.
    for op in range(4):
        for pre in range(4 if op == 1 else 3):
            for post in range(5):
                if pre == 2 and (
                    (op == 2 and post in (0, 2)) or (op == 3 and post == 2)
                ):
                    continue
                for x in (
                    [0]
                    if op != 1 or pre == 3
                    else [
                        0,
                        1,
                        2,
                        3,
                        4,
                        5,
                        29,
                        30,
                        31,
                        34,
                        35,
                        55,
                        56,
                        57,
                        60,
                        61,
                        73,
                        74,
                        75,
                        78,
                        79,
                        81,
                        82,
                        83,
                        100,
                        150,
                        304,
                    ]
                ):
                    for g in [
                        0,
                        25,
                        26,
                        30,
                        31,
                        51,
                        52,
                        56,
                        57,
                        69,
                        70,
                        74,
                        75,
                        77,
                        78,
                        95,
                        96,
                        100,
                        101,
                        122,
                        128,
                        250,
                    ]:
                        for m in [g, 300]:
                            yield op, x, pre, post, g, m


def expected(row):
    op, x, pre, post, g, m = row
    used = 0
    limit = g
    committed = False
    stack = []

    def spend(cost):
        nonlocal used
        used += cost
        if used > limit:
            raise OverflowError

    def fail(code):
        spend(50)
        return code, used, committed, [0]

    try:
        if pre:
            spend(26)
            if pre == 1:
                spend(18)
            if pre == 2:
                committed = True
        spend(26)
        if op == 0:
            limit = m
        elif op == 1:
            if pre == 3:
                return fail(4)
            if x == 0:
                return fail(2)
            if x == 1:
                return fail(7)
            limit = m if x == 3 else min(m, max(0, x - 4))
            if limit < used:
                raise OverflowError
        elif op == 2:
            stack.append(used)
        else:
            committed = True
        if post in (1, 3, 4):
            spend(26)
            if post == 4:
                committed = True
            else:
                stack.append(used)
        if post >= 2:
            spend(26)
            return fail(16)
        spend(5)
        return 0, used, True, stack
    except OverflowError:
        return -14, used, committed, [used]


def model(i, row):
    return " ".join(map(str, [i, 2029, *row])) + "\n"


def observation(row, status, gas, values):
    if not values or values[0] not in (0, 1):
        raise ValueError("missing commit flag")
    committed = bool(values[0])
    code = -14 if status == 14 else status
    if (code, gas, committed, values[1:]) != expected(row):
        raise ValueError(
            (
                "gas instruction status, charge, commit or stack",
                row,
                status,
                gas,
                values,
            )
        )
    return code, gas, committed, list(map(str, values[1:]))


def gas_flows(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(rows()),
        count=19888,
        model=model,
        observation=observation,
        request=request,
        oracle_name="GasFlow",
        name="gas flow",
        plural="gas flow rows",
    )
