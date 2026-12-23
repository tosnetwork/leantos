"""Uncaught fixed and dynamic exceptions, including non-taken branches."""

import base64
import json

from cells.cases import bag
from slice_replay import replay

ARG = (4, 6, 8, 10, 12, 14)
IF = (1, 2, 5, 6, 7, 8, 11, 12, 13, 14)
LOW, HIGH, NULL, MISSING = 65536, 65537, 65538, 65539


def rows():
    for k in range(15):
        codes = (
            range(64)
            if k < 3
            else range(2048)
            if k < 9
            else [
                0,
                1,
                2,
                7,
                13,
                14,
                63,
                64,
                255,
                2047,
                2048,
                32767,
                32768,
                65535,
                LOW,
                HIGH,
                NULL,
            ]
        )
        for x in codes:
            for f in [0, 1, LOW, NULL] if k in IF else [0]:
                small = x in (0, 1, 2, 13, 14, 63, 2047, 65535, LOW, HIGH, NULL)
                if f > 1 and not small:
                    continue
                for n in [0, 1] if small else [1]:
                    a = 26 if k < 3 or k >= 9 else 34
                    gas = {1000}
                    if small and n:
                        gas.update(
                            [
                                0,
                                a - 1,
                                a,
                                a + 17,
                                a + 18,
                                a + 22,
                                a + 23,
                                a + 49,
                                a + 50,
                            ]
                        )
                    for g in sorted(gas):
                        yield k, x, f, n, g
        for n in range(int(k in ARG) + int(k >= 9) + int(k in IF)):
            yield k, 3, MISSING, n, 1000


def request(row, version):
    k, x, f, n, gas = row
    if k < 3:
        op = (0xF200 + 64 * k + x).to_bytes(2, "big")
    elif k < 9:
        op = (0xF2C000 + 2048 * (k - 3) + x).to_bytes(3, "big")
    else:
        op = (0xF2F0 + k - 9).to_bytes(2, "big")
    code = op + b"\x79"
    data = bag([bytes([0, 2 * len(code)]) + code])
    vals = [100 + i for i in range(n)]
    if f != MISSING:
        if k in ARG:
            vals.append(42)
        if k >= 9:
            vals.append(x)
        if k in IF:
            vals.append(f)

    def integer(v):
        if v == NULL:
            return {"type": "null"}
        return {
            "type": "int",
            "value": str(-1 if v == LOW else 65536 if v == HIGH else v),
        }

    return (
        json.dumps(
            {
                "stack": [integer(v) for v in vals],
                "gas": {"max": gas, "limit": gas},
                "global_version": version,
                "code": base64.b64encode(data).decode(),
            }
        )
        + "\n"
    )


def model(i, row):
    k, x, f, n, g = row
    return " ".join(map(str, [i, 2020, g, k, x, f, n])) + "\n"


def observation(row, status, gas, values):
    *_, n, budget = row
    if status == 65536 and gas > budget and values == [gas]:
        return -14, gas, False, [str(gas)]
    if not 0 <= status < 65536 or not 0 < gas <= budget:
        raise ValueError("throw flow status")
    if values not in ([0], [42]) and not (
        status == 0 and n <= 1 and values == [100] * n + [9]
    ):
        raise ValueError("throw flow stack")
    return status, gas, status in (0, 1), list(map(str, values))


def throw_flows(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(rows()),
        count=24940,
        model=model,
        request=request,
        observation=observation,
        oracle_name="ThrowFlow",
        name="throw flow",
        plural="throw flow rows",
    )
