"""CP0 countdowns, early exits and gas-bounded divergent loops."""

import base64
import json

from cells.cases import bag
from slice_replay import replay

# REPEAT boundary tokens follow the ordinary inputs 0..32.
COUNTS = (-1, -(2**31), 2**31 - 1, -(2**31) - 1, 2**31, None)
MISSING = 39


def rows():
    for k in range(16):
        for mode in range(3):
            for n in range(40 if k % 8 < 2 else 33):
                for p in (0, 1):
                    if n == MISSING and p:
                        continue
                    gas = {4096}
                    if p == 0 and n in (0, 1, 2, 35, 36, 38, MISSING):
                        # Sweep both sides of every charge on short paths.
                        gas.update(range(245))
                    for g in sorted(gas):
                        yield k, mode, n, p, g


def program(k, mode):
    family = k % 8 // 2
    op = bytes([0xE4 + k]) if k < 8 else bytes([0xE3, 0x14 + k - 8])
    cond = b"\x91\x20" if family == 2 else b""
    # INC, DEC DUP EQINT 0, DEC, DEC DUP IFNOTRETALT.
    normal = ("a4", "a520c000", "a5", "a520e309")
    body = bytes.fromhex((normal[family], "db31", "f20b")[mode])
    if k % 2:
        return cond + op + body
    return cond + bytes([0x90 + len(body)]) + body + op + b"\x79"


def request(row, version):
    k, mode, n, p, gas = row
    code = program(k, mode)
    data = bag([bytes([0, len(code) * 2]) + code])
    vals = [100] * p
    if n != MISSING:
        if k % 8 < 2:
            vals.append(42)
        vals.append(n if n <= 32 else COUNTS[n - 33])
    stack = [
        {"type": "null"} if x is None else {"type": "int", "value": str(x)}
        for x in vals
    ]
    return (
        json.dumps(
            {
                "stack": stack,
                "gas": {"max": gas, "limit": gas},
                "global_version": version,
                "code": base64.b64encode(data).decode(),
            }
        )
        + "\n"
    )


def model(i, row):
    k, mode, n, p, gas = row
    return " ".join(map(str, [i, 2021, gas, k, mode, n, p])) + "\n"


def observation(row, status, gas, values):
    k, _, _, p, budget = row
    if status == 14 and gas > budget and values == [gas]:
        return -14, gas, False, [str(gas)]
    if not 0 < gas <= budget or status not in (0, 1, 2, 5, 7, 11):
        raise ValueError("loop status")
    if status in (0, 1):
        suffix = [9] if status == 0 and k % 2 == 0 else []
        if (
            len(values) != p + 1 + len(suffix)
            or values[:p] != [100] * p
            or not 0 <= values[p] <= 74
            or values[p + 1 :] != suffix
            or (status == 1 and k >= 8)
        ):
            raise ValueError("loop stack")
    elif values != [0]:
        raise ValueError("loop exception")
    return status, gas, status in (0, 1), list(map(str, values))


def loop_flows(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(rows()),
        count=50364,
        model=model,
        request=request,
        observation=observation,
        oracle_name="LoopFlow",
        name="loop flow",
        plural="loop flow rows",
    )
