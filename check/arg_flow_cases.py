"""Argument counts, saved caller prefixes and explicit continuation capture."""

import base64
import json
from itertools import product

from argument_chain import call_chains
from cells.cases import bag
from slice_replay import replay

# Encoded count tokens. Literal 255 is invalid, 256 represents -1.
ALL, LOW, NULL, ABSENT = 256, 257, 258, 259
CAPTURE = (4, 5, 9)
RETURN = (3, 7)


def shapes(k):
    vals = [0, 1, 2, 15, 32, 33, 254, 255, ALL, LOW, NULL]
    if k == 0:
        yield from product(range(16), repeat=2)
    elif k in (1, 2, 3):
        yield from product(range(16), [ALL])
    elif k == 4:
        yield ALL, ALL
    elif k == 5:
        yield from product(range(16), [*range(15), ALL])
    elif k in (6, 9):
        yield from product(vals, repeat=2)
    else:
        yield from product(vals, [ALL])


def rows():
    for k in range(10):
        if k >= 6:
            yield k, ABSENT, ALL, 0, 0, 1000
        for p, r in shapes(k):
            modes = [0] if k in RETURN else [0, 1, 2] if k in CAPTURE else [0, 1]
            for c in modes:
                depths = {0, 1, 3, 15, 16}
                if p <= 15:
                    depths.update([max(0, p - 1), p, p + 1])
                if k >= 6 and p in (32, 33, 254, ALL) and r in (0, 33, 254, ALL):
                    depths.update([32, 33, 34, 254, 255])
                for n in sorted(depths):
                    gas = {1000}
                    if (
                        p in (0, 2, ALL, LOW, NULL)
                        and r in (0, 1, 3, ALL, NULL)
                        and n in (0, 3)
                    ) or (p == 33 and r in (33, ALL) and n in (33, 34)):
                        a = 18 * bool(c)
                        steps = [a] if a else []
                        for x in [p, r] if k in (6, 9) else [p] if k >= 6 else []:
                            a += 34 if 10 < x < ALL else 18
                            steps.append(a)
                        a += 34 if k == 5 else 26
                        steps += [
                            a + y
                            for y in (
                                0,
                                1,
                                2,
                                5,
                                18,
                                19,
                                20,
                                23,
                                24,
                                25,
                                36,
                                37,
                                38,
                                41,
                                42,
                                43,
                                44,
                                46,
                                47,
                                48,
                                50,
                                68,
                                73,
                            )
                        ]
                        gas.update(e - d for e in steps for d in (0, 1))
                        gas.add(0)
                    for g in sorted(gas):
                        yield k, p, r, c, n, g


def literal(x):
    if x == NULL:
        return b"\x6d"
    if x in (ALL, LOW):
        return bytes([0x7F - (x - ALL)])
    if x <= 10:
        return bytes([0x70 + x])
    return b"\x81" + x.to_bytes(2, "big")


def program(row):
    k, p, r, c, _, _ = row
    body = b"\x91\xd9" if k in CAPTURE else b"\x91\x77"
    prefix = [b"", body, b"\x92\x30\x77"][c]
    if k == 0:
        op = bytes([0xDA, 16 * p + r])
    elif k <= 3:
        op = bytes([0xDB, 16 * (k - 1) + p])
    elif k == 4:
        op = b"\xdb\x34"
    elif k == 5:
        op = bytes([0xDB, 0x36, 16 * p + (15 if r == ALL else r)])
    else:
        if p != ABSENT:
            prefix += literal(p)
            if k in (6, 9):
                prefix += literal(r)
        op = bytes([0xDB, 0x38 + k - 6])
    return prefix + op + b"\x79"


def request(row, version):
    _, _, _, _, n, gas = row
    code = program(row)
    data = bag([bytes([0, 2 * len(code)]) + code])
    return (
        json.dumps(
            {
                "stack": [{"type": "int", "value": str(100 + i)} for i in range(n)],
                "gas": {"max": gas, "limit": gas},
                "global_version": version,
                "code": base64.b64encode(data).decode(),
            }
        )
        + "\n"
    )


def model(i, row):
    k, p, r, c, n, g = row
    return " ".join(map(str, [i, 2019, g, k, p, r, c, n])) + "\n"


def observation(row, status, gas, values):
    *_, n, budget = row
    if status == 14 and gas > budget and values == [gas]:
        return -14, gas, False, [str(gas)]
    if status in (2, 5, 7) and gas <= budget and values == [0]:
        return status, gas, False, ["0"]
    if status or gas > budget or len(values) < 2:
        raise ValueError("argument flow result")
    prefix, suffix, *markers = values
    if (
        min(prefix, suffix) < 0
        or prefix + suffix > n
        or markers not in ([], [7], [9], [7, 9])
    ):
        raise ValueError("argument flow stack")
    slots = [100 + i for i in range(n)]
    return 0, gas, True, list(map(str, slots[:prefix] + slots[n - suffix :] + markers))


def arg_flows(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(rows()),
        count=27091,
        model=model,
        request=request,
        observation=observation,
        oracle_name="ArgFlow",
        name="argument flow",
        plural="argument flow rows",
    )
    if native:
        call_chains(d)
