"""CP0 continuation argument binding, slice conversion and return stack split."""

import base64
import json

from arg_flow_cases import ABSENT, ALL, LOW, NULL, literal
from cells.cases import bag

HIGH = 260
RETURN = (1, 2)
BLESS = (5, 6, 7)


def request(row, version):
    k, p, r, m, n, gas = row
    stack = [{"type": "int", "value": str(100 + i)} for i in range(min(n, 255))]
    # The native harness accepts at most 255 initial items.
    code = b"".join(literal(100 + i) for i in range(255, n))
    if k not in RETURN and m != 1:
        if k in BLESS:
            code += b"\x8b\x17\x78"  # PUSHSLICE containing PUSHINT 7
        else:
            code += b"\x91\x77"
            if m == 2:
                code += b"\xec\x01"
    if k in (0, 7):
        code += bytes([0xEC if k == 0 else 0xEE, p * 16 + (15 if r == ALL else r)])
    elif k == 1:
        code += bytes([0xED, p])
    else:
        for x in {2: [p], 3: [p, r], 4: [r], 5: [], 6: [p, r]}[k]:
            if x != ABSENT:
                code += b"\x81\x01\x00" if x == HIGH else literal(x)
        code += bytes([0xED, {2: 16, 3: 17, 4: 18, 5: 30, 6: 31}[k]])
    code += b"\x68" if k in RETURN else b"\xd9"
    return (
        json.dumps(
            {
                "stack": stack,
                "global_version": version,
                "gas": {"limit": gas, "max": gas},
                "code": base64.b64encode(
                    bag([bytes([0, 2 * len(code)]) + code])
                ).decode(),
            }
        )
        + "\n"
    )


def shapes(k):
    vals = [0, 1, 2, 15, 32, 33, 254, 255, ALL, LOW, NULL, HIGH]
    if k in (0, 7):
        for p in range(16):
            for r in [*range(15), ALL]:
                yield p, r
    elif k in (1, 2):
        for p in range(16) if k == 1 else vals:
            yield p, ALL
    elif k in (3, 6):
        for p in vals:
            for r in vals:
                yield p, r
    elif k == 4:
        for r in vals:
            yield 0, r
    else:
        yield 0, ALL


def rows():
    for k in range(8):
        if k in (2, 3, 4, 6):
            yield k, ABSENT, ABSENT, 1, 0, 2000
        modes = [0] if k in RETURN else [0, 1] if k in BLESS else [0, 1, 2]
        for p, r in shapes(k):
            for m in modes:
                depths = {0, 1, 4, 15, 16, 34}
                if p <= 255:
                    depths.update([max(p - 1, 0), p, p + 1])
                    if r <= 255 and p + r <= 256:
                        depths.update([max(p + r - 1, 0), p + r, p + r + 1])
                if p == 0 and r in (33, ALL) or k in RETURN:
                    depths.update([31, 32, 33, 35, 255])
                for n in sorted(depths):
                    yield k, p, r, m, n, 2000
                    if (
                        (p, r)
                        in [
                            (0, ALL),
                            (1, ALL),
                            (1, 1),
                            (2, 1),
                            (0, 0),
                            (NULL, HIGH),
                            (33, 33),
                            (0, 33),
                            (255, ALL),
                        ]
                        and n in (0, 4, 34, 66, 255)
                        and (n != 255 or p == 255)
                    ):
                        for gas in range(221):
                            yield k, p, r, m, n, gas


def model(i, row):
    return " ".join(map(str, [i, 2027, *row])) + "\n"


def expected_stack(row):
    k, p, r, m, n, _ = row
    if p == ABSENT or (k == 4 and m == 1 and n == 0):
        return 2, [0]
    if r == NULL:
        return 7, [0]
    if r > ALL:
        return 5, [0]
    if p == NULL:
        return 7, [0]
    if p >= ALL:
        return 5, [0]
    if p + (m == 1) > n:
        return 2, [0]
    if m == 1:
        return 7, [0]
    xs = list(range(100, 100 + n))
    if k in RETURN:
        return 0, xs + [p]
    copied = xs[n - p :]
    left = xs[: n - p]
    if m == 2:
        if p > 1:
            return 3, [0]
        if r < 1 - p:
            return 2, [0]
        r = 1 - p
    if r == ALL:
        r = len(left)
    if r > len(left):
        return 2, [0]
    return 0, copied + left[len(left) - r :] + [7]


def observation(row, status, gas, values):
    if status == 14 and gas > row[-1] and values == [gas]:
        return -14, gas, False, [str(gas)]
    if not 0 < gas <= row[-1] or (status, values) != expected_stack(row):
        raise ValueError("closure status, stack or gas")
    return status, gas, status == 0, list(map(str, values))


def closures(d, binary, native):
    from slice_replay import replay

    replay(
        d,
        binary,
        native,
        cases=list(rows()),
        count=79022,
        model=model,
        request=request,
        observation=observation,
        oracle_name="ClosureFlow",
        name="closure flow",
        plural="closure flow rows",
    )
