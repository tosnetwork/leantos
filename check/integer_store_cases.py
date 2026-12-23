"""CA/CB, CF00–CF0F and CF28–2B. Store signed or unsigned integers."""

import base64
import json

from arithmetic_cases import LIMIT
from builder_cases import NEW, STORE, source
from cells.cases import bag
from slice_replay import replay, reproduce
from store_cases import builder, digest, leaves
from window_cases import TREE, VM

OPS = (0xCA, 0xCB, *range(16), *range(0x28, 0x2C))
# Width field tags are null, -1, 0..258 and truncated.
SHORT = 261
NAN_WIDTH = 262


def widths(k):
    if k < 8:
        return range(258 - k % 2)
    if 0x28 <= k <= 0x2B:
        return [64 if k & 2 else 32]
    return range(1, 257)


def rows():
    for k in OPS:
        for w in widths(k):
            power = 1 << max(0, w - 1 + k % 2)
            low = 0 if k % 2 else -power
            for x in sorted({0, 1, -1, low - 1, low, power - 1, power}):
                if -LIMIT <= x < LIMIT:
                    yield k, 1000, 2, 1023 - w, w % 5, w + 2, x
            if w:
                for x in (0, power if power < LIMIT else -LIMIT):
                    yield k, 1000, 2, 1024 - w, w % 5, w + 2, x
            if w in (
                0,
                1,
                7,
                8,
                9,
                15,
                16,
                31,
                32,
                33,
                63,
                64,
                65,
                127,
                128,
                129,
                255,
                256,
                257,
            ):
                for x in (-LIMIT, LIMIT - 1, 0x12AB3456, -0x123456, 0x123456789ABCDEF):
                    yield k, 1000, 2, 7, 4, w + 2, x
        w = widths(k)[0]
        if k < 16 or k >= 0xCA:
            w = 8
        for t in (
            (0, 1, 10, 259, 260, NAN_WIDTH)
            if k < 8
            else [w + 2, SHORT]
            if k < 16 or k >= 0xCA
            else [w + 2]
        ):
            for tag in range(6 + int(k < 8)):
                if k < 8 and tag in (0, 1, 6) and t != 10:
                    continue
                yield k, 1000, tag, 0, 0, t, 0
        for tag, n, x in [
            (0, 0, 0),
            (2, 0, 0),
            (2, 1023, 0),
            (2, 1023, LIMIT - 1),
            (2, 0, LIMIT - 1),
            (3, 0, 0),
            (4, 0, 0),
            (5, 0, 0),
            (5, 1023, 0),
        ]:
            _, _, setup = program(k, tag, n, 1, w + 2, x)
            cost = 26 if 8 <= k < 16 else 18
            paid = 0
            boundaries = []
            for step in setup + [cost + 8]:
                paid += step
                boundaries.append(paid)
            for g in sorted(
                {
                    0,
                    *(
                        v - j
                        for v in [*boundaries, paid + 5, paid + 50]
                        for j in (0, 1)
                    ),
                }
            ):
                yield k, g, tag, n, 1, w + 2, x


def program(k, tag, n, r, t, x):
    code = bytearray()
    null = {"type": "null"}
    stack = []
    setup = []
    if tag < 2:
        stack = [null] * tag
    elif tag == 6:
        stack = [null, null]
    else:
        if k < 8 and t != NAN_WIDTH:
            stack.append(null if not t else {"type": "int", "value": str(t - 2)})
        if tag == 5:
            code.extend([0x83, 0xFF, 1])
            setup.extend([26, 18])
        else:
            stack.append(null if tag == 3 else {"type": "int", "value": str(x)})
        stack.append(null if tag == 4 else source(n, r))
        if tag != 4:
            code.extend([NEW, STORE])
            setup.extend([18, 18])
        if k < 16 and k & 2:
            code.append(1)
            setup.append(18)
        if t == NAN_WIDTH:
            code.extend([0x83, 0xFF])
            setup.append(26)
        elif k < 8:
            code.append(0x58)
            setup.append(18)
    if k < 0xCA:
        code.append(0xCF)
    code.append(k)
    if (k >= 0xCA or 8 <= k < 16) and t != SHORT:
        code.append(t - 3)
    return code, stack, setup


def request(row, v):
    k, g, tag, n, r, t, x = row
    code, stack, _ = program(k, tag, n, r, t, x)
    encoded = bag([bytes([0, 2 * len(code)]) + code])
    return (
        json.dumps(
            {
                "code": base64.b64encode(encoded).decode(),
                "stack": stack,
                "gas": {"limit": g, "max": g},
                "global_version": v,
            }
        )
        + "\n"
    )


def model(i, row):
    *args, x = row
    return (
        " ".join(map(str, [i, 2013, *args, *x.to_bytes(33, "little", signed=True)]))
        + "\n"
    )


def quiet(k):
    return k < 16 and bool(k & 4)


def observation(row, status, gas, values):
    if status:
        if values != [gas if status == 14 else 0]:
            raise ValueError("integer store error")
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    k, _, tag, n, r, t, x = row
    if tag not in (2, 5) or t - 2 not in widths(k):
        raise ValueError("integer store arguments")
    w = t - 2
    bits = ("10" * 512)[:n]
    refs = leaves(0xA0, r)
    if values[0]:
        if not quiet(k) or values[0] not in (-1, 1):
            raise ValueError("integer store quiet flag")
        if values[1:] != ([1, 0] if k & 2 else [0, 1]):
            raise ValueError("integer store restore")
        original = ["NaN" if tag == 5 else str(x), builder(n, r, digest(bits, refs))]
        return 0, gas, True, [original[i] for i in values[1:]] + [str(values[0])]
    if (
        tag != 2
        or n + w > 1023
        or len(values) != 1 + w + int(quiet(k))
        or (quiet(k) and values[-1] != 0)
    ):
        raise ValueError("integer store extent")
    payload = values[1 : 1 + w]
    if not set(payload) <= {0, 1}:
        raise ValueError("integer store payload")
    out = builder(n + w, r, digest(bits + "".join(map(str, payload)), refs))
    return 0, gas, True, [out] + (["0"] if quiet(k) else [])


def discrepancy(row):
    k, g, tag, n, _, t, x = row
    w = t - 2
    if tag not in (2, 5) or w not in widths(k):
        return False
    if tag == 2:
        if n + w <= 1023:
            return False
        if k % 2 and 0 <= x < 1 << w:
            return False
        if k % 2 == 0 and -(1 << w) <= 2 * x < 1 << w:
            return False
    elif quiet(k) and n + w <= 1023:
        return False
    _, _, steps = program(k, *row[2:])
    return g >= sum(steps) + (34 if 8 <= k < 16 else 26) + (5 if quiet(k) else 50)


def check_gap(v, row, c, r, expected):
    k, _, tag, n, _, t, _ = row
    if (
        not discrepancy(row)
        or (c["exit_code"], c["gas_used"], c["committed"], c["stack"]) != expected
    ):
        raise ValueError((v, row, c, expected))
    if quiet(k):
        if expected[0] != 0 or expected[3][-1] != "-1":
            raise ValueError("quiet store priority")
        other = {**c, "stack": c["stack"][:-1] + ["1"]}
    else:
        if expected[0] != (8 if n + t - 2 > 1023 else 5):
            raise ValueError("strict store priority")
        other = {**c, "exit_code": 4 if tag == 5 else 5}
    if r != other:
        raise ValueError((v, row, c, r))


def integer_stores(d, binary, native):
    all_rows = list(dict.fromkeys(rows()))
    known = [r for r in all_rows if discrepancy(r)]
    matched = [r for r in all_rows if not discrepancy(r)]
    args = {
        "model": model,
        "observation": observation,
        "request": request,
        "oracle_name": "IntegerStore",
    }
    replay(
        d,
        binary,
        native,
        cases=matched,
        count=36584,
        name="integer store",
        plural="integer store rows",
        **args,
    )
    expected = replay(
        d,
        binary,
        False,
        cases=known,
        count=4718,
        name="integer store errors",
        plural="integer store priority model rows",
        **args,
    )
    if native:
        reproduce(d, all_rows, known, expected, request, check_gap)
        print(
            "OPEN integer store discrepancies 9436 precedence and NaN v16 v17", TREE, VM
        )
