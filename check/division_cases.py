"""A9 and B7A9 quotient and remainder operations on signed TVM integers."""

import base64
import json

from cells.cases import bag
from slice_replay import replay

L = 1 << 256
OPS = (0, 2, 3, 8, 10, 11, 12, 13, 0, 2, 8, 10, 12)


def operands(k, f, x, y, z, w, s):
    op = OPS[k]
    args = [x]
    if op in (8, 10, 11):
        args.append(y)
    if f < 4:
        args.append(w)
    if op in (0, 8, 12, 13):
        args.append(z)
    if op in (2, 10, 12):
        args.append(s)
    return args


def rows():
    # Cross the 0xfe / 0xff high-byte boundary in the 65-byte numerator.
    # Odd divisors expose a wrong sign through the quiet remainder even
    # when the quotient overflows. Include both loud instruction forms.
    for k in (6, 7, 12):
        for f in range(3):
            for x, w in ((-L, -L), (-L, -1), (-L, 0), (1 - L, -L)):
                for z in (-3, 3, -5, 5, 1 - L, L - 1):
                    yield k, f, 3, x, 1, z, w, 256, 200
    for k, op in enumerate(OPS):
        imm = op in (3, 11, 13)
        cost = 34 if k >= 8 or imm else 26
        shift = op not in (0, 8)
        for f in range(16):
            samples = [
                (7, 3, 2, -1),
                (-7, 3, 2, -1),
                (7, -3, -2, 1),
                (-7, -3, -2, 1),
                (0, 0, 0, 0),
                (1, 1, -1, -1),
                (-1, -1, 1, 1),
                (L - 1, L - 1, L - 1, L - 1),
                (-L, -L, -L, -L),
                (-L, 1, -1, 0),
                (L - 1, 2, 1, 1),
                (-L, -L, 1, L - 1),
                (-L, 2, -3, 1),
                (L - 1, 3, 0, 1),
                (1 << 128, -(1 << 128), 3, -1),
            ]
            base = (7, 3, 2, -1)
            for x, y, z, w in samples:
                for s in [1, 3, 255, 256] if shift else [0]:
                    yield k, f, 3, x, y, z, w, s, 200
            if shift:
                for s in range(1, 257) if imm else [-1, 0, 257]:
                    yield k, f, 3, *base, s, 200
                    if s in (-1, 257):
                        yield k, f, 2, *base, s, 200
            for t in range(4):
                for g in (
                    0,
                    cost - 1,
                    cost,
                    cost + 4,
                    cost + 5,
                    cost + 49,
                    cost + 50,
                    200,
                ):
                    yield k, f, t, *base, 1 if shift else 0, g


def request(row, v):
    k, f, t, x, y, z, w, s, g = row
    op = OPS[k]
    code = (bytes([183]) if k >= 8 else b"") + bytes([169, 16 * op + f])
    if op in (3, 11, 13):
        code += bytes([s - 1])
    args = operands(k, f, x, y, z, w, s) if t else []
    stack = [{"type": "int", "value": str(i)} for i in args]
    if t in (1, 2):
        stack[-1 if t == 1 else 0] = {"type": "null"}
    return (
        json.dumps(
            {
                "code": base64.b64encode(
                    bag([bytes([0, len(code) * 2]) + code])
                ).decode(),
                "global_version": v,
                "stack": stack,
                "gas": {"max": 200, "limit": g},
            }
        )
        + "\n"
    )


def expected(row):
    k, f, t, x, y, z, w, s, g = row
    op = OPS[k]
    quiet = k >= 8
    cost = 34 if quiet or op in (3, 11, 13) else 26
    mode = f // 4
    vals = []
    if f % 4 == 3:
        e = 6
    elif not t:
        e = 2
    elif t == 1:
        e = 7
    elif (s < 0 or s > 256) and not quiet:
        e = 5
    elif t != 3:
        e = 7
    else:
        e = 0
        d = 1 << max(0, s) if op in (2, 3, 10, 11) else z
        if not d or not 0 <= s <= 256:
            vals = ["NaN"] * (2 if mode in (0, 3) else 1)
        else:
            a = x * (y if op in (8, 10, 11) else (1 << s) if op in (12, 13) else 1)
            a += w if not mode else 0
            q, r = divmod(a if d > 0 else -a, abs(d))
            if (f % 4 == 1 and r * 2 >= abs(d)) or (f % 4 == 2 and r):
                q += 1
            if mode != 2:
                vals.append(str(q) if -L <= q < L else "NaN")
            if mode != 1:
                vals.append(str(a - q * d))
        if "NaN" in vals and not quiet:
            e = 4
    gas = cost if g < cost else cost + (50 if e else 5)
    if gas > g:
        return -14, gas, False, [str(gas)]
    return e, gas, not e, ["0"] if e else vals


def unique():
    return list({request(r, 16): r for r in rows()}.values())


def model(i, row):
    k, f, t, x, y, z, w, s, g = row
    data = b"".join(a.to_bytes(33, "little", signed=True) for a in (x, y, z, w))
    return " ".join(map(str, [i, 2034, k, f, t, s + 1, g, *data])) + "\n"


def observation(row, status, gas, values):
    if status:
        stack = list(map(str, values))
    else:
        if len(values) not in (33, 66):
            raise ValueError("division result width")
        stack = []
        for i in range(0, len(values), 33):
            v = int.from_bytes(bytes(values[i : i + 33]), "little", signed=True)
            stack.append("NaN" if v == L else str(v))
    obs = (-14 if status == 14 else status, gas, status == 0, stack)
    if obs != expected(row):
        raise ValueError(("division", row, obs, expected(row)))
    return obs


def divisions(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=unique(),
        count=27544,
        model=model,
        observation=observation,
        request=request,
        oracle_name="Division",
        name="division",
        plural="division rows",
    )
