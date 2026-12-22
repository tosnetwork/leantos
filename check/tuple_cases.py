"""Codepage zero null and tuple instructions with typed native observations."""

import base64


def configurations():
    # Byte is the suffix of 6f, except 256 = PUSHNULL and 257 = ISNULL.
    # Shapes 0..5: tags, null, integer, empty stack, null update, nulls.
    yield 256, 0, 0, 0
    for shape in range(4):
        yield 257, 0, 0, shape
    for byte in (*range(142), *range(160, 168), *range(176, 256)):
        yield byte, 0, 0, 3
        if byte >= 176:
            for size in [2, 4]:
                yield byte, size, 0, 0
            yield byte, 0, 0, 2
        elif byte >= 160:
            for size in (1, 2):
                for value in (0, 1, 2):
                    yield byte, size, value, 0
                yield byte, size, 0, 1
        else:
            k = byte // 16 if byte < 128 else byte - 128
            for arg in [0, 1, 3, 15, 254, 255, 256] if 128 <= byte < 136 else [0]:
                i = byte % 16 if byte < 128 else arg
                limit = 254 if byte == 128 else 255
                for n in sorted({0, 2, min(limit, i), min(limit, i + 1)}):
                    if byte < 16 and n == 0:
                        # Already covered by the empty stack, including TUPLE 0.
                        continue
                    yield byte, n, arg, 0
                    if k in (5, 7, 12):
                        yield byte, n, arg, 4
                if k:
                    for shape in (1, 2):
                        yield byte, 0, arg, shape
                    if k == 7:
                        yield byte, 0, arg, 5
    for byte in (136, 139, 140, 141):
        for n in (254, 255):
            yield byte, n, 0, 0


def tuple_rows():
    for byte, n, arg, shape in configurations():
        base = 18 if byte >= 256 else 26
        budgets = {1000}
        if byte in (0x03, 0x23, 0x52, 0x73, 0x80, 0x87, 0x8C, 0x8D, 0xA7, 256, 257):
            budgets.update([base - 1, base, base + 4, base + 5, base + 49, base + 50])
            for cost in (n, n + 1, 3, 4):
                budgets.update(
                    [base + cost - 1, base + cost, base + cost + 4, base + cost + 5]
                )
        for gas in sorted(budgets):
            yield 1024 + byte, n, arg, shape, 0, gas


def number(x):
    return {"type": "int", "value": str(x)}


def nested(size, depth, prefix=0):
    if not depth:
        return number(prefix)
    return {
        "type": "tuple",
        "items": [nested(size, depth - 1, prefix * 4 + i) for i in range(size)],
    }


def tuple_context(row, version):
    op, n, arg, shape, _, gas = row
    byte = op - 1024
    code = bytes([109 + byte - 256]) if byte >= 256 else bytes([111, byte])
    raw = (
        bytes.fromhex("b5ee9c720101010100")
        + bytes([len(code) + 2, 0, 0, 2 * len(code)])
        + code
    )
    null = {"type": "null"}
    if shape == 3 or byte == 256:
        stack = []
    elif 160 <= byte < 168:
        stack = ([number(777)] if n == 2 else []) + [
            null if shape == 1 else number(arg)
        ]
    else:
        k = byte // 16 if byte < 128 else byte - 128
        if k == 0:
            stack = [number(j) for j in range(n)]
        else:
            depth = 3 if 192 <= byte < 256 else 2 if 176 <= byte < 192 else 1
            stack = [
                null
                if shape in (1, 5)
                else number(777)
                if shape == 2
                else nested(n, depth)
            ]
            if k in (5, 7, 12):
                stack.append(null if shape >= 4 else number(777))
        if 128 <= byte < 136:
            stack.append(number(arg))
    return {
        "code": base64.b64encode(raw).decode(),
        "global_version": version,
        "stack": stack,
        "gas": {"max": gas, "limit": gas},
    }


def tuple_text(tokens):
    stack = []
    items = None
    for t in tokens:
        if t == 1002:
            if items is not None:
                raise ValueError("nested output tag")
            items = []
        elif t == 1003:
            if items is None:
                raise ValueError("unexpected close")
            stack.append("(" + " ".join(items) + ")")
            items = None
        else:
            if t > 1001:
                raise ValueError(t)
            (stack if items is None else items).append(
                {1000: "null", 1001: "-1"}.get(t, str(t))
            )
    if items is not None:
        raise ValueError("unterminated tuple")
    return stack
