"""Control registers with observable continuation, cell and tuple values."""

import base64
import hashlib
import json

from cells.cases import bag
from slice_replay import replay

REGS = (0, 1, 2, 3, 4, 5, 7)
MANY = (12, 13)
SAVE = (5, 6, 7, 8)
SET = (2, 3, 4, 11)
LOAD = (0, 9)


def shapes(k):
    if k in MANY:
        for mask in range(256):
            for i in REGS:
                yield i, mask, 0
            yield 0, mask, 2
            yield 0, mask, 3
        return
    for i in REGS:
        yield i, 0, 0
        if k == 8:
            yield i, 0, 1
        if k in (*SET, 1, 5, 10):
            yield i, 0, 1
            yield i, 0, 2
        if k in (2, 11):
            yield i, 0, 3
    if k in (9, 10, 11):
        for i in (6, *range(8, 18)):
            yield i, 0, 4


def rows():
    for k in range(14):
        for i, mask, mode in shapes(k):
            budgets = {1000}
            if k in MANY:
                if mask in (0, 64, 191):
                    budgets.update(range(370))
            elif i in (0, 1, 4, 7, 6, 17) and (not mode or i in (1, 7, 6, 17)):
                budgets.update(range(365 if not mode or k == 8 else 154))
            for gas in sorted(budgets):
                yield k, i, mask, mode, gas


def push(i):
    return bytes([0xED, 0x40 + i])


def pop(i):
    return bytes([0xED, 0x50 + i])


def literal(x):
    return bytes([0x70 + x]) if x < 11 else bytes([0x81, 0, x])


def cont(body):
    return bytes([0x90 + len(body)]) + body


def request(row, version):
    k, i, mask, mode, gas = row
    if k < 9:
        op = bytes([0xED, 0x40 + k * 16 + i])
    elif k < 12:
        op = literal(i) + bytes([0xED, 0xE0 + k - 9])
    elif k == 12:
        op = bytes([0xED, 0xE3, mask])
    else:
        op = literal(mask) + b"\xed\xe4"

    refs = []

    def value(alt=False):
        if i <= 3:
            return cont(bytes([0x78 if alt else 0x77, 1, 0xD9]))
        if i == 7:
            return b"\x71\x6f\x01" if alt else b"\x6f\x00"
        refs.append(b"\x00\x02\xab" if alt else b"\x00\x00")
        return b"\x88"

    # The reader jumps to the original c0 after exposing the register.
    read = b"\xd9" if i < 4 else (b"\x6f\x88" if i == 7 else b"") + b"\x01\xd9"
    reader = cont(push(i) + read)
    dest = int(k in (4, 7) or k == 8 and mode == 1)
    prefix = push(0)
    if mode == 4:
        code = b"\x70" * (k - 9) + op
    elif mode == 2:
        code = op
    elif mode == 3:
        code = (b"" if k in MANY else b"\x71") + b"\x70" + op
    elif mode == 1 and k != 8:
        code = b"\x70" + (reader if k in (2, 11) else b"") + op
    elif k in (6, 7, 8) and i == dest:
        # The saved value is the destination itself. Exercise its initial quit.
        code = op + push(i) + b"\xd9"
    elif k in LOAD:
        code = prefix + value(True) + pop(i) + op + read
    elif k in (1, 10) or k == 5 and i == 0:
        code = prefix + value() + op + push(i) + read
    elif k in (2, 11):
        code = prefix + value() + reader + op + value(True) + pop(i) + b"\xd9"
    elif k in MANY:
        code = prefix + value() + pop(i) + reader + op + value(True) + pop(i) + b"\xd9"
    else:
        code = prefix + reader + pop(dest)
        if k in SET:
            code += value() + op + push(dest) + value(True) + pop(i)
        else:
            code += value() + pop(i)
            if k == 5:
                code += value(True) + op + push(dest)
            else:
                code += op + push(dest) + value(True) + pop(i)
        code += b"\xd9"
    data = bag(
        [
            bytes([len(refs), 2 * len(code)]) + code + bytes(range(1, len(refs) + 1)),
            *refs,
        ]
    )
    return (
        json.dumps(
            {
                "stack": [],
                "gas": {"max": gas, "limit": gas},
                "global_version": version,
                "code": base64.b64encode(data).decode(),
            }
        )
        + "\n"
    )


def model(key, row):
    k, i, mask, mode, gas = row
    return f"{key} 2022 {gas} {k} {i} {mask} {mode}\n"


EMPTY, MARK = (
    hashlib.sha256(x).hexdigest().upper() for x in (bytes(2), bytes.fromhex("0002ab"))
)


def observation(row, status, gas, values):
    k, i, _, mode, budget = row
    if status == 14 and gas > budget and values == [gas]:
        return -14, gas, False, [str(gas)]
    if not 0 < gas <= budget:
        raise ValueError("register gas")
    if status in (2, 5, 7) and values == [0]:
        return status, gas, False, ["0"]
    dest = int(k == 7 or k == 8 and mode == 1)
    if k in (6, 7, 8) and i == dest:
        if status != dest or values:
            raise ValueError("self-save")
        return status, gas, True, []
    first = 7 if i < 4 else 0 if i == 7 else 10
    if status or values not in ([first], [first + 1]):
        raise ValueError("register marker")
    v = values[0]
    return 0, gas, True, ["cell:" + (EMPTY if v == 10 else MARK) if v >= 10 else str(v)]


def check_commit(row, obs, native):
    for i in (4, 5):
        expected = None
        if obs[2]:
            expected = MARK if row[1] == i and obs[3] == ["cell:" + MARK] else EMPTY
        if native[f"c{i}_hash"] != expected:
            raise ValueError(("register commitment", row, i, expected, native))


def registers(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(rows()),
        count=48926,
        model=model,
        request=request,
        observation=observation,
        check_native=check_commit,
        oracle_name="Register",
        name="control register",
        plural="control register rows",
    )
