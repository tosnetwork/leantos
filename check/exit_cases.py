"""Observe continuation composition and dictionary dispatch via stack markers."""

import base64
import json

from cells.cases import bag
from slice_replay import replay


def rows():
    for k in range(16):
        for alt in (0, 1):
            for m in range(2 if k in (0, 1, 2, 3, 4, 5, 10, 11, 15) else 1):
                for gas in (*range(331), 1000):
                    yield k, alt, m, 0, gas
        if 3 <= k <= 5:
            for alt in (0, 1):
                for gas in (*range(331), 1000):
                    yield k, alt, 6, 0, gas
        if k <= 7 or k == 9:
            for m in range(2, 6 if k < 3 else 4):
                for gas in (*range(131), 1000):
                    yield k, 0, m, 0, gas
        if k >= 12:
            for i in range(1, 256 if k == 12 else 16384):
                yield k, 0, 0, i, 1000
                if i in (1, 255, 256, 8191, 8192, 16383):
                    for gas in (*range(251), 1000):
                        yield k, 1, 0, i, gas


def cont(body):
    return bytes([0x90 + len(body)]) + body


def program(k, alt, m, i):
    ret = b"\xdb\x30"
    other = b"\xdb\x31"
    leave = other if alt else ret
    body = cont(b"\x77" + leave)
    call = b"\xd8"
    jump = b"\xd9"
    end = b"\x79" + ret
    if k >= 12:
        if k == 12:
            op = bytes([0xF0, i])
        else:
            op = bytes([0xF1, ((k - 13) << 6) + (i >> 8), i & 255])
        apply = (jump if m else call) if k == 15 else b""
        return body + b"\xed\x53" + op + apply + end
    op = bytes([0xED, 0xF0 + k])
    if m == 6:
        saved = bytes([0xED, 0x40 + int(k != 3)])
        live = cont(b"\x78" + ret) + b"\xed\x50" + cont(b"\x79" + other) + b"\xed\x51"
        return body + op + saved + live + jump
    if m >= 2:
        if k < 3:
            return (b"", b"\x70", b"\x70" + body, body + b"\x70")[m - 2] + op
        return (b"" if m == 2 else b"\x70") + op
    if k < 3:
        # Prefill both slots to test the first definition winning.
        if m:
            body += cont(b"\x79" + ret) + b"\xed\xf2"
        return body + cont(b"\x78" + ret) + op + jump
    if k < 6:
        return body + op + (other if m else ret)
    if k < 8:
        return body + op + call + end
    if k == 8:
        return op + leave
    if k == 9:
        return body + op + b"\xa4" + end
    # Replace live c1 after installing c0 as the alternate return target.
    # Only SAMEALTSAVE should recover the old c1 when the captured body runs.
    prefix = body + b"\xed\x50" + op
    if m:
        return prefix + b"\xed\x41" + cont(b"\x78" + other) + b"\xed\x51" + jump
    return prefix + other


def request(row, version):
    k, alt, m, i, gas = row
    code = program(k, alt, m, i)
    data = bag([bytes([0, 2 * len(code)]) + code])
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
    k, alt, m, i, g = row
    return f"{key} 2023 {g} {k} {alt} {m} {i}\n"


def observation(row, status, gas, values):
    k, alt, m, i, budget = row
    if status == 14 and gas > budget and values == [gas]:
        return -14, gas, False, [str(gas)]
    if not 0 < gas <= budget:
        raise ValueError("exit gas")
    if 2 <= m <= 5:
        expected = 2 if m == 2 or m == 3 and k < 3 else 7
        if status != expected or values != [0]:
            raise ValueError("exit fault")
        return status, gas, False, ["0"]
    if status not in (0, 1):
        raise ValueError("exit status")
    if k >= 12:
        if status != alt or values[:2] != [i, 7]:
            raise ValueError("dictionary selector")
        resume = not alt and (k in (12, 13) or k == 15 and m == 0)
        if values[2:] != ([9] if resume else []):
            raise ValueError("dictionary return")
    elif k == 9:
        if status or values != [7, alt, 9]:
            raise ValueError("boolean return")
    elif len(values) > 3 or any(x not in (7, 8, 9) for x in values):
        raise ValueError("exit markers")
    return status, gas, True, list(map(str, values))


def exits(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(rows()),
        count=76204,
        model=model,
        request=request,
        observation=observation,
        oracle_name="ExitFlow",
        name="exit flow",
        plural="exit flow rows",
    )
