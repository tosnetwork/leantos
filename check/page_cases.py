"""CP0 code page selection and debug instructions with tracing disabled."""

import base64
import json

from cells.cases import bag
from slice_replay import replay


def rows():
    for opcode in range(512):
        if opcode == 496:
            continue
        for gas in range(77):
            yield opcode, 0, 0, gas
        if 240 <= opcode < 256:
            for gas in range(32):
                yield opcode, 5, 0, gas
            for missing in range(1, opcode - 238):
                for gas in (0, 25, 26, 75, 76):
                    yield opcode, 0, missing, gas
    for arg in range(65536):
        yield 496, 1, arg, 1000
    for tag, args in [
        (0, [0]),
        (1, [0, 1, 32767, 32768, 32769, 65535]),
        (2, [0, 1, 2, 3]),
        (3, [0]),
        (4, [0]),
    ]:
        for arg in args:
            for gas in range(103):
                yield 496, tag, arg, gas


def request(row, version):
    op, tag, arg, g = row
    raw = (0xFE00 + op).to_bytes(2, "big")
    stack = []
    if op == 496:
        if tag in (1, 2):
            n = (
                arg - 32768
                if tag == 1
                else [-32769, 32768, -(1 << 256), (1 << 256) - 1][arg]
            )
            stack.append({"type": "int", "value": str(n)})
        if tag == 3:
            stack.append({"type": "null"})
        if tag == 4:
            raw = b"\x83\xff" + raw
    if 240 <= op < 256:
        raw += b"\xff" * (op - 239 - arg)
    if tag != 5 and not (240 <= op < 256 and arg):
        raw += b"\x77"
    data = bag([bytes([0, 2 * len(raw)]) + raw])
    return (
        json.dumps(
            {
                "stack": stack,
                "gas": {"max": g, "limit": g},
                "global_version": version,
                "code": base64.b64encode(data).decode(),
            }
        )
        + "\n"
    )


def model(key, row):
    op, tag, arg, g = row
    x = arg
    if op < 256:
        x = max(op - 239, 0) - arg + int(tag != 5 and not arg)
    return f"{key} 2025 {op} {tag} {x} {g}\n"


def observation(row, status, gas, values):
    op, tag, arg, g = row
    if status == 14 and gas > g and values == [gas]:
        return -14, gas, False, [str(gas)]
    if not 0 < gas <= g:
        raise ValueError("code page gas")
    if op == 496:
        fault = (2, 0 if arg == 32768 else 6, 5, 7, 5)[tag]
    else:
        fault = 6 if op > 256 or arg else 0
    if status != fault:
        raise ValueError("code page exception")
    expected = [0] if fault else [] if tag == 5 else [7]
    if values != expected:
        raise ValueError("debug cursor or selector pop")
    return status, gas, not fault, list(map(str, values))


def pages(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(rows()),
        count=107414,
        model=model,
        request=request,
        observation=observation,
        oracle_name="Page",
        name="code page",
        plural="code page rows",
    )
