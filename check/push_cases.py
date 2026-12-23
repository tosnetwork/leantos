"""Codepage zero cell, slice and continuation literals, 88 through 9F."""

import base64
import json

from cells.cases import bag
from slice_replay import replay
from store_cases import digest, leaves


def rows():
    for k in (0x88, 0x89, 0x8A):
        for r in (0, 1):
            yield bytes([k]), r, 1000
    for k, header, extra, sizes, refs in (
        (0x8B, 12, 4, 16, range(1)),
        (0x8C, 15, 1, 32, range(1, 5)),
        (0x8D, 18, 6, 128, range(5)),
    ):
        for n in range(sizes):
            width = extra + 8 * n
            for r in refs:
                code = (k << (header - 8)) + (r - int(k == 0x8C)) * sizes + n
                for length in sorted({-1, 0, 1, 2, width // 2, width - 2, width - 1}):
                    if length >= width:
                        continue
                    b = ("10101101" * 128)[: max(0, length)]
                    payload = (b + "1" if length >= 0 else "").ljust(width, "0")
                    field = f"{code:0{header}b}" + payload
                    raw = int(field, 2).to_bytes(len(field) // 8, "big")[:127]
                    yield raw, r, 1000
                    if length == 0:
                        for cut in (1, 2, len(raw) - 1):
                            yield raw[:cut], r, 1000
                        for missing in range(r):
                            yield raw, missing, 1000
    for short in (True, False):
        for n in range(16 if short else 128):
            for r in range(1 if short else 4):
                head = (
                    bytes([0x90 + n])
                    if short
                    else (0x8E00 + 128 * r + n).to_bytes(2, "big")
                )
                body = bytes(0x70 + i % 11 for i in range(n))
                raw = (head + body)[:127]
                yield raw, r, 1000
                for cut in (1, len(raw) - 1):
                    if cut:
                        yield raw[:cut], r, 1000
                for missing in range(r):
                    yield raw, missing, 1000
                if n >= r and len(head) + n < 127:
                    yield head + bytes([0x88]) * r + body[r:] + b"\xd8", r, 3000
    for code, r, edges in (
        ("88", 1, [18, 23]),
        ("89", 1, [18, 118, 123]),
        ("8a", 1, [18, 118, 123]),
        ("8ad8", 1, [18, 118, 136, 154, 159, 164]),
        ("8b04", 0, [22, 27]),
        ("8c01", 1, [25, 30]),
        ("8d0020", 0, [28, 33]),
        ("8e00", 0, [26, 31]),
        ("90", 0, [18, 23]),
        ("8e8188d8", 1, [26, 44, 62, 67, 72]),
        ("9173d8", 0, [18, 36, 54, 59, 64]),
        ("88", 0, [18, 68]),
        ("89", 0, [18, 68]),
        ("8a", 0, [18, 68]),
        ("8b", 0, [22, 72]),
        ("8c01", 0, [25, 75]),
        ("8d00", 0, [28, 78]),
        ("8e", 0, [26, 76]),
        ("91", 0, [18, 68]),
    ):
        for g in sorted({0, 1000, *(x - i for x in edges for i in (0, 1))}):
            yield bytes.fromhex(code), r, g


def request(row, v):
    code, r, g = row
    head = bytes([r, 2 * len(code)]) + code + bytes(range(1, r + 1))
    data = bag([head, *[bytes([0, 2, 0x71 + i]) for i in range(r)]])
    return (
        json.dumps(
            {
                "stack": [],
                "gas": {"limit": g, "max": g},
                "global_version": v,
                "code": base64.b64encode(data).decode(),
            }
        )
        + "\n"
    )


def model(i, row):
    code, r, g = row
    return " ".join(map(str, [i, 2016, g, r, len(code), *code])) + "\n"


def observation(row, status, gas, values):
    if status:
        if status not in (6, 14) or values != [gas if status == 14 else 0]:
            raise ValueError("push fault")
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    code, r, _ = row
    k = code[0]
    children = leaves(0x71, r)
    tag, *fields = values
    if tag == 0 and k == 0x88 and not fields:
        stack = ["cell:" + children[0][1].hex().upper()]
    elif tag == 1 and k == 0x89 and not fields:
        stack = [f"slice:{children[0][1].hex().upper()}:0-8:0-0"]
    elif tag == 3 and 0x8B <= k <= 0x8D:
        head, end, count = fields
        bits = "".join(f"{x:08b}" for x in code)
        if (
            head != {0x8B: 12, 0x8C: 15, 0x8D: 18}[k]
            or count != r
            or not head <= end < len(bits)
        ):
            raise ValueError("push bounds")
        root = digest(bits, children).hex().upper()
        stack = [f"slice:{root}:{head}-{end}:0-{count}"]
    elif tag == 4 and (k == 0x8A or k >= 0x8E):
        saved, *body = fields
        expected = b"\x71" if k == 0x8A else code[1 if k >= 0x90 else 2 :]
        if bytes(body) != expected or saved != (0 if k == 0x8A else r):
            raise ValueError("push continuation")
        stack = ["cont:vmc_std:nargs=-1:save=none:stack=[]"]
    elif tag == 5 and code[-1] == 0xD8 and (k == 0x8A or k >= 0x8E):
        stack = []
        for x in fields:
            if 0 <= x <= 10:
                stack.append(str(x))
            elif 256 <= x < 256 + r:
                stack.append("cell:" + children[x - 256][1].hex().upper())
            else:
                raise ValueError("CALLX token")
    else:
        raise ValueError("push result")
    return 0, gas, True, stack


def pushes(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(dict.fromkeys(rows())),
        count=10605,
        model=model,
        request=request,
        observation=observation,
        oracle_name="DataPush",
        name="data push",
        plural="data push rows",
    )
