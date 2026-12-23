"""D4, D748, D74C–D74F, D760–D762 over ordinary slices with distinct children."""

import base64
import hashlib
import json

from slice_cases import bag, samples
from slice_replay import replay


def rows():
    for k in (0xD4, 0x48, 0x4C, 0x4D, 0x4E, 0x4F, 0x60, 0x61, 0x62):
        dyn = k in (0x48, 0x62)
        for g in (0, 17, 18, 22, 23, 25, 26, 30, 31, 67, 68, 75, 76, 1000):
            data = [None, False, ("", 0), ("01", 4)]
            if g == 1000:
                data += list(samples()) + [
                    (str(b) * n + str(1 - b), r)
                    for b in (0, 1)
                    for n in (0, 1, 7, 8, 63, 64, 255, 256, 1022)
                    for r in range(5)
                ]
            for a in dict.fromkeys(data):
                for t in range(9) if dyn and a is not None else [0]:
                    yield k, g, a, t


def cell(a):
    bits, r = a
    n = len(bits)
    s = bits + ("1" + "0" * (7 - n % 8) if n % 8 else "")
    head = bytes([r, n // 8 + len(s) // 8]) + bytes(
        int(s[i : i + 8], 2) for i in range(0, len(s), 8)
    )
    kids = [bytes([0, 2, 0xA0 + i]) for i in range(r)]
    return head, kids


def stack(a, t):
    out = []
    if a is False:
        out.append({"type": "null"})
    elif a is not None:
        head, kids = cell(a)
        out.append(
            {
                "type": "slice",
                "boc": base64.b64encode(
                    bag([head + bytes(range(1, len(kids) + 1)), *kids])
                ).decode(),
            }
        )
    if t:
        out.append({"type": "null"} if t == 1 else {"type": "int", "value": str(t - 3)})
    return out


def request(row, version):
    k, g, a, t = row
    code = bytes([0, 2, 0xD4]) if k == 0xD4 else bytes([0, 4, 0xD7, k])
    return (
        json.dumps(
            {
                "code": base64.b64encode(bag([code])).decode(),
                "stack": stack(a, t),
                "gas": {"limit": g, "max": g},
                "global_version": version,
            }
        )
        + "\n"
    )


def model(i, row):
    k, g, a, t = row
    tag = 0 if a is None else 1 if a is False else 2
    bits, refs = a or ("", 0)
    return " ".join(map(str, [i, 2006, k, g, tag, t, refs, len(bits), *bits])) + "\n"


def observation(row, status, gas, values):
    if status:
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    k, _, a, _ = row
    bits, r = a
    head, kids = cell(a)
    hashes = [hashlib.sha256(kid).digest() for kid in kids]
    first, *window = values
    load = k == 0xD4
    run = k in (0x60, 0x61, 0x62)
    if run:
        result = [str(first)]
    else:
        if not 0 <= first < r:
            raise ValueError((row, values))
        result = ["cell:" + hashes[first].hex().upper()]
    if load or run:
        lo, hi, start, end = window
        if not (0 <= lo <= hi == len(bits) and 0 <= start <= end == r):
            raise ValueError((row, values))
        digest = (
            hashlib.sha256(head + bytes(2 * r) + b"".join(hashes)).hexdigest().upper()
        )
        result.append(f"slice:{digest}:{lo}-{hi}:{start}-{end}")
    elif window:
        raise ValueError((row, values))
    return 0, gas, True, result


def reads(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(rows()),
        count=4451,
        model=model,
        observation=observation,
        request=request,
        oracle_name="Reads",
        name="read",
        plural="reads",
    )
