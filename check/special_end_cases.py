"""CF23 finalization for ordinary builders and all four exotic tags."""

import base64
import hashlib
import json

from builder_cases import NEW, STORE
from cells.cases import bag
from read_cases import cell
from slice_replay import replay, reproduce
from store_cases import leaves
from window_cases import TREE, VM

FLAG = (None, 0, -1, 1, (1 << 256) - 1)


def bits(data):
    return "".join(f"{v:08b}" for v in data)


def valid():
    yield bytes([2]) + bytes(range(32)), 0
    for mask in range(1, 8):
        count = mask.bit_count()
        for depth in (0, 1, 1023, 1024):
            hashes = b"".join(bytes([0x80 + i]) * 32 for i in range(count))
            depths = depth.to_bytes(2, "big") * count
            yield bytes([1, mask]) + hashes + depths, 0
    for r in (1, 2):
        children = b"".join(h for _, h in leaves(0xA0, r))
        yield bytes([2 + r]) + children + bytes(2 * r), r


def payloads():
    for n in range(1024):
        yield ("10" * 512)[:n], n % 5
    for kind in range(256):
        yield bits(bytes([kind])), 0
    for mask in range(256):
        yield bits(bytes([1, mask]) + bytes(34)), 0
    for data, r in valid():
        b = bits(data)
        yield b, r
        for j in range(5):
            if j == r:
                continue
            yield b, j
        yield b[:-1], r
        yield b + "1", r
        if data[0] == 1:
            for i in range(data[1].bit_count()):
                pos = len(data) - 2 * (1 + i)
                for depth in (1025, 65535):
                    yield (
                        bits(data[:pos] + depth.to_bytes(2, "big") + data[pos + 2 :]),
                        r,
                    )
        elif data[0] in (3, 4):
            for i in range(1, len(data)):
                yield bits(data[:i] + bytes([data[i] ^ 1]) + data[i + 1 :]), r


def rows():
    for b, r in payloads():
        for f in [1, 2]:
            yield 1000, 4, f, b, r
    for tag in range(5):
        # For tag 3 a null flag would duplicate the two nulls in tag 2.
        flags = range(int(tag == 3), len(FLAG)) if tag >= 3 else [0]
        for f in flags:
            data = [("", 0)]
            if tag == 4:
                data.extend((bits(a), r) for a, r in valid())
                data.extend([("1" * 1023, 4), ("00000000", 0)])
            for b, r in data:
                base = 80 if tag == 4 else 26
                edges = ([18, 36, 54] if tag == 4 else []) + [
                    base,
                    base + 50,
                    base + 500,
                    base + 505,
                    base + 550,
                ]
                for g in sorted({0, 1000, *(x - i for x in edges for i in (0, 1))}):
                    yield g, tag, f, b, r


def request(row, v):
    g, tag, f, b, r = row
    null = {"type": "null"}
    stack = (
        [null] * tag
        if tag < 3
        else [null if f == 0 else {"type": "int", "value": str(FLAG[f])}]
    )
    code = bytearray()
    if tag == 3:
        stack.insert(0, null)
    if tag == 4:
        head, kids = cell((b, r))
        raw = bag([head + bytes(range(1, r + 1)), *kids])
        stack.append({"type": "slice", "boc": base64.b64encode(raw).decode()})
        code.extend([NEW, STORE, 1])
    code.extend([0xCF, 0x23])
    return (
        json.dumps(
            {
                "code": base64.b64encode(
                    bag([bytes([0, 2 * len(code)]) + code])
                ).decode(),
                "stack": stack,
                "gas": {"limit": g, "max": g},
                "global_version": v,
            }
        )
        + "\n"
    )


def model(i, row):
    g, tag, f, b, r = row
    data = cell((b, r))[0][2:]
    hashes = b"".join(h for _, h in leaves(0xA0, r))
    return " ".join(map(str, [i, 2015, g, tag, f, len(b), r, *data, *hashes])) + "\n"


def result_cell(row, mask):
    _, _, f, b, r = row
    head, _ = cell((b, r))
    d1 = r + 8 * (f > 1) + 32 * mask
    children = b"".join(h for _, h in leaves(0xA0, r))
    raw = bytes([d1]) + head[1:] + bytes(2 * r) + children
    return "cell:" + hashlib.sha256(raw).hexdigest().upper()


def observation(row, status, gas, values):
    if status:
        if values != [gas if status == 14 else 0]:
            raise ValueError("ENDXC exception")
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    (mask,) = values
    if not 0 <= mask <= 7:
        raise ValueError("ENDXC mask")
    return 0, gas, True, [result_cell(row, mask)]


def discrepancy(row):
    g, tag, f, b, r = row
    if tag != 4 or f < 2:
        return False
    if 80 <= g < 580:
        return len(b) < 8 or int(b[:8], 2) not in (1, 2, 3, 4)
    return (
        g >= 630
        and r in (1, 2)
        and len(b) == 8 + 272 * r
        and int(b[:8], 2) == 2 + r
        and b[8 : 8 + 256 * r] == bits(b"".join(h for _, h in leaves(0xA0, r)))
        and "1" in b[-16 * r :]
    )


def check_gap(v, row, c, r, expected):
    empty = hashlib.sha256(bytes(2)).hexdigest().upper()
    if row[0] < 580:
        reference = (-14, 580, False, ["580"])
        other = {**c, "steps": 6, "gas_used": 630, "stack": ["630"]}
    else:
        reference = (8, 630, False, ["0"])
        other = {
            **c,
            "committed": True,
            "exit_code": 0,
            "gas_used": 585,
            "stack": [result_cell(row, 0)],
            "c4_hash": empty,
            "c5_hash": empty,
        }
    if (
        not discrepancy(row)
        or expected != reference
        or (c["exit_code"], c["gas_used"], c["committed"], c["stack"]) != expected
        or c["steps"] != 5
        or c["c4_hash"] is not None
        or c["c5_hash"] is not None
        or r != other
    ):
        raise ValueError((v, row, c, r, expected))


def special_ends(d, binary, native):
    all_rows = list(dict.fromkeys(rows()))
    known = [row for row in all_rows if discrepancy(row)]
    matched = [row for row in all_rows if not discrepancy(row)]
    if sum(row[0] < 580 for row in known) != 36:
        raise ValueError("ENDXC gas discrepancy count")
    args = {
        "model": model,
        "request": request,
        "observation": observation,
        "oracle_name": "SpecialEnd",
    }
    replay(
        d,
        binary,
        native,
        cases=matched,
        count=6896,
        name="ENDXC",
        plural="ENDXC rows",
        **args,
    )
    expected = replay(
        d,
        binary,
        False,
        cases=known,
        count=42,
        name="ENDXC differences",
        plural="ENDXC difference model rows",
        **args,
    )
    if native:
        reproduce(d, all_rows, known, expected, request, check_gap)
        print("OPEN ENDXC discrepancies 72 gas 12 depth v16 v17", TREE, VM)
