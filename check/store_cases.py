"""CC, CD and CF10–1F. Check stack order and representation hashes."""

import base64
import hashlib
import json

from builder_cases import NEW, STORE, source
from cells.cases import bag
from read_cases import cell
from slice_replay import replay, reproduce
from window_cases import TREE, VM

OPS = (0xCC, 0xCD, *range(0x10, 0x20))
SWAP = 1


def flags(k):
    mode = {0xCC: 0, 0xCD: 5}.get(k, k & 15)
    return mode & 3, bool(mode & 4), bool(mode & 8)


def program(k, tag, n, r, x, y):
    kind, reverse, _ = flags(k)
    code = bytearray()
    null = {"type": "null"}
    stack = []
    if tag <= 2:
        stack = [null] * tag
    else:
        if tag != 6:
            src = source(x, y, True)
            if kind == 0:
                src = {**src, "type": "cell"}
            stack.append(null if tag == 4 else src)
        stack.append(null if tag == 5 else source(n, r))
        if tag != 5:
            code.extend([NEW, STORE])
        if tag != 6:
            if kind & 1 and tag != 4:
                code.extend([SWAP, NEW, STORE])
                if not reverse:
                    code.append(SWAP)
            elif reverse:
                code.append(SWAP)
    return code, stack


def request(row, v):
    k, g, tag, n, r, x, y = row
    code, stack = program(k, tag, n, r, x, y)
    if k < 0x20:
        code.append(0xCF)
    code.append(k)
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


def rows():
    for k in OPS:
        for tag in range(7):
            bounds = [(0, 0, 0, 0)]
            if tag == 3:
                bounds += [(1023, 3, 1, 1), (1022, 3, 1, 1), (0, 4, 0, 1)]
            for n, r, x, y in bounds:
                setup, _ = program(k, tag, n, r, x, y)
                paid = 18 * len(setup) + (18 if k >= 0xCC else 26)
                edges = [18 * i for i in range(1, len(setup) + 1)]
                edges += [paid, paid + 5, paid + 50, paid + 500, paid + 505]
                for g in sorted({0, 1000, *(v - j for v in edges for j in (0, 1))}):
                    yield k, g, tag, n, r, x, y
        for n in (0, 1, 7, 8, 9, 255, 256, 511, 512, 1022, 1023):
            for r in range(5):
                for x in sorted({0, 1, 1023 - n, 1023, min(1023, 1024 - n)}):
                    for y in range(5):
                        yield k, 1000, 3, n, r, x, y


def model(i, row):
    return " ".join(map(str, [i, 2012, *row])) + "\n"


def digest(bits, children):
    head, _ = cell((bits, len(children)))
    depths = b"".join(depth.to_bytes(2, "big") for depth, _ in children)
    return hashlib.sha256(head + depths + b"".join(h for _, h in children)).digest()


def leaves(base, count):
    return [(0, hashlib.sha256(bytes([0, 2, base + i])).digest()) for i in range(count)]


def builder(n, r, h):
    return f"builder:{n}:{r}:{h.hex().upper()}"


def observation(row, status, gas, values):
    if status:
        if values != [gas if status == 14 else 0]:
            raise ValueError("store exception")
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    k, _, tag, n, r, x, y = row
    kind, rev, quiet = flags(k)
    link = kind < 2
    a, b = (n, r + 1) if link else (n + x, r + y)
    left, right = ("10" * 512)[:n], ("01" * 512)[:x]
    children, extra = leaves(0xA0, r), leaves(0xB0, y)
    src = digest(right, extra)
    if tag != 3:
        raise ValueError("store input")
    if a > 1023 or b > 4:
        if not quiet or values != ([1, 0, -1] if rev else [0, 1, -1]):
            raise ValueError("store restore")
        item = builder(x, y, src)
        if kind == 0:
            item = "cell:" + src.hex().upper()
        if kind == 2:
            item = f"slice:{src.hex().upper()}:0-{x}:0-{y}"
        inputs = [item, builder(n, r, digest(left, children))]
        return 0, gas, True, [inputs[i] for i in values[:2]] + ["-1"]
    if values != [3 if link else 2, a, b] + ([0] if quiet else []):
        raise ValueError("store result")
    if link:
        out = digest(left, children + [(int(y != 0), src)])
    else:
        out = digest(left + right, children + extra)
    return 0, gas, True, [builder(a, b, out)] + (["0"] if quiet else [])


def changed(row):
    k, g, tag, _, r, x, y = row
    return (
        k in (0x19, 0x1D)
        and tag == 3
        and r == 4
        and (x or y)
        and g >= (139 if k == 0x19 else 121)
    )


def check_gap(v, row, c, r, expected):
    k, *_ = row
    if (
        not changed(row)
        or (c["exit_code"], c["gas_used"], c["committed"], c["stack"]) != expected
    ):
        raise ValueError((v, row, c, expected))
    stack = c["stack"].copy()
    stack[int(k == 0x1D)] = builder(0, 0, digest("", []))
    if r != {**c, "stack": stack} or c == r:
        raise ValueError((v, row, c, r))


def stores(d, binary, native):
    all_rows = list(dict.fromkeys(rows()))
    known = [r for r in all_rows if changed(r)]
    matched = [r for r in all_rows if not changed(r)]
    args = {
        "model": model,
        "observation": observation,
        "request": request,
        "oracle_name": "Store",
    }
    replay(
        d,
        binary,
        native,
        cases=matched,
        count=24456,
        name="store",
        plural="store rows",
        **args,
    )
    expected = replay(
        d,
        binary,
        False,
        cases=known,
        count=482,
        name="STBREFQ",
        plural="STBREFQ model rows",
        **args,
    )
    if native:
        reproduce(d, all_rows, known, expected, request, check_gap)
        print(
            "OPEN STBREFQ STBREFRQ discrepancies 964 source builders v16 v17", TREE, VM
        )
