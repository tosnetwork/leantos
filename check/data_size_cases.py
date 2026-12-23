"""Storage statistics on cell and slice roots with shared children."""

import base64
import json
from functools import cache

from cells.cases import bag
from slice_replay import replay

WIDE, NEG, NULL, EMPTY, NAN = range(40, 45)


@cache
def graph(shape, width, depth):
    # Two distinct one-bit branches can share the chain. Shape 7 also
    # repeats one branch by index, while shape 8 repeats it by value.
    if shape <= 4:
        links = [1] * shape
    elif shape == 5:
        links = [1, 2, 3, 4]
    else:
        links = [1, 2] if shape != 7 else [1, 2, 1, 2]
    payload = bytearray((width + 7) // 8)
    if width % 8:
        payload[-1] = 128 >> (width % 8)
    records = [bytes([len(links), width // 8 + len(payload)]) + payload + bytes(links)]
    if shape >= 6:
        records.extend(
            [bytes([1, 1, 64, 3]), bytes([1, 1, 64 if shape == 8 else 192, 3])]
        )
    for i in range(depth):
        records.append(bytes([1, 0, len(records) + 1]) if i + 1 < depth else bytes(2))
    return base64.b64encode(bag(records)).decode()


def request(row, version):
    op, tag, shape, width, depth, x, gas = row
    stack = []
    if tag == 1:
        stack.append({"type": "null"})
    if tag == 2:
        stack.append({"type": "int", "value": "1"})
    if tag >= 3:
        stack.append(
            {"type": "slice" if tag == 4 else "cell", "boc": graph(shape, width, depth)}
        )
    code = bytes([0xF9, 0x40 + op])
    if x == NAN:
        code = b"\x83\xff" + code
    elif x == NULL:
        stack.append({"type": "null"})
    elif x != EMPTY:
        stack.append({"type": "int", "value": str({WIDE: 2**200, NEG: -1}.get(x, x))})
    return (
        json.dumps(
            {
                "stack": stack,
                "global_version": version,
                "code": base64.b64encode(
                    bag([bytes([0, 2 * len(code)]) + code])
                ).decode(),
                "gas": {"limit": gas, "max": gas},
            }
        )
        + "\n"
    )


def rows():
    for op in range(4):
        for tag in range(5):
            for shape in range(9) if tag >= 3 else [0]:
                for width in [0, 1, 7, 8, 127, 1023] if tag >= 3 else [0]:
                    for depth in (
                        ([4, 6, 30] if shape == 5 else [1, 2, 4, 30]) if shape else [0]
                    ):
                        cap = (
                            depth
                            + (1 if shape == 8 else 2 if shape >= 6 else 0)
                            + (tag == 3)
                        )
                        limits = {
                            0,
                            1,
                            2,
                            3,
                            4,
                            max(0, cap - 1),
                            cap,
                            cap + 1,
                            WIDE,
                            NEG,
                            NULL,
                            EMPTY,
                            NAN,
                        }
                        for x in sorted(limits):
                            if tag == 0 and x in (NULL, 1):
                                continue
                            yield op, tag, shape, width, depth, x, 4096
                            sample = tag < 3 or (
                                width == 1 and depth <= 4 and shape in (0, 4, 6, 8)
                            )
                            if sample and x in (0, 1, cap, cap - 1, NEG, NAN):
                                for g in sorted(
                                    {t - 1 for t in (26, 31, 52, 76, 102)}
                                    | {t for t in (0, 26, 31, 52, 76, 102)}
                                    | {
                                        26 + 100 * c + f
                                        for c in range(1, cap + 1)
                                        for f in (-1, 0, 4, 5, 49, 50)
                                    }
                                ):
                                    yield op, tag, shape, width, depth, x, g


def model(i, row):
    return " ".join(map(str, [i, 2028, *row])) + "\n"


@cache
def totals(t, s, w, d):
    if t == 1:
        return 0, 0, 0
    # Intern structurally equal nodes bottom-up. The fixture uses forward
    # links, so every record after the root must have an incoming edge.
    raw = base64.b64decode(graph(s, w, d))
    offset = 11
    cells = []
    for _ in range(raw[6]):
        count, desc = raw[offset : offset + 2]
        offset += 2
        size = (desc + 1) // 2
        data = raw[offset : offset + size]
        offset += size
        bits = size * 8
        if desc % 2:
            bits -= (data[-1] & -data[-1]).bit_length()
        cells.append((bits, data, raw[offset : offset + count]))
        offset += count
    if offset != len(raw):
        raise ValueError("data size record")
    ids = {}
    unique = {}
    for i in reversed(range(len(cells))):
        bits, data, links = cells[i]
        key = bits, data, tuple(ids[k] for k in links)
        ids[i] = unique.setdefault(key, len(unique))
    if {k for _, _, links in cells for k in links} != set(range(1, len(cells))):
        raise ValueError("unreachable fixture record")
    return (
        len(unique) - (t == 4),
        sum(k[0] for k in unique),
        sum(len(k[2]) for k in unique),
    )


def expected(row):
    op, t, s, w, d, x, budget = row
    charges = [26, 26] if x == NAN else [26]
    result = [0]
    code = 0
    if not t or x == EMPTY:
        code = 2
    elif x == NULL or t not in ((1, 3) if op < 2 else (4,)):
        code = 7
    elif x in (NEG, NAN):
        code = 5
    else:
        n, b, r = totals(t, s, w, d)
        limit = 2**200 if x == WIDE else x
        charges.extend([100] * min(n, limit))
        if limit >= n:
            result = [n, b, r] + ([] if op % 2 else [1])
        elif op % 2:
            code = 8
    spent = 0
    for charge in [*charges, 50 if code else 5]:
        spent += charge
        if spent > budget:
            return 14, spent, [spent]
    return code, spent, result


def observation(row, status, gas, values):
    if (status, gas, values) != expected(row):
        raise ValueError(("data size status, stack or gas", row, status, gas, values))
    if status == 14:
        return -14, gas, False, [str(gas)]
    stack = list(map(str, values))
    if len(stack) == 4:
        stack[-1] = "-1"
    return status, gas, status == 0, stack


def data_sizes(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(rows()),
        count=32960,
        model=model,
        observation=observation,
        request=request,
        oracle_name="DataSize",
        name="data size",
        plural="data size rows",
    )
