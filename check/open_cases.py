"""CTOS, ENDS, LDREFRTOS, XCTOS and special-cell loading with a cold cache."""

import base64
import hashlib
import json

from cells.cases import bag
from metadata_cases import fixture
from read_cases import cell
from slice_cases import samples
from slice_replay import replay, reproduce
from window_cases import TREE, VM


def rows():
    for k in (0xD0, 0xD1, 0xD5, 0x39, 0x3A, 0x3B):
        for g in (
            0,
            17,
            18,
            22,
            23,
            25,
            26,
            30,
            31,
            67,
            68,
            75,
            76,
            117,
            118,
            122,
            123,
            125,
            126,
            130,
            131,
            167,
            168,
            175,
            176,
            1000,
        ):
            for tag in (0, 1, 2, 3):
                yield k, g, tag, "", 0, 0
            if k in (0xD1, 0xD5):
                yield k, g, 2, "1", 1, 0
            else:
                for mask in (1, 8):
                    yield k, g, 3, "", 0, mask
        for bits, r in samples():
            if not bits and r == 0 or bits == "1" and r == 1:
                continue
            yield k, 1000, 2 if k in (0xD1, 0xD5) else 3, bits, r, 0
        if k not in (0xD1, 0xD5):
            for mask in range(2, 8):
                yield k, 1000, 3, "", 0, mask


def encode(bits, r, mask):
    if mask == 8:
        raw = bytes([8, 66, 2]) + bytes(32)
        return bag([raw]), hashlib.sha256(raw).digest(), 264, None
    if mask:
        raw, slots = fixture(mask, ())
        return raw, slots[-1][1], 16 + 272 * mask.bit_count(), None
    head, kids = cell((bits, r))
    digests = [hashlib.sha256(kid).digest() for kid in kids]
    return (
        bag([head + bytes(range(1, r + 1)), *kids]),
        hashlib.sha256(head + bytes(2 * r) + b"".join(digests)).digest(),
        len(bits),
        digests[0] if kids else None,
    )


def request(row, v):
    k, g, tag, bits, r, mask = row
    stack = []
    if tag == 1:
        stack.append({"type": "null"})
    if tag >= 2:
        raw = encode(bits, r, mask)[0]
        stack.append(
            {
                "type": "slice" if tag == 2 else "cell",
                "boc": base64.b64encode(raw).decode(),
            }
        )
    code = bytes([0, 2, k]) if k >= 0xD0 else bytes([0, 4, 0xD7, k])
    return (
        json.dumps(
            {
                "code": base64.b64encode(bag([code])).decode(),
                "stack": stack,
                "gas": {"limit": g, "max": g},
                "global_version": v,
            }
        )
        + "\n"
    )


def model(i, row):
    k, g, tag, bits, r, mask = row
    n = encode(bits, r, mask)[2]
    return f"{i} 2010 {k} {g} {tag} {n} {r} {int(bool(mask))}\n"


def observation(row, status, gas, values):
    if status:
        if values != [gas if status == 14 else 0]:
            raise ValueError("exception stack")
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    k, _, _, bits, r, mask = row
    _, root, n, child = encode(bits, r, mask)
    result = []
    if k in (0xD0, 0xD5, 0x39):
        if len(values) < 4 or values[:4] != [2, n, r, int(k == 0xD5)]:
            raise ValueError("root slice")
        result.append(f"slice:{root.hex().upper()}:0-{n}:{values[3]}-{r}")
        values = values[4:]
        if k == 0xD5:
            if values != [3] or child is None:
                raise ValueError("child slice")
            result.append(f"slice:{child.hex().upper()}:0-8:0-0")
            values = []
    if k in (0x3A, 0x3B) and values[:1] == [1]:
        result.append("cell:" + root.hex().upper())
        values = values[1:]
    if k in (0x39, 0x3B):
        if values not in ([0], [-1]):
            raise ValueError("flag")
        result.append(str(values[0]))
    elif values:
        raise ValueError("extra stack")
    return 0, gas, True, result


def check_gap(v, row, c, r, expected):
    _, _, _, bits, refs, mask = row
    digest = encode(bits, refs, mask)[1].hex().upper()
    if (
        expected != (0, 131, True, ["0"])
        or (c["exit_code"], c["gas_used"], c["committed"], c["stack"]) != expected
    ):
        raise ValueError((v, row, c, expected))
    if r != {**c, "stack": ["cell:" + digest, "0"]}:
        raise ValueError((v, row, c, r))


def opens(d, binary, native):
    # A library reference with no library available and pruned branches fail
    # quietly. The cell stays on the Rust stack, as specified in doc/tvm.tex.
    known = [
        (0x3B, g, 3, "", 0, m) for g in (131, 167, 168, 175, 176, 1000) for m in (1, 8)
    ]
    known.extend((0x3B, 1000, 3, "", 0, m) for m in range(2, 8))
    all_rows = list(rows())
    if len(all_rows) != 1256 or not set(known).issubset(all_rows):
        raise ValueError("cell open inventory")
    matched = [r for r in all_rows if r not in known]
    options = {
        "model": model,
        "observation": observation,
        "request": request,
        "oracle_name": "OpenCell",
    }
    replay(
        d,
        binary,
        native,
        cases=matched,
        count=1238,
        name="open",
        plural="open rows",
        **options,
    )
    expected = replay(
        d,
        binary,
        False,
        cases=known,
        count=18,
        name="XLOADQ",
        plural="XLOADQ model rows",
        **options,
    )
    if not native:
        return
    reproduce(d, all_rows, known, expected, request, check_gap)
    print("OPEN XLOADQ discrepancies 36 quiet failures v16 v17", TREE, VM)
