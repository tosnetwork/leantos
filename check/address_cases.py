"""FA40..49 and FA50..55 on ordinary message address slices and builders."""

import base64
import json

from builder_cases import NEW, STORE, source
from cells.cases import bag
from read_cases import stack as slice_stack
from slice_replay import replay, reproduce
from store_cases import builder, digest, leaves
from window_cases import TREE, VM

NO_BUILDER, BAD_BUILDER = 1025, 1024
# Distinct bytes make a word-order error visible on REWRITESTDADDR.
PAYLOAD = "".join(f"{128 + i:08b}" for i in range(64))
STD = "10011111111" + PAYLOAD[:256]


def samples():
    yield from (
        "",
        "0",
        "1",
        "00",
        "000",
        "001",
        "11",
        "110" + "0" * 41,
        "101000011" + STD[3:],
        "10",
        "101",
        "01",
        "01" + "1" * 8,
    )
    for size in (0, 1, 7, 8, 63, 255, 256, 510, 511):
        prefix = f"01{size:09b}"
        for n in sorted({max(0, size - 1), size, size + 1}):
            yield prefix + PAYLOAD[:n]
    for n in (3, 10, 11, 12, 265, 266, 267, 268, 269, 1023):
        yield (STD + "0" * 1023)[:n]
    for wc in (0, 1, 127, 128, 255):
        for data in ("0" * 256, "1" * 256, PAYLOAD[:256]):
            yield f"100{wc:08b}" + data


def rows():
    for k in range(16):
        store = k >= 12
        for b in (
            (NO_BUILDER, BAD_BUILDER, 0, 756, 757, 1021, 1022, 1023)
            if store
            else (NO_BUILDER,)
        ):
            for t in range(4):
                if b == BAD_BUILDER and t == 0:
                    continue
                for g in (
                    (0, 17, 18, 35, 36, 61, 62, 66, 67, 111, 112, 200)
                    if b < 1024
                    else (0, 25, 26, 30, 31, 75, 76, 200)
                ):
                    yield k, t, STD if t == 3 else "", 0, b, g
        for bits in dict.fromkeys(samples()):
            for refs in (0, 1, 4):
                for b in (0, 756, 757) if store else (NO_BUILDER,):
                    for g in (
                        (61, 62, 66, 67, 111, 112, 200)
                        if store and bits in ("00", STD + "0")
                        else (25, 26, 30, 31, 75, 76, 200)
                        if not store and bits in ("00", STD[:-1], STD + "0")
                        else (200,)
                    ):
                        yield k, 3, bits, refs, b, g
        if k < 4:
            for n in range(512):
                yield k, 3, f"01{n:09b}" + PAYLOAD[:n], 0, NO_BUILDER, 200
        for wc in range(256):
            yield (
                k,
                3,
                f"100{wc:08b}" + PAYLOAD[:256],
                0,
                756 if store else NO_BUILDER,
                200,
            )


def request(row, v):
    k, t, bits, r, b, g = row
    stack = [
        [],
        [{"type": "null"}],
        [{"type": "int", "value": "7"}],
        slice_stack((bits, r), 0),
    ][t]
    code = bytearray()
    if b < 1024:
        stack.append(source(b, 0))
        code.extend([NEW, STORE])
    elif b == BAD_BUILDER:
        stack.append({"type": "null"})
    code.extend((0xFA, (0x40 if k < 10 else 0x46) + k))
    return (
        json.dumps(
            {
                "code": base64.b64encode(
                    bag([bytes([0, len(code) * 2]) + code])
                ).decode(),
                "stack": stack,
                "gas": {"max": g, "limit": g},
                "global_version": v,
            }
        )
        + "\n"
    )


def model(i, row):
    k, t, bits, r, b, g = row
    header = int(bits[:11].ljust(11, "0"), 2)
    payload = bits[11:267].ljust(256, "0")
    words = [int(payload[j : j + 32], 2) for j in range(0, 256, 32)]
    return (
        " ".join(map(str, [i, 2032, k, t, header, len(bits), r, b, g, *words])) + "\n"
    )


def render_builder(size, extra="", refs=0):
    bits = ("10" * 512)[:size] + extra
    return builder(len(bits), refs, digest(bits, leaves(0xA0, refs)))


def expected(row):
    k, t, bits, r, b, g = row
    store = k >= 12
    load = k in (0, 1, 8, 9, 10, 11)
    quiet = k % 2 == 1
    charges = [18, 18, 26] if b < 1024 else [26]
    code = 0
    none = bits.startswith("00")
    std = bits.startswith("100")
    external = bits.startswith("01")
    if none:
        span = 2
    elif external and len(bits) >= 11:
        span = 11 + int(bits[2:11], 2)
    elif std:
        span = 267
    else:
        span = 0
    allowed = k < 4 or std or (none and k in (10, 11))
    ok = bool(
        t == 3
        and allowed
        and span
        and len(bits) >= span
        and (load or (len(bits) == span and not r))
    )
    if store:
        if k >= 14 and t == 1:
            span = 2
            ok = True
        ok = ok and b + span <= 1023
    if not t or (store and b == NO_BUILDER):
        code = 2
    elif b == BAD_BUILDER or (t != 3 and not (k == 15 or (k == 14 and t == 1))):
        code = 7
    elif not ok and not quiet:
        code = 8 if store else 9
    spent = 0
    for price in charges + [50 if code else 5]:
        spent += price
        if spent > g:
            return 14, spent, [spent]
    if code:
        return code, spent, [0]
    if not ok:
        return 0, spent, [9 if store else 7 if load else 8, 0, 0, 2 if store else 1]
    wc = (int(bits[3:11], 2) + 128) % 256 if std else 0
    if load:
        form = 2 if none and k >= 10 else 1
    elif store:
        form = 6
    else:
        form = 2 + k // 2
    values = [form, span, wc, (1 if store else 2) if quiet else 0]
    if form == 4:
        values.extend(int(bits[i : i + 32], 2) for i in range(11, 267, 32))
    return 0, spent, values


def observation(row, status, gas, values):
    if (status, gas, values) != expected(row):
        raise ValueError(("message address", row, status, gas, values))
    if status:
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    _, t, bits, r, b, _ = row
    form, n, wc, flag, *words = values

    def window(lo, hi, refs=0):
        h = digest(bits, leaves(0xA0, r)).hex().upper()
        return f"slice:{h}:{lo}-{hi}:0-{refs}"

    if form == 1 or form == 2:
        out = ["null" if form == 2 else window(0, n), window(n, len(bits), r)]
    elif form == 3:
        if bits.startswith("00"):
            out = ["(0)"]
        elif bits.startswith("01"):
            out = [f"(1 {window(11, n)})"]
        else:
            out = [f"(2 null {wc - 128} {window(11, n)})"]
    elif form in (4, 5):
        out = [
            str(wc - 128),
            str(int.from_bytes(b"".join(x.to_bytes(4, "big") for x in words), "big"))
            if form == 4
            else window(11, n),
        ]
    elif form == 6:
        out = [render_builder(b, "00" if t == 1 else bits[:n])]
    elif form == 7:
        out = [window(0, len(bits), r)]
    elif form == 8:
        out = []
    else:
        out = [{1: "null", 2: "7"}.get(t, window(0, len(bits), r)), render_builder(b)]
    if flag:
        out.append(str(1 - flag))
    return 0, gas, True, out


def discrepancy(row):
    # Rust accepts a complete standard prefix with trailing bits or refs
    # when the entire slice fits. A quiet failed return before 67 gas
    # masks the difference. A non-quiet failure charges the exception instead.
    k, t, bits, r, b, g = row
    return (
        k >= 12
        and t == 3
        and bits.startswith("100")
        and len(bits) >= 267
        and (len(bits) > 267 or r > 0)
        and b + len(bits) <= 1023
        and g >= (67 if k % 2 else 62)
    )


def check_gap(v, row, c, r, obs):
    k, _, bits, refs, b, g = row
    success = g >= 67
    empty = digest("", []).hex().upper() if success else None
    rust = {
        "exit_code": 0 if success else -14,
        "gas_used": 67,
        "committed": success,
        "steps": 4 if success else 5,
        "c4_hash": empty,
        "c5_hash": empty,
        "stack": [render_builder(b, bits, refs)] + (["0"] if k % 2 else [])
        if success
        else ["67"],
    }
    code, cost, committed, stack = obs
    saved = digest("", []).hex().upper() if committed else None
    cpp = {
        "exit_code": code,
        "gas_used": cost,
        "committed": committed,
        "steps": 5 if code == -14 else 4,
        "c4_hash": saved,
        "c5_hash": saved,
        "stack": stack,
    }
    if not discrepancy(row) or c != cpp or r != rust:
        raise ValueError((v, row, c, r, obs))


def addresses(d, binary, native):
    all_rows = list(dict.fromkeys(rows()))
    known = [r for r in all_rows if discrepancy(r)]
    matched = [r for r in all_rows if not discrepancy(r)]
    opts = {
        "model": model,
        "observation": observation,
        "request": request,
        "oracle_name": "Address",
    }
    replay(
        d,
        binary,
        native,
        cases=matched,
        count=13056,
        name="address",
        plural="address rows",
        **opts,
    )
    expected_rows = replay(
        d,
        binary,
        False,
        cases=known,
        count=324,
        name="address tails",
        plural="address tail model rows",
        **opts,
    )
    if native:
        reproduce(d, all_rows, known, expected_rows, request, check_gap)
        print("OPEN FA52-55 address tail discrepancies 648 v16 v17", TREE, VM)
