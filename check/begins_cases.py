"""D726, D727 and the D728–D72F inline prefix family."""

import base64
import hashlib
import itertools as it
import json
import os
import subprocess
from pathlib import Path

from compare import run
from slice_cases import bag, item, samples
from window_cases import TREE, VM, check_results


def rows():
    for q in (0, 1):
        for a, b in it.product(list(samples()) + [None, False], repeat=2):
            yield (
                ("stack", q, a, b),
                bytes([0xD7, 0x26 + q]),
                [x for x in [a, b] if x is not None],
                1000,
            )
        for size in (0, 1, 2, 3, 31, 32, 63, 64, 95, 96, 123, 124, 125, 127):
            w = 3 + size * 8
            for n in sorted({-1, 0, 1, 2, 3, w // 2, w - 2, w - 1}):
                if n >= w:
                    continue
                bits = ("10101011" * 128)[: max(n, 0)]
                field = (bits + "1").ljust(w, "0") if n >= 0 else "0" * w
                raw = format(0xD728 >> 3, "013b") + str(q) + format(size, "07b") + field
                code = int(raw, 2).to_bytes(len(raw) // 8, "big")[:127]
                for a in (
                    False,
                    None,
                    ("", 0),
                    (bits, 1),
                    (bits + "1", 4),
                    ("0" + bits, 2),
                ):
                    yield (
                        ("imm", q, size, n, a),
                        code,
                        [a] if a is not None else [],
                        1000,
                    )
        for gas in (0, 9, 10, 25, 26, 30, 31, 32, 35, 36, 40, 75, 76, 80, 81, 82, 86):
            for a in (None, False, ("", 0), ("10", 2), ("00", 3)):
                for op, code in [
                    ("stack", bytes([0xD7, 0x26 + q])),
                    ("imm", bytes([0xD7, 0x28 + 4 * q, 6])),
                    ("short", bytes([0xD7, 0x28 + 4 * q])),
                ]:
                    yield (
                        ("gas", q, gas, a, op),
                        code,
                        ([a] if a is not None else [])
                        + ([("1", 0)] if op == "stack" else []),
                        gas,
                    )


def digest(bits, refs):
    n = len(bits)
    b = bits + ("1" + "0" * (7 - n % 8) if n % 8 else "")
    payload = bytes(int(b[i : i + 8], 2) for i in range(0, len(b), 8))
    empty = hashlib.sha256(bytes(2)).digest()
    return (
        hashlib.sha256(
            bytes([refs, len(payload) + n // 8])
            + payload
            + bytes(2 * refs)
            + empty * refs
        )
        .hexdigest()
        .upper()
    )


def request(row, version):
    _, code, stack, g = row
    return (
        json.dumps(
            {
                "code": base64.b64encode(
                    bag([bytes([0, len(code) * 2]) + code])
                ).decode(),
                "stack": [item(x) for x in stack],
                "gas": {"limit": g, "max": g},
                "global_version": version,
            }
        )
        + "\n"
    )


def model(i, row):
    _, code, stack, g = row
    dynamic = code[1] in (0x26, 0x27)
    lhs = stack[0] if stack else None
    rhs = stack[1] if len(stack) == 2 else None

    def tag(x):
        return 0 if x is None else 1 if x is False else 2

    bits, refs = lhs or ("", 0)
    if dynamic:
        k = code[1] - 0x26
        length = 0
        field = (rhs or ("", 0))[0]
    else:
        raw = "".join(f"{byte:08b}" for byte in code)
        k = 2 + int(raw[13])
        # Without the complete header the field is empty, so even the
        # shortest immediate must fail the width check before stack access.
        length = int(raw[14:21], 2) if len(raw) >= 21 else 0
        field = raw[21:]
    return (
        " ".join(
            map(
                str,
                [
                    i,
                    2005,
                    k,
                    g,
                    length,
                    tag(lhs),
                    tag(rhs),
                    refs,
                    len(bits),
                    *bits,
                    len(field),
                    *field,
                ],
            )
        )
        + "\n"
    )


def observation(row, status, gas, values):
    if status:
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    _, code, stack, _ = row
    bits, refs = stack[0]
    quiet = code[1] == 0x27 or code[1] >= 0x2C
    a, b, c, d, *flag = values
    if not (
        0 <= a <= b == len(bits)
        and c == 0
        and d == refs
        and (flag in ([-1], [0]) if quiet else not flag)
    ):
        raise ValueError((row, values))
    return (
        0,
        gas,
        True,
        [f"slice:{digest(bits, refs)}:{a}-{b}:{c}-{d}", *map(str, flag)],
    )


def begins(d, binary, native):
    # Missing operands can encode the same short stack. Compare each
    # distinct native operation once, including truncated immediates.
    cases = list({(r[1], tuple(r[2]), r[3]): r for r in rows()}.values())
    lines = [model(i, r) for i, r in enumerate(cases)]
    if len(cases) != 9116:
        raise ValueError("prefix inventory")
    oracle = Path(__file__).parent / "vm/Begins.lean"
    lean = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        input="".join(lines).encode(),
        cwd=d,
    ).splitlines()
    if len(lean) != len(cases):
        raise ValueError("prefix oracle row count")
    expected = []
    for start in range(0, len(cases), 64):
        output = run(
            d, binary, *"".join(lines[start : start + 64]).split()
        ).splitlines()
        for i, (a, b) in enumerate(
            zip(lean[start : start + 64], output, strict=True), start
        ):
            key, status, gas, *values = map(int, a.split())
            if key != i or a != b:
                raise ValueError((i, cases[i], a, b))
            expected.append(observation(cases[i], status, gas, values))
    print("PASS slice prefixes", len(cases))
    if not native:
        return
    rust = Path(os.environ["RATOS_MAIN_TOOLS"]) / TREE / "conformance"
    if hashlib.sha256(rust.read_bytes()).hexdigest() != VM:
        raise ValueError(rust)
    for v in (16, 17):
        payload = [request(r, v) for r in cases]
        if len(set(payload)) != 9116:
            raise ValueError("distinct prefix requests")
        data = "".join(payload).encode()
        cpp, rs = (
            [
                json.loads(x)
                for x in subprocess.check_output(
                    [client, "vm"], input=data, cwd=d
                ).splitlines()
            ]
            for client in (os.environ["TRANSFER_CLI"], rust)
        )
        check_results(v, cases, cpp, rs, expected)
    print("PASS slice prefix calls per client", len(cases) * 2, TREE, VM)
