"""D720–24, D730–34 and D736–37 over ordinary slices with explicit bounds."""

import base64
import hashlib
import itertools
import json
import os
import subprocess
from pathlib import Path

from compare import run
from slice_cases import bag, item

# The older elector VM predates the D722 correction. Require the corrected
# binary for every window operation, with no exceptions in the comparator.
TREE = "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9"
VM = "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
EXPECTED = 11260
OPS = (*range(0x20, 0x25), *range(0x30, 0x35), 0x36, 0x37)


def positions(op):
    if op == 0x34:
        return (0, 1, 2, 3)
    if op == 0x24:
        return (0, 2)
    return (0,) if op < 0x30 else (0, 1)


def samples():
    for op in OPS:
        slots = positions(op)
        for bits, refs in itertools.product((0, 1, 2, 7, 8, 9, 1023), range(5)):
            # Include zero-width cuts at both ends and overruns by one.
            for x in sorted({0, 1, bits // 2, bits, bits + 1}):
                for y in sorted({0, 1, refs, refs + 1}) if 1 in slots else [0]:
                    for z in (
                        sorted({0, 1, max(0, bits - x), bits}) if 2 in slots else [0]
                    ):
                        for w in (
                            sorted({0, 1, max(0, refs - y), refs})
                            if 3 in slots
                            else [0]
                        ):
                            tags = tuple(
                                v + 3 if i in slots else 0
                                for i, v in enumerate((x, y, z, w))
                            )
                            yield op, 1000, 2, bits, refs, *tags
        for gas in (25, 26, 30, 31, 75, 76):
            for tag in (0, 1, 2):
                # Missing, null, negative and out-of-range in each position,
                # including combinations with two competing faults.
                base = [3 if i in slots else 0 for i in range(4)]
                for i in slots:
                    for bad in (0, 1, 2, 8 if i % 2 else 1027):
                        args = base.copy()
                        args[i] = bad
                        yield op, gas, tag, 0, 0, *args
                        for j in slots:
                            if j > i:
                                args[j] = 2 if bad == 1 else 1
                                yield op, gas, tag, 0, 0, *args
                                args[j] = 3
                yield op, gas, tag, 0, 0, *base
                base[0] = 4
                yield op, gas, tag, 0, 0, *base


def pattern(n):
    return ("10101011" * 128)[:n]


def request(row, version):
    op, gas, tag, bits, refs, *args = row
    stack = [item((pattern(bits), refs) if tag == 2 else False)] if tag else []
    for i in positions(op):
        t = args[i]
        if t:
            stack.append(
                {"type": "null"} if t == 1 else {"type": "int", "value": str(t - 3)}
            )
    return (
        json.dumps(
            {
                "code": base64.b64encode(bag([bytes([0, 4, 0xD7, op])])).decode(),
                "stack": stack,
                "gas": {"limit": gas, "max": gas},
                "global_version": version,
            }
        )
        + "\n"
    )


def cell_hash(n, refs):
    # Ordinary level-zero cell, each reference points to the same empty cell.
    raw = bytearray(b"\xab" * ((n + 7) // 8))
    if n % 8:
        marker = 1 << (7 - n % 8)
        raw[-1] = (raw[-1] & -marker) | marker
    empty = hashlib.sha256(bytes(2)).digest()
    data = bytes([refs, n // 8 + len(raw)]) + raw + bytes(2 * refs) + empty * refs
    return hashlib.sha256(data).hexdigest().upper()


def stack_values(row, status, values):
    if status:
        return list(map(str, values))
    op, _, _, n, refs, *_ = row
    flag = [str(values.pop())] if op == 0x37 else []
    count = 2 if op == 0x36 or flag == ["-1"] else 1
    if len(values) != count * 4 or flag not in ([], ["-1"], ["0"]):
        raise ValueError((row, values, flag))
    stack = []
    for i in range(0, len(values), 4):
        a, b, c, d = values[i : i + 4]
        if not (0 <= a <= b <= n and 0 <= c <= d <= refs):
            raise ValueError((row, values))
        stack.append(f"slice:{cell_hash(n, refs)}:{a}-{b}:{c}-{d}")
    return stack + flag


def check_results(version, rows, cpp, rs, expected):
    for i, (row, c, r, obs) in enumerate(zip(rows, cpp, rs, expected, strict=True)):
        if c != r or (c["exit_code"], c["gas_used"], c["committed"], c["stack"]) != obs:
            raise ValueError((version, i, row, c, r, obs))


def windows(d, binary, native):
    rows = list(samples())
    if len(rows) != EXPECTED or len(set(rows)) != EXPECTED:
        raise ValueError("window inventory")
    lines = [" ".join(map(str, [i, 2004, *row])) + "\n" for i, row in enumerate(rows)]
    oracle = Path(__file__).parent / "vm/Windows.lean"
    lean = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        input="".join(lines).encode(),
        cwd=d,
    ).splitlines()
    if len(lean) != len(rows):
        raise ValueError("window oracle row count")
    expected = []
    for start in range(0, len(rows), 128):
        output = run(
            d, binary, *"".join(lines[start : start + 128]).split()
        ).splitlines()
        for i, (model, actual) in enumerate(
            zip(lean[start : start + 128], output, strict=True), start
        ):
            key, status, gas, *values = map(int, model.split())
            if key != i or model != actual:
                raise ValueError((i, rows[i], model, actual))
            expected.append(
                (
                    -14 if status == 14 else status,
                    gas,
                    status == 0,
                    stack_values(rows[i], status, values),
                )
            )
    print("PASS slice windows", len(rows))
    if not native:
        return
    rust = Path(os.environ["LEANTOS_MAIN_TOOLS"]) / TREE / "conformance"
    if hashlib.sha256(rust.read_bytes()).hexdigest() != VM:
        raise ValueError(rust)
    for version in (16, 17):
        data = "".join(request(r, version) for r in rows).encode()
        cpp, rs = (
            [
                json.loads(x)
                for x in subprocess.check_output(
                    [client, "vm"], input=data, cwd=d
                ).splitlines()
            ]
            for client in (os.environ["TRANSFER_CLI"], rust)
        )
        check_results(version, rows, cpp, rs, expected)
    print("PASS slice window calls per client", len(rows) * 2, TREE, VM)
