"""Send ordered reads and literal fees to the Rattle pair interpreter."""

import hashlib
import subprocess

from fixtures import need


def invoke(tmp, binary, rates, offset, rows):
    args = [binary]
    for i, plan in enumerate(rates):
        args.extend((str(i), str(len(plan))))
        args.extend(str(v if v > 0 else 65536 - v) for v in plan)
    args.append(str(len(rows)))
    for key, row in enumerate(rows, offset):
        args.extend(map(str, (key, *row)))
    p = subprocess.run(args, cwd=tmp, capture_output=True, check=True, timeout=30)
    need(not p.stderr, "unexpected pair driver diagnostics")
    return p.stdout


def verify(tmp, binary, rates, rows, lean_output):
    raw = b"".join(
        invoke(tmp, binary, rates, n, rows[n : n + 256])
        for n in range(0, len(rows), 256)
    )
    for n, (value, target) in enumerate(
        zip(raw.splitlines(), lean_output.splitlines(), strict=True)
    ):
        need(value == target, ("Rattle pair", n, rows[n], value, target))
    need(raw == lean_output, "Rattle pair byte stream")
    print("Rattle pairs", len(rows), hashlib.sha256(raw).hexdigest(), flush=True)
    # Break exactly one shared cell while preserving both standalone prices.
    alt = [x[:] for x in rates]
    need(alt[13] == [500, 3000, -207, -208], "shared read plan")
    alt[13][2] = -206
    sample = [(12, 13, 7349), (12, 13, 7424)]
    original = invoke(tmp, binary, rates, 0, sample)
    altered = invoke(tmp, binary, alt, 0, sample)
    need(
        original == b"0 0 7349 4 64 2 13 12 41 42\n1 0 7349 4 64 2 13 12 41 42\n",
        "original shared read",
    )
    need(
        altered == b"0 14 7394 4 64 1 13 12 41 42\n1 0 7424 4 64 1 13 12 41 42\n",
        "changed shared read",
    )
    # Move the first cell read before the first literal, preserving total cost.
    alt = [x[:] for x in rates]
    alt[13][0], alt[13][2] = alt[13][2], alt[13][0]
    sample = [(12, 13, 3794)]
    need(
        invoke(tmp, binary, rates, 0, sample) == b"0 14 4294 4 64 2 13 12 41 42\n",
        "literal first",
    )
    need(
        invoke(tmp, binary, alt, 0, sample) == b"0 14 3819 4 64 2 13 12 41 42\n",
        "read first",
    )
    print("Confirmed changed cell identity and order with invariant cold fees")


def repeated(tmp, binary, rates, rows, lean_bytes):
    # Preserve both standalone cold totals and introduce a duplicate read
    # of a cell that was absent from the first call.
    synthetic = [x[:] for x in rates]
    synthetic[13] = [500, 3000, -206, -206]
    raw = invoke(tmp, binary, synthetic, 0, rows)
    need(raw == lean_bytes, "intra-plan repeated read")
    print(
        "Repeated-read Rattle and Lean",
        len(rows),
        hashlib.sha256(raw).hexdigest(),
        flush=True,
    )
