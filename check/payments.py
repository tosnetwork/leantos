"""Payment replay. Only called after the round-five source and binary pin checks."""

import hashlib
import json
import os
from pathlib import Path

from compare import run


def cases(temp, here):
    output = temp / "payments.json"
    log = Path(os.environ.get("PAYMENTS_LOG", temp / "payments.jsonl")).resolve()
    run(
        os.environ["FEE_TOS"],
        "uv",
        "run",
        "--frozen",
        "python",
        here / "multiple.py",
        output,
        log,
    )
    data = output.read_bytes()
    paths = json.loads(data)
    if (
        hashlib.sha256(data).hexdigest()
        != "3102c44edd03a5bc0f47422fedd8bb0d8fda207cf54214545e2557cc4529ef7f"
        or len(paths) != 18
        or len(log.read_text().splitlines()) != 168
    ):
        raise ValueError("payment evidence drift")
    # Restore after both sends, on the second recovery and on delivery.
    for v in ("16", "17"):
        for engine in ("cpp", "rust"):
            for key in ("abcd/a", "abcd/d", "abe/e"):
                run(
                    os.environ["FEE_TOS"],
                    "uv",
                    "run",
                    "--frozen",
                    "python",
                    here / "resume.py",
                    log,
                    v,
                    engine,
                    key,
                )
    print("PASS payment process restart 12 snapshots")
    for key, (initial, events) in paths.items():
        yield (
            key,
            initial,
            [e for e, _ in events],
            [[i, *result] for i, (_, result) in enumerate(events)],
        )


def controls():
    def row(k, op, amount=0, fee=0):
        return [*k, op, amount, fee, 1000, 1000, 0, 0, 0, 0]

    # Different IDs sharing a low half and different IDs sharing a high half.
    a, b, c = (1, 2), (3, 2), (1, 4)
    for value in (0, 1, 2, 3):
        initial = [100, 4, 1, 0]
        seq = [
            row(a, 3, 10, 1),
            row(b, 3, 10, 1),
            row(c, 3, 10, 1),
            row(a, 3, 10, 1),
            row(b, 5),
            row(b, 5),
            row(a, 6),
            row(a, 6),
            row(b, 6),
            row(a, 5),
            row(a, 4, value, 2),
            row(a, 4, value, 2),
            row(a, 3, 10, 1),
            row(c, 5),
        ]
        expected = []
        for i, (ok, debt, n, u, r, p) in enumerate(
            [
                (1, 89, 7, 3, 1, 1),
                (1, 78, 10, 5, 2, 1),
                (1, 67, 13, 7, 3, 1),
                (0, 67, 13, 7, 3, 1),
                (1, 67, 13, 7, 3, 3),
                (0, 67, 13, 7, 3, 3),
                (1, 67, 13, 7, 3, 2),
                (0, 67, 13, 7, 3, 2),
                (0, 67, 13, 7, 3, 3),
                (0, 67, 13, 7, 3, 2),
                *[
                    (accepted, 67 + max(0, value - 2), 13 + (value > 2), 7, 2, phase)
                    for accepted, phase in [(1, 4), (0, 4), (0, 4), (1, 3)]
                ],
            ]
        ):
            expected.append([i, ok, debt, n, u, r, p, 1000])
        yield f"dust/{value}", initial, seq, expected
