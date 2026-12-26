"""Compare frozen directory and lease observations with the Lean model."""

import hashlib
import json
from copy import deepcopy
from pathlib import Path

DATA = Path(__file__).with_name("recovery") / "partial-cleanup.jsonl"
SHA = "66ec1fc9da8d4da163810ea42a064452268b6c2ef3de494796d26089163c6a1e"
PAIRS = [
    ("native-predeclared-rotation", 12),
    ("native-governed-cp5-fee-burn", 8),
    ("native-governed-cp7-issuance", 8),
    ("native-critical-cp5-three-wins", 116),
]


def compare(rows, table):
    cases = [
        [family, height, first, mask]
        for first in range(2)
        for family, height in PAIRS
        for mask in (range(8) if first == 0 and height == 12 else [7])
    ]
    if len(rows) != len(cases) or len(table) != 16:
        raise ValueError("partial cleanup inventory")
    for row, key in zip(rows, cases, strict=True):
        _, _, first, mask = key
        expected = key + table[8 * first + mask]
        if json.dumps(row) != json.dumps(expected):
            raise ValueError(f"partial cleanup mismatch for {key}")


def check(output):
    prefix = "partial-cleanup "
    (line,) = (s for s in output.splitlines() if s.startswith(prefix))
    table = json.loads(line[len(prefix) :])
    data = DATA.read_bytes()
    if hashlib.sha256(data).hexdigest() != SHA:
        raise ValueError("review partial cleanup observations")
    rows = [json.loads(s) for s in data.splitlines()]
    compare(rows, table)
    # Remaining files, early erase, stale directory, final record,
    # lease order after first release, retry and final shared count.
    edits = [(4, 0), (5, 2), (5, 3), (5, 4), (6, 29), (6, 34), (6, 46)]
    for column, index in edits:
        changed = deepcopy(rows)
        changed[0][column][index] ^= 1
        try:
            compare(changed, table)
        except ValueError:
            continue
        raise ValueError(f"missed partial cleanup edit {column} {index}")
    print(
        f"PASS partial cleanup {len(rows)} observations {len(edits)} controls",
        flush=True,
    )
