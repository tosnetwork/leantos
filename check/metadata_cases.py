"""TVM depth, level and indexed cell observations on v16 and v17."""

import base64
import hashlib
import json
import os
import subprocess
from functools import cache
from pathlib import Path

from cells.cases import bag
from slice_replay import replay
from window_cases import TREE, VM


@cache
def fixture(mask, children):
    """Return serialized root and compact (depth, digest) slots."""
    if mask:
        slots = [
            (d, bytes([b]) * 32)
            for d, b in ((1023, 255), (17, 128), (3, 1))[: mask.bit_count()]
        ]
        data = (
            bytes([1, mask])
            + b"".join(h for _, h in slots)
            + b"".join(d.to_bytes(2, "big") for d, _ in slots)
        )
        record = bytes([8 + 32 * mask, 2 * len(data)]) + data
        return bag([record]), slots + [(0, hashlib.sha256(record).digest())]
    # One shared chain, with the root pointing at the requested suffixes.
    n = max(children, default=0)
    chain = [(0, hashlib.sha256(bytes(2)).digest())]
    for i in range(n):
        chain.append(
            (
                i + 1,
                hashlib.sha256(
                    bytes([1, 0]) + i.to_bytes(2, "big") + chain[i][1]
                ).digest(),
            )
        )
    header = bytes([len(children), 0])
    rep = (
        header
        + b"".join(x.to_bytes(2, "big") for x in children)
        + b"".join(chain[x][1] for x in children)
    )
    records = [header + bytes(1 + n - x for x in children)]
    if children:
        records.extend(bytes([1, 0, i + 2]) for i in range(n))
        records.append(bytes(2))
    return bag(records), [(n + 1 if children else 0, hashlib.sha256(rep).digest())]


def rows():
    for k in range(0x64, 0x72):
        for g in (0, 25, 26, 30, 31, 75, 76, 1000):
            shapes = [(0, 0, ()), (1, 0, ()), (2, 0, ()), (3, 0, ())]
            if g == 1000:
                shapes += [(3, m, ()) for m in range(1, 8)]
                for tag in (2, 3):
                    shapes += [
                        (tag, 0, c)
                        for c in (
                            (0,),
                            (7,),
                            (63,),
                            (0, 7),
                            (7, 0),
                            (2, 2, 2),
                            (1, 3, 7, 2),
                            (7, 7, 7, 7),
                        )
                    ]
            for tag, mask, children in shapes:
                for t in range(1, 8) if k >= 0x70 else [0]:
                    yield k, g, tag, mask, children, t


def request(row, version):
    k, g, tag, mask, children, t = row
    stack = []
    if tag == 1:
        stack.append({"type": "null"})
    if tag >= 2:
        raw, _ = fixture(mask, children)
        stack.append(
            {
                "type": "slice" if tag == 2 else "cell",
                "boc": base64.b64encode(raw).decode(),
            }
        )
    if t:
        stack.append(
            {"type": "null"} if t == 1 else {"type": "int", "value": str(t - 3)}
        )
    return (
        json.dumps(
            {
                "code": base64.b64encode(bag([bytes([0, 4, 0xD7, k])])).decode(),
                "stack": stack,
                "gas": {"limit": g, "max": g},
                "global_version": version,
            }
        )
        + "\n"
    )


def model(i, row):
    k, g, tag, mask, children, t = row
    _, slots = fixture(mask, children)
    data = [i, 2009, k, g, tag, t, mask, len(children), *children, len(slots)]
    for depth, digest in slots:
        data.extend([depth, *digest])
    return " ".join(map(str, data)) + "\n"


def observation(row, status, gas, values):
    k = row[0]
    if status:
        if values != [gas if status == 14 else 0]:
            raise ValueError("exception stack")
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    if 0x68 <= k < 0x6C or k == 0x70:
        if len(values) != 32:
            raise ValueError("hash width")
        n = int.from_bytes(bytes(values), "big")
    else:
        if len(values) != 1 or not 0 <= values[0] <= 1024:
            raise ValueError("metadata result")
        n = values[0]
    return 0, gas, True, [str(n)]


# Keep these four inputs per version outside the agreement count. Recheck the
# exact historical observation against the pinned VM until it is superseded.
GAPS = {2: (2, 1), 4: (3, 1), 5: (3, 2), 6: (3, 2)}


def check_gap(v, row, c, r, expected):
    width, population = GAPS[row[3]]
    if expected != (0, 31, True, [str(width)]):
        raise ValueError("CLEVEL reference")
    if (c["exit_code"], c["gas_used"], c["committed"], c["stack"]) != expected:
        raise ValueError((v, row, c, expected))
    if r != {**c, "stack": [str(population)]}:
        raise ValueError((v, row, c, r))


def metadata(d, binary, native):
    known = [(0x66, 1000, 3, m, (), 0) for m in GAPS]
    all_rows = list(rows())
    if len(all_rows) != 1430 or not set(known).issubset(all_rows):
        raise ValueError("metadata inventory")
    matched = [r for r in all_rows if r not in known]
    options = {
        "model": model,
        "observation": observation,
        "request": request,
        "oracle_name": "Metadata",
    }
    replay(
        d,
        binary,
        native,
        cases=matched,
        count=1426,
        name="metadata",
        plural="metadata rows",
        **options,
    )
    expected = replay(
        d,
        binary,
        False,
        cases=known,
        count=4,
        name="CLEVEL",
        plural="CLEVEL model rows",
        **options,
    )
    if not native:
        return
    rust = Path(os.environ["RATOS_MAIN_TOOLS"]) / TREE / "conformance"
    if hashlib.sha256(rust.read_bytes()).hexdigest() != VM:
        raise ValueError(rust)
    for v in (16, 17):
        if len({request(row, v) for row in all_rows}) != 1430:
            raise ValueError("distinct metadata requests")
        data = "".join(request(r, v) for r in known).encode()
        cpp, rs = (
            [
                json.loads(x)
                for x in subprocess.check_output(
                    [client, "vm"], input=data, cwd=d
                ).splitlines()
            ]
            for client in (os.environ["TRANSFER_CLI"], rust)
        )
        for row, c, r, obs in zip(known, cpp, rs, expected, strict=True):
            check_gap(v, row, c, r, obs)
    print("OPEN CLEVEL discrepancies 8 masks 2 4 5 6 v16 v17", TREE, VM)
