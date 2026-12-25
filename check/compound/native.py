"""Optional comparison with the two VM conformance programs at versions 16 and 17."""

import base64
import hashlib
import json
import subprocess
from collections import Counter

from registry import require

EMPTY = hashlib.sha256(bytes(2)).hexdigest().upper()


def request(row, version):
    _, index, depth, arg, _, _, g = row
    op = index - 512
    width = 2 if op == 84 else 0 if 88 <= op <= 93 or op == 102 else 1
    body = bytes([op]) + arg.to_bytes(width, "big")
    if depth == 256:
        # The native JSON interface caps initial depth at 255. Push the last tag in code.
        body = b"\x70" + body
        g += 18
    stack = [
        {"type": "int", "value": str(j)}
        for j in range(depth - 1, int(depth == 256) - 1, -1)
    ]
    raw = (
        bytes.fromhex("b5ee9c720101010100")
        + bytes([len(body) + 2, 0, 0, 2 * len(body)])
        + body
    )
    return {
        "global_version": version,
        "code": base64.b64encode(raw).decode(),
        "stack": stack,
        "flags": 0,
        "gas": {"limit": g, "max": g, "credit": 0},
    }


def expected(row, stream):
    key, index, depth, *_ = row
    op = index - 512
    base = 34 if op == 84 else 18 if 88 <= op <= 93 or op == 102 else 26
    k, h = map(int, next(stream).split())
    count, part = divmod(h, 10000)
    gas, code = divmod(part, 100)
    require(k == key * 1000 and code in (0, 2, 6, 14) and count <= 271, "header")
    values = []
    for j in range(count):
        p, v = map(int, next(stream).split())
        require(p == k + j + 1, "wire order")
        values.append(str(v))
    steps = 2 + int(code == 14 and gas > base) + int(depth == 256)
    if depth == 256:
        if code == 14:
            require(values == [str(gas)], "gas payload")
            values = [str(gas + 18)]
        gas += 18
    return {
        "exit_code": -14 if code == 14 else code,
        "gas_used": gas,
        "steps": steps,
        "committed": code == 0,
        "stack": values[::-1],
        "c4_hash": EMPTY if code == 0 else None,
        "c5_hash": EMPTY if code == 0 else None,
    }


def send(cmd, inputs, temp):
    out = subprocess.check_output([cmd, "vm"], input=inputs, cwd=temp, timeout=60)
    return [json.loads(x) for x in out.splitlines()]


def check(temp, clients, rows, oracle):
    stream = iter(oracle.splitlines())
    stats = Counter()
    digest = hashlib.sha256()
    for start in range(0, len(rows), 256):
        batch = rows[start : start + 256]
        intended = [expected(row, stream) for row in batch]
        for row, receipt in zip(batch, intended, strict=True):
            stats[receipt["exit_code"]] += 1
            stats["deep"] += int(row[2] == 256)
        for v in (16, 17):
            inputs = "".join(json.dumps(request(r, v)) + "\n" for r in batch).encode()
            digest.update(inputs)
            for client in clients:
                results = send(client, inputs, temp)
                for row, want, got in zip(batch, intended, results, strict=True):
                    require(want == got, f"VM mismatch {v} {client.name} {row} {got}")
                digest.update(json.dumps(results, sort_keys=True).encode())
    require(next(stream, None) is None, "extra wire rows")
    print("Each native client per version", len(rows), dict(stats), digest.hexdigest())
