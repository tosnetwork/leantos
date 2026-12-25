"""Nested RUNVM receipt checks with a separate executable Lean model."""

import base64
import hashlib
import json
import os
import subprocess
from pathlib import Path

from cells.cases import bag
from param_cases import integer
from read_cases import stack
from window_cases import TREE, VM, check_results


def samples():
    for k in range(2):
        for j in range(2):
            for t in (0, 6):
                for w in (0, 1, 26, 27, 28, 29, 30, 31, 32, 33, 40):
                    for m, r, l in (
                        (0, 0, 0),
                        (8, 0, 0),
                        (8, 0, 80),
                        (256, 0, 0),
                        (256, 40, 0),
                        (264, 2, 300),
                    ):
                        for u, a, b in (
                            (0, 0, 0),
                            (3, 0, 0),
                            (8, 0, 18),
                            (256, 4, 0),
                            (264, 1, 100),
                        ):
                            yield k, m, r, l, j, u, a, b, t, w, 600
                for g in range(1, 251):
                    yield k, 8, 0, 300, j, 0, 0, 0, t, 29, g


def code(form, mode):
    return bytes([219, 80]) if form else bytes([219, 64 + mode // 256, mode % 256])


def extras(form, mode, count, cap):
    args = []
    if mode & 256:
        args.append(integer(count))
    if mode & 8:
        args.append(integer(cap))
    if form:
        args.append(integer(mode))
    return args


def request(row, v):
    k, m, r, l, j, u, a, b, t, w, g = row
    inner = [integer(100 + i) for i in range(w)]
    child = stack(("01110111" if t != 6 else "1111001000001101", 0), 0)[0]
    inner.extend([integer(10), integer(11), integer(2), child])
    inner.extend(extras(j, u, a, b))
    bits = "".join(f"{z:08b}" for z in code(j, u))
    args = [integer(99), *inner, integer(len(inner)), stack((bits, 0), 0)[0]]
    args.extend(extras(k, m, r, l))
    raw = code(k, m)
    return (
        json.dumps(
            {
                "code": base64.b64encode(
                    bag([bytes([0, 2 * len(raw)]) + raw])
                ).decode(),
                "global_version": v,
                "stack": args,
                "gas": {"max": 600, "limit": g},
            }
        )
        + "\n"
    )


def nested_calls(d):
    cases = list(samples())
    if len(cases) != 4640 or len(set(cases)) != 4640:
        raise ValueError("nested call inventory")
    oracle = Path(__file__).parent / "vm/Restore.lean"
    lines = "".join(" ".join(map(str, [i, *row])) + "\n" for i, row in enumerate(cases))
    results = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        input=lines.encode(),
        cwd=d,
        timeout=90,
    ).splitlines()
    if len(results) != len(cases):
        raise ValueError("nested call row count")
    expected = []
    for i, line in enumerate(results):
        key, status, gas, saved, *vals = map(int, line.split())
        if key != i or saved not in (0, 1):
            raise ValueError("nested call index")
        expected.append((status, gas, bool(saved), list(map(str, vals))))
    if (
        sum(s == 0 and ok for s, _, ok, _ in expected) != 3036
        or sum(s == -14 and not ok for s, _, ok, _ in expected) != 1604
    ):
        raise ValueError("nested call result inventory")
    rust = Path(os.environ["LEANTOS_MAIN_TOOLS"]) / TREE / "conformance"
    if hashlib.sha256(rust.read_bytes()).hexdigest() != VM:
        raise ValueError(rust)
    for v in (16, 17):
        payload = [request(row, v) for row in cases]
        if len(set(payload)) != len(cases):
            raise ValueError("distinct nested invocations")
        data = "".join(payload).encode()
        cpp, rs = (
            [
                json.loads(x)
                for x in subprocess.check_output(
                    [client, "vm"], input=data, cwd=d, timeout=120
                ).splitlines()
            ]
            for client in (os.environ["TRANSFER_CLI"], rust)
        )
        check_results(v, cases, cpp, rs, expected)
    print(
        "PASS nested child calls per client",
        len(cases) * 2,
        "3036 successes 1604 gas exits per version",
        TREE,
        VM,
    )
