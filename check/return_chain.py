"""Literal child continuations and conditional return suffixes."""

import base64
import hashlib
import itertools
import json
import os
import subprocess
from collections import Counter
from itertools import accumulate
from pathlib import Path

import flow_cases
import vm_profiles
from cells.cases import bag
from compare import run
from window_cases import TREE, VM, check_results

RECEIPT = "PASS CP0 nested returns 13222 programs 112307 rows per version 224614 calls per VM on each build 2424 Rattle steps"
SOURCE = "5aca310e0ebf6db075c37db1bf5bc4a860a5669f23e04ae4da990741876c622b"


def validate(log):
    if [
        line for line in log.splitlines() if line.startswith("PASS CP0 nested returns")
    ] != [RECEIPT]:
        raise ValueError("return receipt")


def samples():
    conditional = ["db32", "dc", "dd", "e308", "e309"]
    good = [
        "db3079",
        "db3179",
        *[b + op + "79" for op in conditional for b in ("70", "71")],
    ]
    bad = [b + op + "79" for op in conditional for b in ("", "6d")]

    def wrap(inner, op, tail):
        return f"{0x90 + len(inner) // 2:02x}" + inner + op + tail

    nodes = good + bad
    # Every short leaf followed by zero, one or two guarded caller suffixes.
    # The sentinel 800 selects the full list of budget representatives.
    for depth in range(3):
        for code in nodes:
            yield 800, bytes.fromhex(code)
        if depth < 2:
            nodes = [wrap(x, t, k) for x in nodes for t in ("d8", "d9") for k in good]
    # Twelve representative two-level programs at all budgets from 0 to 300.
    for leaf in ("db3079", "db3179", "70dc79", "71e30979", "e30879", "6ddb3279"):
        for op in ("d8", "d9"):
            for gas in range(301):
                yield (
                    gas,
                    bytes.fromhex(wrap(wrap(leaf, op, "71dd79"), "d8", "70e30879")),
                )


def request(row, v):
    gas, code = row
    data = bag([bytes([0, 2 * len(code)]) + code])
    return (
        json.dumps(
            {
                "stack": [],
                "code": base64.b64encode(data).decode(),
                "global_version": v,
                "gas": {"max": gas, "limit": gas},
            }
        )
        + "\n"
    )


def verify(d, tips, binary):
    cases = list(samples())
    if (
        len(cases) != 16834
        or len(set(cases)) != 16834
        or len({code for _, code in cases}) != 13222
    ):
        raise ValueError("literal return inventory")
    oracle = Path(__file__).parent / "vm/ReturnChain.lean"
    data = "".join(
        " ".join(map(str, [i, g, *code])) + "\n" for i, (g, code) in enumerate(cases)
    )
    if hashlib.sha256(data.encode()).hexdigest() != SOURCE:
        raise ValueError("return operands")
    results = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        input=data.encode(),
        cwd=d,
        timeout=90,
    ).splitlines()
    cases, expected = collect(cases, results)
    if len(cases) != 112307 or Counter(x[0] for x in expected) != {
        -14: 97624,
        1: 4248,
        0: 3853,
        2: 3309,
        7: 3273,
    }:
        raise ValueError("nested return counts")
    table = projections(d, binary)
    for case, out in zip(cases, expected, strict=True):
        if compose(table, case) != out:
            raise ValueError(("return composition", case, out, compose(table, case)))
    check_clients(d, tips, cases, request, expected)
    print(RECEIPT)


def check_clients(d, tips, cases, make_request, expected):
    rust = Path(os.environ["LEANTOS_MAIN_TOOLS"]) / TREE / "conformance"
    if hashlib.sha256(rust.read_bytes()).hexdigest() != VM:
        raise ValueError(rust)
    original = [(os.environ["TRANSFER_CLI"], None), (rust, None)]
    latest = vm_profiles.tools(*tips)
    for v in (16, 17):
        seen = set()
        for offset in range(0, len(cases), 1024):
            block = cases[offset : offset + 1024]
            payload = [make_request(row, v) for row in block]
            seen.update(payload)
            data = "".join(payload).encode()
            base = None
            for pair in (original, latest):
                cpp, rs = [vm_profiles.driver(d, *side, data) for side in pair]
                check_results(v, block, cpp, rs, expected[offset : offset + 1024])
                if base is not None and cpp != base:
                    raise ValueError("return receipt drift")
                base = cpp
        if len(seen) != len(cases):
            raise ValueError("return request collision")


def collect(source, results):
    cases = []
    expected = []
    for i, ((g, code), line) in enumerate(zip(source, results, strict=True)):
        index, size, *fields = map(int, line.split())
        costs = fields[:size]
        if (
            i != index
            or not 1 <= size <= 16
            or len(costs) != size
            or set(costs) - {18, 26, 5, 50}
        ):
            raise ValueError("return schedule")
        fields = fields[size:]
        due = list(accumulate(costs))
        budgets = [due[-1], *(n - 1 for n in due)] if g == 800 else [g]
        for b in budgets:
            limit, status, n, k, *fields = fields
            stack, fields = fields[:k], fields[k:]
            if (
                b != limit
                or n != next((fee for fee in due if fee > b), due[-1])
                or status not in (0, 1, 2, 7, 14)
                or k != len(stack)
                or not 0 <= k <= 3
                or (status == 14) != (b < n)
                or (status == 14 and stack != [n])
                or (status in (2, 7) and stack != [0])
                or (status in (0, 1) and any(t != 9 for t in stack))
            ):
                raise ValueError("return outcome")
            cases.append((b, code))
            expected.append(
                (-14 if status == 14 else status, n, status <= 1, list(map(str, stack)))
            )
        if fields:
            raise ValueError("extra return fields")
    selected = {}
    for row, obs in zip(cases, expected, strict=True):
        if selected.setdefault(row, obs) != obs:
            raise ValueError("repeated return observation")
    return list(selected), list(selected.values())


def projections(d, binary):
    # Sample each one-step receipt through its last possible funded cost.
    steps = [(0, 1, ()), (1, 1, ()), (2, 0, ()), (3, 0, ())]
    steps.extend((op, 0, args) for op in range(4, 9) for args in ((), (0,), (1,), (3,)))
    lines = [
        flow_cases.model(i, (*step, g))
        for i, (step, g) in enumerate(itertools.product(steps, range(101)))
    ]
    table = {}
    for i in range(0, len(lines), 64):
        raw = run(d, binary, *"".join(lines[i : i + 64]).split()).splitlines()
        for expected, line in zip(range(i, min(i + 64, len(lines))), raw, strict=True):
            key, status, gas, *stack = map(int, line.split())
            if key != expected:
                raise ValueError("projection indexing")
            step, budget = steps[key // 101], key % 101
            flow_cases.observation((*step, budget), status, gas, stack)
            table[step, budget] = (status, gas, stack)
    return table


def compose(table, row):
    # Charge each entry using the continuation projection and replace
    # its literal marker body by the next guard. Save only a call suffix.
    limit, code = row
    saved = []
    used = 0
    while 0x91 <= code[0] <= 0x9F:
        end = code[0] - 0x90 + 1
        op = flow_cases.OPS.index(code[end : end + 1].hex())
        step = (op, 1, ())
        status, cost, markers = table[step, 100]
        if status != 0 or markers not in ([7], [7, 9]):
            raise ValueError("transfer projection")
        if len(markers) == 2:
            saved.append(code[end + 1 :])
        if cost - 23 * len(markers) != 36:
            raise ValueError("entry cost")
        used += 36
        if used > limit:
            status, cost, out = table[step, limit - (used - 36)]
            if status != 14 or out != [cost]:
                raise ValueError("entry gas")
            charged = used - 36 + cost
            return (-14, charged, False, [str(charged)])
        code = code[1:end]
    stack = []
    for bs in [code, *reversed(saved)]:
        operands = {109: 3, 112: 0, 113: 1}
        args = (operands[bs[0]],) if bs[0] in operands else ()
        if args:
            used += 18
            if used > limit:
                return (-14, used, False, [str(used)])
        k = flow_cases.OPS.index(bs[len(args) : -1].hex())
        status, n, out = table[(k, 0, args), min(limit - used, 100)]
        used += n
        if status == 14:
            if out != [n] or used <= limit:
                raise ValueError("guard gas")
            return (-14, used, False, [str(used)])
        if status in (2, 7):
            return (status, used, False, list(map(str, out)))
        stack.extend(map(str, out))
        if status == 1:
            return (1, used, True, stack)
    return (0, used, True, stack)
