"""External-message credit and a two-instruction prefix before nested returns."""

import base64
import hashlib
import json
import subprocess
from collections import Counter
from pathlib import Path

import credit_cases
import return_chain
from cells.cases import bag
from compare import run

SOURCE = "33962d2ac654fed1a4662c6a7940a93d75aaf349514480a8631c41b6bbb4b316"
RECEIPT = "PASS CP0 credit returns 8092 prefix probes 55314 rows per version 110628 calls per VM on each build"


def validate(log):
    if [
        line for line in log.splitlines() if line.startswith("PASS CP0 credit returns")
    ] != [RECEIPT]:
        raise ValueError("missing or extra credit return receipt")


def samples():
    for gas, code in return_chain.samples():
        if gas == 800:
            yield 0, 1, 26, 10000, code
            continue
        # Vary the purchased limit after a paid ACCEPT and COMMIT.
        yield 0, 1, 26, 52 + gas, code
        yield 0, gas + 54, 26, 10000, code
        yield 1, gas + 54, 52, 10000, code
        yield 1, 1, 52 + gas, 10000, code
    # The same cap/credit/limit boundary matrix for returns and leaf faults.
    for a, b, t, c, m in credit_cases.unique():
        if t == 1:
            for leaf in ["db3079", "db3179", "dc79", "6de30879"]:
                yield a, b, c, m, bytes.fromhex(leaf)


def request(row, v):
    a, b, c, m, body = row
    code = (
        bytes.fromhex(
            "".join("f800" if k == 0 else "f80f" if k == 1 else "f801" for k in [a, b])
        )
        + body
    )
    raw = bag([bytes([0, 2 * len(code)]) + code])
    return (
        json.dumps(
            {
                "stack": [
                    {"type": "int", "value": str(k - 2)} for k in (b, a) if k >= 2
                ],
                "code": base64.b64encode(raw).decode(),
                "gas": {"max": m, "limit": 0, "credit": c},
                "global_version": v,
            }
        )
        + "\n"
    )


def prefix_table(d, binary, rows):
    keys = list(dict.fromkeys(row[:4] for row in rows))
    # The trailing THROW probe captures the prefix snapshot even on failure.
    probes = [(a, b, 1, c, m) for a, b, c, m in keys]
    lines = [credit_cases.model(i, r) for i, r in enumerate(probes)]
    table = {}
    for start in range(0, len(lines), 64):
        raw = run(d, binary, *"".join(lines[start : start + 64]).split()).splitlines()
        for i, line in zip(range(start, min(start + 64, len(lines))), raw, strict=True):
            idx, status, n, *values = map(int, line.split())
            if idx != i:
                raise ValueError("credit index")
            credit_cases.observation(probes[i], status, n, values)
            table[keys[i]] = n, *values[:3]
    if len(table) != 8092:
        raise ValueError("prefix table")
    return table


def compose(row, prefix, steps):
    n, saved, c, budget = prefix[row[:4]]
    # A successful prefix always reaches at least the 78-gas THROW charge.
    if n <= 52:
        return 14, n, c, budget, saved, n
    status, used, ok, stack = return_chain.compose(steps, (budget - 52, row[-1]))
    total = 52 + used
    if status == -14:
        return 14, total, c, budget, saved, total
    return status, total, c, budget, int(saved or ok), *map(int, stack)


def outcome(i, line, target):
    idx, *facts = map(int, line.split())
    if idx != i or tuple(facts) != target:
        raise ValueError(("credit composition", i, facts, target))
    status, total, _, _, saved, *values = facts
    return -14 if status == 14 else status, total, bool(saved), list(map(str, values))


def verify(d, tips, binary):
    rows = list(dict.fromkeys(samples()))
    oracle = Path(__file__).parent / "vm/CreditReturn.lean"
    lines = "".join(
        " ".join(map(str, [i, *r[:4], *r[-1]])) + "\n" for i, r in enumerate(rows)
    )
    if len(rows) != 55314 or hashlib.sha256(lines.encode()).hexdigest() != SOURCE:
        raise ValueError("credit return inventory")
    out = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        input=lines.encode(),
        cwd=d,
        timeout=90,
    ).splitlines()
    prefix = prefix_table(d, binary, rows)
    steps = return_chain.projections(d, binary)
    expected = []
    for i, (row, line) in enumerate(zip(rows, out, strict=True)):
        expected.append(outcome(i, line, compose(row, prefix, steps)))
    if Counter((x[0], x[2]) for x in expected) != {
        (-14, False): 24335,
        (-14, True): 8085,
        (1, True): 6885,
        (0, True): 6749,
        (2, True): 4027,
        (7, True): 3857,
        (2, False): 866,
        (7, False): 510,
    }:
        raise ValueError("credit receipt counts")
    return_chain.check_clients(d, tips, rows, request, expected)
    print(RECEIPT)
