"""Nested TRY with distinct ret, handler, rethrow and caller markers."""

import base64
import json

from catch_cases import push
from cells.cases import bag
from slice_replay import replay


def part(mask, i):
    if mask & (1 << i):
        return bytes([0xF2, 11 + i])
    return bytes([0x71 + i])


def request(row, v):
    depth, mask, g = row
    body = part(mask, 0)
    for n in range(1, depth + 1):
        inner = push(body) if n <= 2 else bytes([0x8E, len(body)]) + body
        body = inner + push(part(mask, 2 * n - 1)) + b"\xf2\xff" + part(mask, 2 * n)
    data = bag([bytes([0, 2 * len(body)]) + body])
    return (
        json.dumps(
            {
                "global_version": v,
                "gas": {"limit": g, "max": g},
                "stack": [
                    {"type": "int", "value": "100"},
                    {"type": "int", "value": "101"},
                ],
                "code": base64.b64encode(data).decode(),
            }
        )
        + "\n"
    )


def path(depth, mask):
    steps = []
    stack = [100, 101]

    def piece(i):
        if mask & (1 << i):
            steps.extend((26, 50))
            return 11 + i
        stack.append(1 + i)
        steps.extend((18, 5))
        return 0

    for n in range(depth, 0, -1):
        steps.extend((26 if n > 2 else 18, 18, 26))
    code = piece(0)
    for n in range(1, depth + 1):
        if code:
            stack = [0, code]
            code = piece(2 * n - 1)
        if not code:
            code = piece(2 * n)
    return steps, code, [0] if code else stack


def unique():
    rows = []
    for depth in (2, 3, 4):
        for mask in range(1 << (2 * depth + 1)):
            cost = 0
            budgets = {0, 1000}
            for c in path(depth, mask)[0]:
                cost += c
                budgets.update((cost - 1, cost, cost + 1))
            rows.extend((depth, mask, g) for g in sorted(budgets))
    return rows


def model(index, row):
    return " ".join(map(str, [index, 2046, *row])) + "\n"


def expected(row):
    steps, code, values = path(*row[:2])
    gas = 0
    for c in steps:
        gas += c
        if gas > row[2]:
            return 14, gas, [gas]
    return code, gas, values


def observation(row, status, gas, values):
    if (status, gas, values) != expected(row):
        raise ValueError(("handler scope", row, status, gas, values, expected(row)))
    return (
        -14 if status == 14 and gas > row[2] else status,
        gas,
        status == 0,
        list(map(str, values)),
    )


def nested(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=unique(),
        count=47364,
        model=model,
        observation=observation,
        request=request,
        oracle_name="Nested",
        name="nested try",
        plural="nested try rows",
    )
