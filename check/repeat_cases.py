"""REPEAT and REPEATBRK nested in all four combinations."""

import base64
import itertools
import json

from catch_cases import push
from cells.cases import bag
from slice_replay import replay


def op(brk):
    return bytes.fromhex("e314" if brk else "e4")


def request(row, v):
    a, b, k, m, n, g = row
    inner = bytes.fromhex(("a4", "db31", "f20b", "a4db31")[k])
    body = bytes([0x70 + m]) + push(inner) + op(b) + b"\xa4"
    code = push(body) + op(a) + b"\x79"
    args = [{"type": "int", "value": str(i)} for i in (100, 42, n)]
    return (
        json.dumps(
            {
                "global_version": v,
                "gas": {"max": g, "limit": g},
                "stack": args,
                "code": base64.b64encode(
                    bag([bytes([0, len(code) * 2]) + code])
                ).decode(),
            }
        )
        + "\n"
    )


def path(a, b, k, m, n):
    yield 18, 0
    yield 26 if a else 18, 0
    for _ in range(n):
        yield 18, 0
        yield 18, 0
        yield 26 if b else 18, 0
        for _ in range(m):
            if k in (0, 3):
                yield 18, 1
            if k == 0:
                yield 5, 0
            elif k == 2:
                yield 26, 0
                yield 50, 11
                return
            else:
                yield 26, 0
                if b:
                    break
                if not a:
                    yield 0, 2
                    return
                yield 18, 9
                yield 5, 0
                return
        yield 18, 1
        yield 5, 0
    yield 18, 9
    yield 5, 0


def unique():
    rows = []
    for q in itertools.product(
        range(2), range(2), range(4), (0, 1, 2, 5, 10), (0, 1, 2, 5, 32, 2**31 - 1)
    ):
        budgets = {0, 4096}
        gas = 0
        for cost, _ in path(*q):
            gas += cost
            if gas > 4096:
                break
            if cost and (q[-1] <= 2 or gas <= 180):
                budgets.update((gas - 1, gas, gas + 1))
        rows.extend((*q, g) for g in sorted(budgets))
    return rows


def model(index, row):
    return " ".join(map(str, [index, 2048, *row])) + "\n"


def expected(row):
    gas = 0
    stack = [100, 42]
    for cost, tag in path(*row[:-1]):
        gas += cost
        if gas > row[-1]:
            return 14, gas, [gas]
        if tag == 1:
            stack[1] += 1
        if tag == 2:
            return 1, gas, stack
        if tag == 11:
            return 11, gas, [0]
        if tag == 9:
            stack.append(9)
    return 0, gas, stack


def observation(row, status, gas, values):
    if (status, gas, values) != expected(row):
        raise ValueError(("nested loops", row, status, gas, values, expected(row)))
    return -14 if status == 14 else status, gas, status <= 1, list(map(str, values))


def repeats(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=unique(),
        count=14454,
        model=model,
        observation=observation,
        request=request,
        oracle_name="RepeatPair",
        name="repeat pair",
        plural="repeat pair rows",
    )
