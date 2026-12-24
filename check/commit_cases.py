"""Observe both saved roots across a call or jump with two optional commits."""

import base64
import hashlib
import itertools
import json

from cells.cases import bag
from register_cases import cont, pop
from slice_replay import replay

COMMIT = bytes.fromhex("f80f")
THROW = bytes.fromhex("f210")
LEAVES = tuple(bytes([0, 2, n]) for n in (1, 2, 4, 3))


def request(row, v):
    mask, jump, kind, tail, g = row
    target = (
        pop(4)
        + (COMMIT if mask & 2 else b"")
        + pop(5)
        + (b"", bytes.fromhex("db30"), bytes.fromhex("db31"), THROW)[kind]
    )
    code = (
        b"\x88"
        + pop(4)
        + b"\x88"
        + pop(5)
        + (COMMIT if mask & 1 else b"")
        + b"\x88\x88"
        + cont(target)
        + bytes([216 + jump])
        + (THROW if tail else b"\x77")
    )
    body = bytes([4, 2 * len(code)]) + code + bytes([1, 2, 3, 4])
    return (
        json.dumps(
            {
                "global_version": v,
                "gas": {"limit": g, "max": g},
                "stack": [],
                "code": base64.b64encode(bag([body, *LEAVES])).decode(),
            }
        )
        + "\n"
    )


def events(mask, jump, kind, tail):
    # A charge precedes its effect. Tags 1..4 write cell markers, 5 saves both
    # slots and 6 pushes the caller marker. Tag 0 leaves these values unchanged.
    yield 18, 0
    yield 26, 1
    yield 18, 0
    yield 26, 2
    if mask & 1:
        yield 26, 5
    for _ in range(4):
        yield 18, 0
    yield 26, 3
    if mask & 2:
        yield 26, 5
    yield 26, 4
    yield (5 if kind == 0 else 26), 0
    if kind == 3:
        yield 50, 0
    elif kind < 2 and not jump:
        if tail:
            yield 26, 0
            yield 50, 0
        else:
            yield 18, 6
            yield 5, 0


def unique():
    rows = []
    for q in itertools.product(range(4), range(2), range(4), range(2)):
        n = 0
        budgets = {0, 400}
        for charge, _ in events(*q):
            n += charge
            budgets.update([n - 1, n, n + 1])
        rows.extend((*q, g) for g in sorted(budgets))
    return rows


def model(index, row):
    return " ".join(map(str, [index, 2045, *row])) + "\n"


def expected(row):
    mask, jump, kind, tail, g = row
    gas = 0
    live = [0, 0]
    saved = [0, 0]
    stack = []
    for charge, effect in events(mask, jump, kind, tail):
        gas += charge
        if gas > g:
            return 14, gas, [*saved, gas]
        if 1 <= effect <= 4:
            live[(effect - 1) % 2] = effect
        if effect == 5:
            saved = live.copy()
        if effect == 6:
            stack.append(7)
    if kind == 3 or (not jump and kind < 2 and tail):
        return 16, gas, [*saved, 0]
    return int(kind == 2), gas, [*live, *stack]


def observation(row, status, gas, values):
    if (status, gas, values) != expected(row):
        raise ValueError(("committed state", row, status, gas, values))
    return (
        -14 if status == 14 else status,
        gas,
        bool(values[0]),
        list(map(str, values[2:])),
    )


def digest(value):
    return hashlib.sha256(bytes([0, 2, value])).hexdigest().upper() if value else None


def roots(row, _obs, native):
    for key, value in zip(("c4_hash", "c5_hash"), expected(row)[2][:2], strict=True):
        if native[key] != digest(value):
            raise ValueError(("saved root", row, key, native[key], digest(value)))


def checkpoints(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=unique(),
        count=2576,
        model=model,
        observation=observation,
        request=request,
        check_native=roots,
        oracle_name="Checkpoint",
        name="checkpoint",
        plural="checkpoint rows",
    )
