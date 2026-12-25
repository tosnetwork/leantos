"""Check API call shapes over the reviewed public selectors and gas boundaries."""

import hashlib
import json
import subprocess
from collections import Counter
from pathlib import Path

import meter_cases
import return_chain
from compare import run

TAGS = {"int": 0, "null": 1, "slice": 2, "cell": 3, "builder": 4, "tuple": 5}


ORACLE = "f47b1a9ec5c72dc0f16c603ebe7527524214fd8f14d0c713020d79f1585f28c2"
RECEIPT = "PASS CP0 API stacks 59 intervals 260 selectors 336 empty 1585 marked 206 full 2127 rows per version 4254 calls per VM on each build"


def validate(log):
    if [
        line for line in log.splitlines() if line.startswith("PASS CP0 API stacks")
    ] != [RECEIPT]:
        raise ValueError("missing or extra API stack receipt")


def sentinels(mode, arity):
    if not 0 <= arity <= 8:
        raise ValueError("arity")
    if mode == 0:
        return []
    if mode == 1:
        return ["null", "-41", "42"]
    if mode == 2:
        return [str(i - 127) for i in range(255 - arity)]
    raise ValueError("stack mode")


def tag(value):
    if value == "null":
        return 1
    if value.startswith("slice:"):
        return 2
    if value.startswith("builder:"):
        return 4
    if value.startswith("(") and value.endswith(")"):
        return 5
    if value == str(int(value)):
        return 0
    raise ValueError("stack slot")


def request(row, v):
    n, selector, mode = row
    module = meter_cases.FAMILIES[n - 2041][0]
    o = json.loads(module.request(selector, v))
    args = o["stack"]
    xs = sentinels(mode, len(args))
    o["stack"] = [
        {"type": "null"} if x == "null" else {"type": "int", "value": x} for x in xs
    ] + args
    return json.dumps(o) + "\n"


def inspect_fields(line):
    mode, g, code, used, keys, size, arity, *rest = map(int, line.split())
    if (
        mode not in range(3)
        or keys not in (3, 5)
        or size not in (1, 2, 4)
        or not 0 <= arity <= 8
        or len(rest) < keys + size + arity
    ):
        raise ValueError("API shape fields")
    n, *key = rest[:keys]
    if not 2041 <= n <= 2044 or keys != (5 if n == 2041 else 3):
        raise ValueError("API family")
    values = rest[keys : keys + size]
    inputs = rest[keys + size : keys + size + arity]
    shape = rest[keys + size + arity :]
    return n, (*key, g), mode, code, used, values, inputs, shape


def check_budget_sets(rows):
    # Reproduce the exact selector and gas pairs of the preceding meter check.
    for n, (module, _, cap) in enumerate(meter_cases.FAMILIES, 2041):
        underflow_tag = {2041: 1, 2042: 4, 2043: 2, 2044: 2}[n]
        keys = list(meter_cases.select(n))
        marks = {key: set() for key in keys}
        full = set()
        for family, row, mode in rows:
            if family != n:
                continue
            key, g = row[:-1], row[-1]
            if key not in marks:
                raise ValueError("unknown selector")
            missing = key[-1] == underflow_tag
            if (mode == 0) != missing:
                raise ValueError("missing operand mode")
            if mode == 2:
                if g != cap or key in full:
                    raise ValueError("full stack budget")
                full.add(key)
            else:
                if g in marks[key]:
                    raise ValueError("duplicate budget")
                marks[key].add(g)
        if full != {key for key in keys if key[-1] != underflow_tag}:
            raise ValueError("full stack inventory")
        pairs = [(*key, g) for key in keys for g in sorted(marks[key])]
        count, total, _, _, pin = meter_cases.COUNTS[n - 2041]
        raw = "".join(module.model(i, row) for i, row in enumerate(pairs)).encode()
        if (len(keys), len(pairs), hashlib.sha256(raw).hexdigest()) != (
            count,
            total,
            pin,
        ):
            raise ValueError("API budget transcript")


def collect(d, binary, lines):
    rows = []
    steps = []
    expected = []
    metadata = []
    for i, line in enumerate(lines):
        n, selector, mode, code, used, values, inputs, shape = inspect_fields(line)
        module, _, cap = meter_cases.FAMILIES[n - 2041]
        if not 0 <= selector[-1] <= cap or (mode == 2 and selector[-1] != cap):
            raise ValueError("API budget")
        src = json.loads(module.request(selector, 16))["stack"]
        if [TAGS[x["type"]] for x in src] != inputs:
            raise ValueError(("input shape", selector, inputs))
        xs = sentinels(mode, len(src))
        status, spent, ok, out = module.observation(selector, code, used, values)
        if ok:
            out = xs + out
        if [tag(x) for x in out] != shape:
            raise ValueError(("output shape", n, selector, shape, out))
        rows.append((n, selector, mode))
        steps.append(module.model(i, selector))
        metadata.append([i, code, used, *values])
        expected.append((status, spent, ok, out))
    for start in range(0, len(steps), 64):
        out = run(d, binary, *"".join(steps[start : start + 64]).split()).splitlines()
        if [list(map(int, line.split())) for line in out] != metadata[
            start : start + 64
        ]:
            raise ValueError("Rattle stack call")
    check_budget_sets(rows)
    keys = {(n, row[:-1]) for n, row, mode in rows}
    domain = {(n, k) for n in range(2041, 2045) for k in meter_cases.select(n)}
    if keys != domain or len(keys) != 260 or len({(n, k[0]) for n, k in keys}) != 59:
        raise ValueError("API selector inventory")
    if (
        len(rows) != 2127
        or len(set(rows)) != 2127
        or Counter(x[2] for x in rows) != {1: 1585, 0: 336, 2: 206}
    ):
        raise ValueError("API stack inventory")
    if (
        Counter(x[0] for x in expected)
        != {-14: 1401, 0: 414, 7: 141, 2: 108, 5: 39, 9: 24}
        or max(len(x[3]) for x in expected) != 257
    ):
        raise ValueError("API stack outcomes")
    return rows, expected


def verify(d, tips, binary):
    oracle = Path(__file__).parent / "vm/ProfileStack.lean"
    payload = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle], cwd=d, timeout=90
    )
    if hashlib.sha256(payload).hexdigest() != ORACLE:
        raise ValueError("API stack transcript")
    rows, expected = collect(d, binary, payload.splitlines())
    return_chain.check_clients(d, tips, rows, request, expected)
    print(RECEIPT)
