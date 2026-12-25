"""Check the budget representatives of the existing public API projections."""

import hashlib
import itertools
import os
import subprocess
from pathlib import Path

import bls_cases
import custom_cases
import digest_cases
import signature_cases
import vm_profiles
from slice_replay import replay
from window_cases import TREE, VM, check_results

FAMILIES = (
    (digest_cases, "Digests", 800),
    (signature_cases, "PublicOps", 4000),
    (bls_cases, "PairingOps", 100000),
    (custom_cases, "VMExtensions", 100000),
)

COUNTS = (
    (
        74,
        633,
        100,
        485,
        "060d835a5bd413de6cfbca70d1abb292f75e3b620762df1903d272ace9ef53e0",
    ),
    (
        82,
        558,
        66,
        394,
        "7d30cea23addd43fa6e87fc6be91022cb101834dd76e588cf986355015448315",
    ),
    (
        83,
        604,
        82,
        438,
        "200d406a54e98c0fe73efbdb542d650141e50e869e6d701d9aaab6e3f2f9cea1",
    ),
    (
        21,
        126,
        28,
        84,
        "ac82acbab7ff5152b25d81bae6e6906c5a07237f3efa4bc1deee41db159e179e",
    ),
)
RECEIPT = "PASS CP0 budget representatives 59 intervals 260 selectors 1921 rows 3842 calls per VM on each build"


def select(n):
    if n == 2041:
        for k, width in enumerate((1, 6, 6, 6, 4, 4, 4, 5, 4, 1)):
            for s in range(16 if k == 9 else 1):
                for x in range(width):
                    yield k, s, x, 0
            if k:
                yield k, 0, 0, 1
                yield k, 0, 0, 2
        return
    for k in range({2042: 18, 2043: 24, 2044: 7}[n]):
        if n == 2042:
            tags = range(6) if k < 6 else (0, 1, 4, 5)
            if k == 3:
                tags = (0, 1, 3, 4, 5)
            if k == 12:
                tags = (0,)
            if k in (10, 16):
                tags = (0, 1, 2, 4, 5)
        elif n == 2043:
            tags = range(4)
            if k in (9, 18, 23):
                tags = (0,)
            if k in (6, 10, 15, 19):
                tags = (0, 2, 3)
        else:
            tags = range(3)
        for t in tags:
            yield k, t


def boundaries(n, selector, limit, fees):
    if not fees or any(c < 0 for c in fees) or sum(fees) > limit:
        raise ValueError("invalid charge list")
    cuts = list(itertools.accumulate(fees))
    ns = [cuts[-1], *(c - 1 for c in cuts), *cuts, 0, limit]
    if n == 2044:
        first, _, last = fees
        if first != 34 or last != (50 if selector[-1] == 2 else 5):
            raise ValueError("extension charge list")
        ns = [v for v in ns if v < 34 or v >= cuts[1]]
    return ns


def cases(d, n, module, limit):
    keys = list(select(n))
    previous = set(module.unique())
    if sorted(keys) != sorted({row[:-1] for row in previous}):
        raise ValueError("public selector coverage")
    oracle = Path(__file__).parent / "vm/Meters.lean"
    data = "".join(" ".join(map(str, [i, n, *k])) + "\n" for i, k in enumerate(keys))
    scanned = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        cwd=d,
        input=data.encode(),
        timeout=90,
    ).splitlines()
    rows = []
    for i, (key, raw) in enumerate(zip(keys, scanned, strict=True)):
        idx, size, *fields = map(int, raw.split())
        fees, ns = fields[:size], fields[size:]
        if i != idx or size < 1 or ns != boundaries(n, key, limit, fees):
            raise ValueError("budget representative mismatch")
        rows.extend((*key, v) for v in sorted(set(ns)))
    count, total, _, _, pin = COUNTS[n - 2041]
    transcript = "".join(module.model(i, r) for i, r in enumerate(rows)).encode()
    new = {(*key, 0) for key in keys} if n == 2041 else set()
    if (
        len(keys),
        len(rows),
        len(set(rows)),
        hashlib.sha256(transcript).hexdigest(),
    ) != (count, total, total, pin) or set(rows) - previous != new:
        raise ValueError("public budget inventory")
    return rows


def validate(log):
    for start, expect in [
        ("PASS CP0 budget", RECEIPT),
        *(
            (
                f"PASS slice {family} budget",
                f"PASS slice {family} budget representatives {count[1]}",
            )
            for (_, family, _), count in zip(FAMILIES, COUNTS, strict=True)
        ),
    ]:
        if [line for line in log.splitlines() if line.startswith(start)] != [expect]:
            raise ValueError("budget receipt")


def meter_cases(d, binary, tips):
    rust = Path(os.environ["LEANTOS_MAIN_TOOLS"]) / TREE / "conformance"
    if hashlib.sha256(rust.read_bytes()).hexdigest() != VM:
        raise ValueError(rust)
    original = [(os.environ["TRANSFER_CLI"], None), (rust, None)]
    latest = vm_profiles.tools(*tips)
    for n, (module, oracle, limit) in enumerate(FAMILIES, 2041):
        rows = cases(d, n, module, limit)
        expected = replay(
            d,
            binary,
            False,
            cases=rows,
            count=len(rows),
            model=module.model,
            observation=module.observation,
            request=module.request,
            oracle_name=oracle,
            name="meter",
            plural=oracle + " budget representatives",
        )
        if (
            sum(x[0] == 0 for x in expected),
            sum(x[0] == -14 for x in expected),
        ) != COUNTS[n - 2041][2:4]:
            raise ValueError("public budget outcomes")
        for v in (16, 17):
            payload = [module.request(row, v) for row in rows]
            if len(set(payload)) != len(rows):
                raise ValueError("duplicate budget request")
            data = "".join(payload).encode()
            base = None
            for pair in (original, latest):
                cpp, rs = [vm_profiles.driver(d, *side, data) for side in pair]
                check_results(v, rows, cpp, rs, expected)
                if base is not None and base != cpp:
                    raise ValueError("public budget result drift")
                base = cpp
    print(RECEIPT)
