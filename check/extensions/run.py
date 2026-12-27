"""VM wrapper checks for the seven extension opcodes at the fixture boundary."""

import argparse
import hashlib
import itertools
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import catalog
import controls
import relay_driver
from fixtures import CHECK, HERE, load, need, pair, payloads, tracks

sys.path.insert(0, str(CHECK))
import relay_map

ARITIES = [n for n in (4, 3, 5, 4, 8, 8, 5) for _ in (0, 1)]
WIDTHS = [8 if k == 4 else 1 for k in range(7) for _ in (0, 1)]
EMPTY = hashlib.sha256(bytes(2)).hexdigest().upper()


def plans():
    keys = []
    result = []
    for line in (HERE / "plans.tsv").read_text().splitlines():
        k, *xs = map(int, line.split())
        keys.append(k)
        result.append(xs)
    need(keys == list(range(14)), "plan keys")
    return result


THEOREMS = {
    "Pair": [
        "rebate",
        "covered",
        "paid",
        "firstShort",
        "collapse",
        "projection",
        "exactPrice",
        "symmetry",
        "success",
        "saving",
        "lastUnit",
        "handoff",
        "preserved",
        "immediate",
        "fresh",
        "join",
        "cache",
        "order",
        "sameCost",
    ],
    "Bridge": [
        "empty",
        "bounds",
        "observed",
        "updated",
        "dynamic",
        "unique",
        "stepFee",
        "concatFee",
        "frozen",
        "snapshot",
        "over",
        "classify",
        "onPlans",
        "execution",
        "project",
        "popExact",
        "pushExact",
        "compose",
        "pairRun",
    ],
    "Acceptance": ["success", "costBound", "phaseBound", "bound", "general"],
    "RelayWire": [
        "metadata",
        "parse",
        "tokenDomain",
        "lengths",
        "dims",
        "shape",
        "gas",
        "single",
        "segment",
        "start",
        "complete",
        "badHeader",
        "short",
        "liftToken",
        "liftPlan",
        "tariff",
        "stopAfter",
        "lookup",
        "fromCatalog",
        "badTag",
        "shortFrame",
        "parsed",
        "headerIff",
        "accepted",
        "exact",
    ],
}


def compile_all(tmp, rates, antt):
    (tmp / "Machine.lean").write_text(catalog.machine())
    for name in ["Segments", "Blocks"]:
        (tmp / f"{name}.lean").write_bytes(
            (CHECK / "compound" / f"{name}.lean").read_bytes()
        )
    inventory = {}
    for module, expected_names in THEOREMS.items():
        src = (HERE / f"{module}.lean").read_text()
        names = re.findall(r"^theorem (\w+)", src, re.MULTILINE)
        need(names == expected_names, "theorem count " + module)
        inventory[module] = [module + "." + n for n in names]
        (tmp / f"{module}.lean").write_text(
            src + "".join("#print axioms " + name + "\n" for name in inventory[module])
        )
    (tmp / "PlanData.lean").write_text(
        f"import Pair\ndef plans : Array Pair.Plan := #{rates}\ndef arities : Array Nat := #{ARITIES}\ndef widths : Array Nat := #{WIDTHS}\n"
    )
    shared, spec = relay_map.programs()
    (tmp / "Maps.lean").write_text(
        "import Bridge\nimport PlanData\n"
        + shared
        + "\n"
        + (HERE / "Maps.lean").read_text()
    )
    inventory["Maps"] = ["RelayMap." + name for name in relay_map.FACTS]
    if antt:
        relay_map.check_antt(tmp, spec)
    for name in ("Machine", "Segments", "Blocks", *THEOREMS, "PlanData", "Maps"):
        raw = lean(tmp, "-o", name + ".olean", name + ".lean")
        if name in inventory:
            lines = raw.decode().splitlines()
            need(
                [line.split("'")[1] for line in lines] == inventory[name],
                "axiom inventory",
            )
            for line in lines:
                need(
                    re.fullmatch(
                        r"'(?:Pair|Bridge|Acceptance|RelayWire|RelayMap)\.\w+' (?:does not depend on any axioms|depends on axioms: \[(?:propext|Classical\.choice|Quot\.sound)(?:, (?:propext|Classical\.choice|Quot\.sound))*\])",
                        line,
                    ),
                    "axiom list",
                )
    print("PASS seven extension pair Lean maps")
    print("Lean audited", {k: len(v) for k, v in inventory.items()}, flush=True)


def lean(tmp, *args, data=None):
    p = subprocess.run(
        ["lean", "-j1", "-M1536", "-DwarningAsError=true", *args],
        cwd=tmp,
        env={**os.environ, "LEAN_PATH": str(tmp)},
        capture_output=True,
        input=data,
        check=False,
        timeout=150,
    )
    if p.returncode or p.stderr:
        raise RuntimeError(p.stdout[-1500:].decode() + p.stderr.decode())
    return p.stdout


def fees(a, b):
    seen = set()

    def value(v):
        if v > 0:
            return v
        need(v < 0, "zero rate")
        if v in seen:
            return 25
        seen.add(v)
        return 100

    first = [value(x) for x in a]
    second = [value(x) for x in b]
    return (
        [(34, 2)]
        + [(x, 2) for x in first]
        + [(26, 3), (34, 4)]
        + [(x, 4) for x in second]
        + [(5, 5)]
    )


def examples(rates):
    for i, j in itertools.product(range(14), repeat=2):
        schedule = fees(rates[i], rates[j])
        for g in sorted(
            {
                x - d
                for x in itertools.accumulate(p[0] for p in schedule)
                for d in (0, 1)
            }
            | {0}
        ):
            yield i, j, g


def originals(rates):
    for k, t in itertools.product(range(7), range(3)):
        end = 84 if t == 2 else sum(x if x > 0 else 100 for x in rates[2 * k + t]) + 39
        values = (
            (0, 33, 34, 83, 84, 100000)
            if t == 2
            else (0, 33, end - 5, end - 1, end, 100000)
        )
        for g in values:
            yield (2044, k, t, g)


def wire(rows):
    return "".join(
        " ".join(map(str, [idx, *row])) + "\n" for idx, row in enumerate(rows)
    ).encode()


def population(rows):
    need(
        len(rows) == 19292 and len(set(rows)) == 19292,
        "duplicate or missing pair request",
    )
    need(
        {r[:2] for r in rows} == set(itertools.product(range(14), repeat=2)),
        "pair population",
    )
    data = wire(rows)
    need(
        hashlib.sha256(data).hexdigest()
        == "57c325d2a829a4b787d7636e8114bf504de2efe604e9991d6bffb85bc296f176",
        "budget population",
    )
    return data


def reject_substitution(rows):
    need(rows[0] == (0, 0, 0), "first row")
    for change, why in [
        ((0, 0, 1), "budget population"),
        (rows[1], "duplicate or missing pair request"),
    ]:
        try:
            population([change, *rows[1:]])
        except ValueError as exc:
            need(str(exc) == why, str(exc))
        else:
            raise ValueError("accepted " + why)
    print("Extension check rejected 2 request substitutions")


def expected(idx, row, rates, outputs, line):
    i, j, g = row
    used = 0
    status, steps = 0, 4
    for fee, count in fees(rates[i], rates[j]):
        used += fee
        if used > g:
            status, steps = 14, count
            break
    hits = len({x for x in rates[i] if x < 0}.intersection(rates[j]))
    arg = (ARITIES[j] - 1) * 16 + WIDTHS[i] - 1
    tags = [j] * WIDTHS[j] + [i] * WIDTHS[i] + [41, 42]
    need(
        list(map(int, line.split())) == [idx, status, used, steps, arg, hits, *tags],
        ("Lean observation", i, j, g),
    )
    return {
        "exit_code": -status,
        "gas_used": used,
        "steps": steps,
        "committed": status == 0,
        "stack": [str(used)] if status else ["41", "-7"] + outputs[i] + outputs[j],
        "c4_hash": None if status else EMPTY,
        "c5_hash": None if status else EMPTY,
    }


def replay(tmp, rates, driver, clients, stacks, pair_driver):
    src = HERE / "Replay.lean"
    old = list(originals(rates))
    orig = lean(tmp, "--run", src, data=wire(old))
    need(len(orig.splitlines()) == 126, "original count")
    if driver:
        need(
            subprocess.check_output([driver, *wire(old).split()], cwd=tmp, timeout=30)
            == orig,
            "Rattle projection",
        )
    print(
        "Single rows 126",
        hashlib.sha256(orig).hexdigest(),
        "Rattle",
        "matched" if driver else "not requested",
    )
    # Code 2045 selects a synthetic repeated read outside the public fixtures.
    rates_alt = [x[:] for x in rates]
    rates_alt[13] = [500, 3000, -206, -206]
    schedule = fees(rates_alt[12], rates_alt[13])
    budgets = sorted(
        {0}
        | {n - d for n in itertools.accumulate(c for c, _ in schedule) for d in (0, 1)}
    )
    probes = [(12, 13, g) for g in budgets]
    raw = lean(tmp, "--run", src, data=wire([(2045, *p) for p in probes]))
    for key, (line, g) in enumerate(zip(raw.splitlines(), budgets, strict=True)):
        status, used, steps = 0, 0, 4
        for c, mark in schedule:
            used += c
            if used > g:
                status, steps = 14, mark
                break
        need(
            list(map(int, line.split()))
            == [key, status, used, steps, 64, 1, 13, 12, 41, 42],
            ("repeated read", g),
        )
    need(budgets[-1] == 7424 and len(budgets) == 25, "probe count")
    print("Repeated-read probes", len(probes))
    if pair_driver:
        relay_driver.repeated(tmp, pair_driver, rates, probes, raw)
    outputs = payloads()
    rows = list(examples(rates))
    data = population(rows)
    reject_substitution(rows)
    observation = lean(tmp, "--run", src, data=data)
    lines = observation.splitlines()
    need(
        hashlib.sha256(observation).hexdigest()
        == "5ad2598d4dbc524aa97ee40da39fa6c8bd2b2c7f2cda60b6188a9a0a518a8876",
        "pair transcript",
    )
    if pair_driver:
        relay_driver.verify(tmp, pair_driver, rates, rows, observation)
        print(
            "PASS extension pair Rattle 19292 public rows 25 synthetic probes 2 cache controls"
        )
    receipts = [
        expected(i, r, rates, outputs, line)
        for i, (r, line) in enumerate(zip(rows, lines, strict=True))
    ]
    print(
        "Pairs",
        len({r[:2] for r in rows}),
        "rows",
        len(rows),
        hashlib.sha256(data).hexdigest(),
        Counter((x["exit_code"], x["steps"]) for x in receipts),
        flush=True,
    )
    if clients:
        digest = hashlib.sha256()
        for v in (16, 17):
            for first in range(0, len(rows), 96):
                chunk = rows[first : first + 96]
                expected_rows = receipts[first : first + 96]
                data = "".join(
                    json.dumps(pair(i, j, stacks, outputs, v, g)) + "\n"
                    for i, j, g in chunk
                ).encode()
                digest.update(data)
                for client in clients:
                    raw = subprocess.run(
                        [client, "vm"],
                        cwd=tmp,
                        capture_output=True,
                        input=data,
                        timeout=60,
                        check=True,
                    )
                    results = list(map(json.loads, raw.stdout.splitlines()))
                    for r, got, want in zip(chunk, results, expected_rows, strict=True):
                        need(got == want, (client.name, v, r, got, want))
                    digest.update(json.dumps(results, sort_keys=True).encode())
        print("Both native clients, per client", len(rows) * 2, digest.hexdigest())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--driver", type=Path)
    parser.add_argument("--pair-driver", type=Path)
    parser.add_argument("--antt", action="store_true")
    parser.add_argument("--tos", type=Path)
    parser.add_argument("--clients", nargs=2, type=Path)
    opts = parser.parse_args()
    driver = opts.driver.resolve(strict=True) if opts.driver else None
    pair_driver = opts.pair_driver.resolve(strict=True) if opts.pair_driver else None
    clients = [p.resolve(strict=True) for p in opts.clients or []]
    need(
        not clients or (opts.tos and len(set(clients)) == 2),
        "native clients require --tos and two executables",
    )
    catalog.check()
    controls.check_sources()
    controls.coverage()
    rates = plans()
    stacks = load(opts.tos) if opts.tos else None
    if stacks:
        need(
            tracks(stacks) == rates
            and list(map(len, stacks)) == ARITIES
            and list(map(len, payloads())) == WIDTHS,
            "fixture shape and fees",
        )
    with tempfile.TemporaryDirectory() as name:
        tmp = Path(name)
        compile_all(tmp, rates, opts.antt)
        controls.negative(tmp)
        replay(tmp, rates, driver, clients, stacks, pair_driver)
    print(
        "PASS extension pairs 68 theorems 19 controls 19292 public rows 25 synthetic probes"
    )


if __name__ == "__main__":
    main()
