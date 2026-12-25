"""Check 73 candidate summaries against 417 recorded validator runs."""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
from frames import require
from rebuild import CI_REV, FAMILIES, REV, STAGES, digest, encode, extract, stage

SUMMARY = "f43e4751e132a16787ae2730e4158ef3830b55c227e2556bea75e56afbbe2cc2"
OBSERVED = "2294f02e7cad17027b5e70eca8478c48960ea2ca7c958a7380af877a4a6b897e"
MODES = ("stock", "factory", "loader", "miss", "live", "fabric", "disk")
THEOREMS = (
    "attempts",
    "fallback",
    "firstMiss",
    "noCall",
    "allCalls",
    "positive",
    "exactUnit",
    "coverage",
    "unknown",
    "composite",
    "entry",
    "success",
    "early",
)


def summaries(data):
    cases = []
    for row in data.decode("ascii").splitlines():
        f, name, *rest = row.split()
        values = list(map(int, rest[:11]))
        first, full, key = rest[11:]
        fake, parents, *bits = values[:6]
        same, cuts, n, virt, pruned = values[6:]
        require(
            all(x in (0, 1) for x in [fake, same, *bits]) and parents in (1, 2), "flags"
        )
        require(0 <= pruned <= virt <= n <= 4000 and 0 <= cuts <= 4000, "bounds")
        require(
            all(re.fullmatch(r"[0-9a-f]{64}", h) for h in (first, full, key)),
            "key digest",
        )
        require(not same or n == 0, "same-root reads")
        require(n or first == full == digest(b""), "empty reads")
        require(same or cuts <= n, "edge multiplicity")
        cases.append((f, name, *values, first, full, key))
    require(len(cases) == len({r[:2] for r in cases}) == 73, "contexts")
    require(
        Counter(x[0] for x in cases)
        == dict(zip(FAMILIES, (40, 22, 9, 2), strict=True)),
        "families",
    )
    require(
        Counter(stage(x[4:8]) for x in cases) == {0: 25, 1: 12, 2: 12, 3: 24},
        "decisions",
    )
    require(digest(data) == SUMMARY and encode(cases) == data, "summary digest")
    return cases


def inputs(cases):
    for c in cases:
        fake = c[2]
        bits = c[4:8]
        same, _, n, virtual, pruned = c[8:13]
        for mode in MODES:
            if mode in ("fabric", "disk") and fake:
                continue
            if mode == "disk" and (stage(bits) or not n or virtual or pruned):
                continue
            yield (
                c,
                mode,
                (
                    *bits,
                    fake,
                    int(mode not in ("factory", "stock")),
                    int(mode != "loader"),
                    int(mode == "miss"),
                    same,
                    n,
                ),
            )


def lean(folder, *args):
    p = subprocess.run(
        ["lean", "-j1", "-M700", "-DwarningAsError=true", *args],
        check=False,
        env={**os.environ, "LEAN_PATH": str(folder)},
        cwd=folder,
        capture_output=True,
        timeout=60,
    )
    if p.returncode or p.stderr:
        raise RuntimeError((p.stdout + p.stderr)[-1600:].decode())
    return p.stdout


def oracle(commands):
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        src = (HERE / "Gate.lean").read_text()
        require(
            tuple(re.findall(r"^theorem (\w+)", src, re.MULTILINE)) == THEOREMS,
            "theorem list",
        )
        (folder / "Gate.lean").write_text(src)
        (folder / "Audit.lean").write_text(
            "import Gate\n"
            + "".join(f"#print axioms Gate.{name}\n" for name in THEOREMS)
        )
        (folder / "Driver.lean").write_bytes((HERE / "Driver.lean").read_bytes())
        (folder / "inputs.txt").write_bytes(encode(commands))
        require(not lean(folder, "-o", "Gate.olean", "Gate.lean"), "compilation")
        lines = lean(folder, "Audit.lean").decode().splitlines()
        for line, name in zip(lines, THEOREMS, strict=True):
            require(
                line
                in (
                    f"'Gate.{name}' does not depend on any axioms",
                    f"'Gate.{name}' depends on axioms: [propext]",
                    f"'Gate.{name}' depends on axioms: [propext, Classical.choice]",
                    f"'Gate.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]",
                ),
                "axiom inventory",
            )
        return lean(folder, "--run", "Driver.lean").decode().splitlines()


def predict(requests, results):
    totals = Counter()
    rows = []
    for (case, mode, _), result in zip(requests, results, strict=True):
        family, name, fake, parents, *_ = case
        same, cuts, n, virt, pruned, first, full, root = case[8:]
        decision, f, l, count, fallback = map(int, result.split())
        require(decision == stage(case[4:8]), "phase")
        require(f in (0, 1) and l in (0, 1) and fallback in (0, 1), "event flags")
        require(count in (0, 1, n) and count <= n, "read count")
        # Check attempted acquisitions before masking unobservable stock events.
        entered = decision in (0, 3) and not fake
        require(
            (f, l) == (entered, entered and mode not in ("factory", "stock")),
            "provider acquisition",
        )
        # The unmodified offline provider exposes only its fallback log.
        if mode == "stock":
            f = l = 0
        trace = json.dumps("F" * f + "L" * l + "R" * count)
        keys = digest(b"") if not count else full if count == n else first
        rows.append(
            (
                family,
                name,
                STAGES[decision],
                fake,
                parents,
                cuts,
                0,
                0,
                mode,
                fallback,
                trace,
                count,
                keys,
                root if decision == 0 else "-",
                n,
                virt,
                pruned,
                same,
            )
        )
        totals[mode, "rows"] += 1
        totals[mode, "reads"] += count
        totals[mode, "fallbacks"] += fallback
    require(len(rows) == 417, "request population")
    return encode(rows), totals


def compare(actual):
    require(digest(actual) == OBSERVED, "receipt digest")


def reject(fn, label):
    try:
        fn()
    except ValueError as e:
        if str(e) != label:
            raise
    else:
        raise RuntimeError("missed control " + label)


def controls(cases, requests, results, trace):
    reject(lambda: summaries(encode(cases[:-1])), "contexts")
    reject(lambda: summaries(encode(cases[::-1])), "summary digest")
    reject(
        lambda: summaries(encode(cases).replace(cases[0][-2].encode(), b"0" * 64, 1)),
        "summary digest",
    )
    for i, col, new, label in [
        (0, 0, "1", "phase"),
        (0, 1, "1", "provider acquisition"),
        (0, 4, "0", "receipt digest"),
    ]:
        changed = results.copy()
        fields = changed[i].split()
        fields[col] = new
        changed[i] = " ".join(fields)
        reject(lambda changed=changed: compare(predict(requests, changed)[0]), label)
    reject(lambda: compare(trace[:-1]), "receipt digest")
    reject(
        lambda: compare(trace + trace.splitlines(keepends=True)[0]), "receipt digest"
    )
    # Replacing repeated edges with one read per unique cut must fail.
    omit = next(
        i
        for i, r in enumerate(requests)
        if r[1] == "live" and int(results[i].split()[3]) > 1000 and r[0][9] < r[0][10]
    )
    fields = results[omit].split()
    fields[3] = str(requests[omit][0][9])
    altered = results.copy()
    altered[omit] = " ".join(fields)
    reject(lambda: predict(requests, altered), "read count")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--rtos", type=Path, help="rebuild from the pinned RTOS Git object"
    )
    parser.add_argument(
        "--receipts", type=Path, help="also compare locally recorded candidate receipts"
    )
    parser.add_argument(
        "--fixture-revision",
        choices=(REV, CI_REV),
        help="use one of two pins with identical fixture bytes",
    )
    args = parser.parse_args()
    if args.fixture_revision and not args.rtos:
        parser.error("--fixture-revision requires --rtos")
    data = (HERE / "candidates.txt").read_bytes()
    cases = summaries(data)
    if args.rtos:
        require(
            encode(extract(args.rtos, args.fixture_revision or REV)) == data,
            "candidate reconstruction",
        )
        print("Rebuilt 73 contexts, 5 reversed parent pairs and 11 BOC edits rejected")
    requests = list(inputs(cases))
    results = oracle([r[2] for r in requests])
    trace, totals = predict(requests, results)
    compare(trace)
    controls(cases, requests, results, trace)
    if args.receipts:
        require(args.receipts.read_bytes() == trace, "observed rows")
        print("Local receipts matched")
    print(
        "13 theorems, 9 negative controls, 417 predictions matched the recorded digest"
    )
    for m in MODES:
        print(m, *[totals[m, k] for k in ("rows", "reads", "fallbacks")])


if __name__ == "__main__":
    main()
