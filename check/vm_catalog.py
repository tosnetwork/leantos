"""Index family-level evidence without treating a replay as an all-input proof."""

import argparse
import csv
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

import api_stack
import credit_return
import meter_cases
import return_chain
import vm_profiles
from compare import ROOT
from vm_map import PROOFS

HERE = ROOT / "check/vm"
EARLY = {
    "Dispatch": "dispatch short",
    "Small": "gas success rollback boundary",
    "Shuffle": "within involution restore shuffleSuccess shuffleBoundary",
    "Compound": "allWithin successOrigin compoundBoundary",
}
OPEN = {
    "Metadata": ("CLEVEL", "d76600"),
    "OpenCell": ("XLOADQ", "d73b00"),
    "Store": ("STBREFQ STBREFRQ", "cf1900 cf1d00"),
    "IntegerStore": ("integer store", "ca0000 cb0000 cf0000 cf0800 cf2800"),
    "BitStore": ("STZEROES STONES", "cf4000 cf4100"),
    "SpecialEnd": ("ENDXC", "cf2300"),
    "Address": ("FA52-55 address tail", "fa5200 fa5300 fa5400 fa5500"),
}
PUBLIC = {"Digests", "PublicOps", "PairingOps", "VMExtensions"}


def proofs(source, audited=None):
    expected = []
    groups = defaultdict(list)
    early = {name: k for k, names in EARLY.items() for name in names.split()}
    namespace = ""
    for line in source.splitlines():
        if line.startswith("namespace Machine"):
            namespace = line.split()[1]
        if line.startswith("theorem "):
            name = line.split()[1]
            full = name if name.startswith("Machine.") else namespace + "." + name
            expected.append(full)
            key = early.get(name) if full.count(".") == 1 else full.split(".")[1]
            if not key:
                raise ValueError(("unknown Machine theorem", name))
            groups[key].append(full)
    printed = re.findall(r"^#print axioms (Machine\.\S+)$", source, re.MULTILINE)
    if len(expected) != len(set(expected)) or Counter(expected) != Counter(printed):
        raise ValueError("Machine declarations and proof reports")
    if audited is not None and Counter(expected) != Counter(audited):
        raise ValueError("Machine audit names")
    return groups


# The first five replay groups share one dispatch receipt per source pair.
STACK = ("arithmetic", "shuffle", "compound", "dynamic", "tuple")
IRREGULAR = {
    "comparison": "comparisons",
    "capacity": "capacity",
    "window": "windows",
    "prefix": "prefixes",
    "read": "reads",
    "load": "loads",
    "integer load": "integer loads",
}
DIFFERENCES = {
    "CLEVEL": "CLEVEL",
    "XLOADQ": "XLOADQ",
    "STBREFQ STBREFRQ": "STBREFQ",
    "integer store": "integer store priority",
    "STZEROES STONES": "fill priority",
    "ENDXC": "ENDXC difference",
    "FA52-55 address tail": "address tail",
}


def model_count(key, n):
    # Version 16 and 17 repeat one model row. Three oversized compound
    # projections run only in Lean and Rattle.
    if n % 2:
        raise ValueError("unpaired versions")
    return n // 2 + (3 if key == "compound" else 0)


def check_models(log, calls, missing):
    expected = []
    for key, n in calls.items():
        if key in STACK:
            continue
        label = (
            key + " rows"
            if key in ("literal", "signed integer operations")
            else "slice " + IRREGULAR.get(key, key + " rows")
        )
        expected.append(f"PASS {label} {model_count(key, n)}")
    for key, line in missing.items():
        # ENDXC reports gas and depth differences separately.
        total = sum(
            map(
                int,
                re.findall(
                    r"\d+", line.split(" discrepancies ")[1].split(" masks ")[0]
                ),
            )
        )
        expected.append(
            f"PASS slice {DIFFERENCES[key]} model rows {model_count(key, total)}"
        )
    counts = Counter(log.splitlines())
    if any(counts[s] != 1 for s in expected):
        raise ValueError("missing or duplicate VM model rows")
    prefix = (
        "PASS CP0 756 ranges 9072 dispatches "
        + " ".join(f"{model_count(k, calls[k])} {k}" for k in STACK)
        + " rows "
    )
    stack = [line for line in counts if line.startswith("PASS CP0 756 ")]
    if not stack or any(not line.startswith(prefix) for line in stack):
        raise ValueError("stack model rows")


def receipts(markers, log=None):
    calls = {}
    missing = {}
    records = []
    for line in markers:
        if m := re.fullmatch(
            r"PASS VM (\d+) native (.+) calls per client(?:, 3 model-only rows)?", line
        ):
            n, key = m.groups()
        elif (
            m := re.fullmatch(
                r"PASS (literal|signed integer operations) native calls per client (\d+)",
                line,
            )
        ) or (
            m := re.fullmatch(
                r"PASS slice (.+) calls per client (\d+)(?: [0-9a-f]{40} [0-9a-f]{64})?",
                line,
            )
        ):
            key, n = m.groups()
        elif m := re.match(r"OPEN (.+?) discrepancies ", line):
            missing[m[1]] = line.split(" v16 ")[0]
            records.append(line)
            continue
        else:
            continue
        records.append(line)
        calls[key] = int(n)
    if (
        len(records) != len(missing) + len(calls)
        or set(missing) != {k for k, _ in OPEN.values()}
        or not all(calls.values())
    ):
        raise ValueError("missing or repeated VM marker")
    if log is not None:
        if (
            re.findall(r"^\s*Exit status: (.*)$", log, re.MULTILINE) != ["0"]
            or "SKIPPED" in log
            or "sorryAx" in log
        ):
            raise ValueError("incomplete VM replay")
        vm_profiles.validate(log)
        meter_cases.validate(log)
        api_stack.validate(log)
        credit_return.validate(log)
        return_chain.validate(log)
        wanted = set(records)
        actual = [
            s
            for s in log.splitlines()
            if s in wanted
            or s.startswith(
                (
                    "OPEN ",
                    "PASS VM ",
                    "PASS slice ",
                    "PASS literal native ",
                    "PASS signed integer operations native ",
                )
            )
            and ("calls per client" in s or s.startswith("OPEN "))
        ]
        if Counter(actual) != Counter(records):
            raise ValueError("missing, duplicate or altered VM receipt")
    return calls, missing


def catalog(markers, log=None, table=None, coverage=None):
    if table is None:
        table = (HERE / "families.tsv").read_text()
    if coverage is None:
        coverage = (HERE / "coverage.tsv").read_text()
    rows = list(csv.DictReader(table.splitlines(), delimiter="\t"))
    groups = {r["family"]: r for r in rows}
    lean = proofs((HERE / "Machine.lean").read_text())
    calls, missing = receipts(markers, log)
    if log is not None:
        check_models(log, calls, missing)
    runner = (HERE.parent / "round12.py").read_text()
    if set(groups) != set(lean) or len(groups) != len(rows):
        raise ValueError("VM family inventory")
    if (
        groups["Small"]["coverage"] != "a00000,a80000"
        or groups["Checkpoint"]["coverage"]
        != "700000,880000,900000,d80000,d90000,db3000,db3100,ed5400,f20000,f80f00"
        or groups["Nested"]["coverage"] != "700000,8e0000,900000,f20000,f2ff00"
        or groups["Credit"]["coverage"] != "f20000,f80000,f80100,f80700,f80f00"
        or groups["RepeatPair"]["coverage"]
        != "700000,900000,a40000,db3100,e31400,e40000,f20000"
        or groups["Dispatch"]["coverage"] != "*"
    ):
        raise ValueError("shared VM evidence")
    if {r["receipt"] for r in rows} != set(calls) | {"-"}:
        raise ValueError("VM family inventory")
    labels = {}
    contracts = {}
    library = (ROOT / "tvm/src/lib.rt").read_text()
    names = re.findall(r"^pub fn (\w+)\(", library, re.MULTILINE)
    if len(names) != len(set(names)) or names != [
        fn for r in rows for fn in r["rattle"].split(",")
    ]:
        raise ValueError("Rattle family inventory")
    specs = set(
        re.findall(
            r"^abbrev pub (\w+) ",
            (ROOT / "tvm/specs/Lib.antt").read_text(),
            re.MULTILINE,
        )
    )
    for name, signature in re.findall(
        r"^pub fn (\w+)\((.*?)^\{", library, re.MULTILINE | re.DOTALL
    ):
        targets = set(re.findall(r"specs\.(\w+)", signature))
        if not targets or not targets <= specs:
            raise ValueError(("missing AnTT target", name))
        contracts[name] = sorted(targets)
    if set(contracts) != set(names):
        raise ValueError("incomplete TVM contracts")
    for key, r in groups.items():
        adapter = r["cases"]
        if (
            not all(r.values())
            or not (HERE.parent / (adapter + ".py")).is_file()
            or (adapter != "round12" and f"from {adapter} import " not in runner)
        ):
            raise ValueError(("VM adapter or scope", key))
        if key not in (
            "Dispatch",
            "Small",
            "Checkpoint",
            "Nested",
            "Credit",
            "RepeatPair",
        ):
            for label in r["coverage"].split(","):
                if label in labels:
                    raise ValueError("duplicate label")
                labels[label] = key
    ranges = [s.split() for s in (HERE / "ranges.tsv").read_text().splitlines()]
    if len(ranges) != 756:
        raise ValueError("range inventory")
    counts = Counter()
    result = []
    seen = set()
    for i, (line, (start, assigned, width, version)) in enumerate(
        zip(coverage.splitlines(), ranges, strict=True)
    ):
        end = ranges[i + 1][0] if i + 1 < len(ranges) else "1000000"
        *fields, body = line.split("\t")
        if assigned not in {"0", "1"} or int(start, 16) >= int(end, 16):
            raise ValueError("VM range order")
        if fields != [start, end, version, width, "dispatch"] or (assigned == "0") != (
            body == "unassigned"
        ):
            raise ValueError(("VM interval drift", start))
        counts["Dispatch"] += 1
        if assigned == "0":
            continue
        key = labels.get(body.split(" (")[0])
        if key is None:
            raise ValueError(("unclassified interval", start))
        gap = ""
        if key in OPEN:
            marker, starts = OPEN[key]
            if start in starts.split():
                gap = missing[marker]
                seen.add(start)
        if bool(gap) != ("native" in body):
            raise ValueError(("VM difference classification", start))
        families = [key]
        for supplemental in ("Small", "Checkpoint", "Nested", "Credit", "RepeatPair"):
            if start in groups[supplemental]["coverage"].split(","):
                families.append(supplemental)
        counts.update(families)
        evidence = ["Dispatch", *families]
        fns = [fn for k in evidence for fn in groups[k]["rattle"].split(",")]
        markers_used = [groups[k]["receipt"] for k in families]
        result.append(
            [
                *fields[:4],
                body,
                ",".join(families),
                ",".join(n for k in evidence for n in lean[k]),
                ",".join(fns),
                ",".join(sorted({s for f in fns for s in contracts[f]})),
                ",".join("VMMap." + PROOFS[f] for f in fns if f in PROOFS),
                ",".join(f for f in fns if f not in PROOFS),
                ",".join(groups[k]["cases"] + ".py" for k in families),
                ",".join(f"{m}={model_count(m, calls[m])}" for m in markers_used),
                ",".join(f"{m}={calls[m]}" for m in markers_used),
                " + ".join(groups[k]["examples"] for k in families),
                "public fixture" if key in PUBLIC else "",
                gap,
                " + ".join(groups[k]["outside"] for k in families),
            ]
        )
    if (
        len(result) != 634
        or counts != {k: int(r["intervals"]) for k, r in groups.items()}
        or seen != {s for _, values in OPEN.values() for s in values.split()}
    ):
        raise ValueError("interval or difference count")
    restricted = {r[0]: r[11].removesuffix(".py") for r in result if r[15] or r[16]}
    if len(restricted) != 75 or sorted(restricted.items()) != [
        (r[0], r[1]) for r in vm_profiles.profiles()
    ]:
        raise ValueError("restricted profile inventory")
    return result


def main():
    from full_evidence import GROUPS

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tsv", action="store_true")
    parser.add_argument(
        "--log",
        type=Path,
        help="check VM model and native receipt lines in an existing full replay",
    )
    opts = parser.parse_args()
    rows = catalog(GROUPS["native"], opts.log.read_text() if opts.log else None)
    if opts.tsv:
        out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
        out.writerow(
            [
                "start",
                "end",
                "min_version",
                "bits",
                "projection",
                "families",
                "lean_family",
                "rattle_family",
                "antt_direct",
                "listed_maps",
                "pending_maps",
                "case_sources",
                "expected_group_model_rows",
                "expected_group_calls_per_client",
                "examples",
                "public_vectors",
                "open_group",
                "examples_outside",
            ]
        )
        out.writerows(rows)
    else:
        print(
            "PASS CP0 evidence index with receipts"
            if opts.log
            else "PASS CP0 evidence index only",
            len(rows),
            "assigned intervals",
            sum(bool(row[-2]) for row in rows),
            "with open native differences",
        )


if __name__ == "__main__":
    main()
