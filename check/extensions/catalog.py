"""Distinguish public-example provenance from the extra transition checks."""

import csv
import io
import sys
from collections import Counter
from pathlib import Path

from fixtures import CHECK, constant, need, opcode

sys.path.insert(0, str(CHECK / "compound"))
import registry as compound

VM = CHECK / "vm"
OPCODES = [opcode(k).hex() for k in range(7)]


def records(name):
    return list(csv.DictReader((VM / name).read_text().splitlines(), delimiter="\t"))


def classify(raw, spans):
    public = constant("vm_catalog.py", "PUBLIC")
    families = {
        label: x["family"]
        for x in records("families.tsv")
        for label in x["coverage"].split(",")
    }
    profiles = {x["start"]: x for x in records("profiles.tsv")}
    need(len(profiles) == len(records("profiles.tsv")) == 75, "restricted profiles")
    need(
        '"public fixture" if key in PUBLIC else ""'
        in (CHECK / "vm_catalog.py").read_text(),
        "fixture rule",
    )
    found = {}
    keys = []
    for line in raw.splitlines():
        first, last, v, bits, _, label = line.split("\t")
        if not int(bits):
            continue
        keys.append(first)
        family = families[label.split(" (")[0]]
        if family not in public:
            continue
        need(
            not any(lo < int(last, 16) and int(first, 16) < hi for lo, hi, _ in spans),
            "compound overlap",
        )
        p = profiles[first]
        need(
            int(p["prior_open"]) == 0 and int(p["still_open"]) == 0,
            "fixture and historical gap",
        )
        if family == "VMExtensions":
            need(
                (int(last, 16) - int(first, 16), v, bits) == (1, "16", "24"),
                "extension registry",
            )
        need(first not in found, "duplicate public interval")
        found[first] = (last, family, p["source"], int(p["rows"]) * 2)
    need(len(keys) == len(set(keys)) == 634, "assigned count")
    need(
        Counter(x[1] for x in found.values())
        == {"Digests": 10, "PublicOps": 18, "PairingOps": 24, "VMExtensions": 7},
        "public membership",
    )
    need(
        [k for k, x in found.items() if x[1] == "VMExtensions"] == OPCODES,
        "extension scope",
    )
    unrelated = [r for k, r in profiles.items() if k not in found]
    need(
        len(unrelated) == 16
        and 2 * sum(int(r["still_open"]) for r in unrelated) == 11180,
        "historical differences",
    )
    need(sum(x[3] for x in found.values()) == 18884, "public requests")
    return found


def check(output=None):
    import subprocess

    generated = subprocess.check_output([sys.executable, "-IB", VM / "inventory.py"])
    need(generated == (VM / "coverage.tsv").read_bytes(), "regenerated coverage")
    spans = compound.verify_registry((VM / "ranges.tsv").read_text())
    found = classify((VM / "coverage.tsv").read_text(), spans)
    table = io.StringIO()
    writer = csv.writer(table, delimiter="\t", lineterminator="\n")
    writer.writerow(
        (
            "start",
            "end",
            "family",
            "source",
            "prior_calls_per_client",
            "compound_overlap",
            "supplemental_scope",
        )
    )
    for key, values in found.items():
        writer.writerow(
            (
                key,
                *values,
                0,
                "paired-fixture" if key in OPCODES else "outside this check",
            )
        )
    if output:
        Path(output).write_text(table.getvalue())
    print(
        "Public profiles 59, compound overlap 0, paired examples 7, outside 52, open historical intervals 16"
    )
    return table.getvalue()


def machine():
    text = (VM / "Machine.lean").read_text()
    first = text.index("def charge (g used : Nat) : List Nat → Nat")
    section = text[first : text.index("\ndef run ", first)]
    start = text.index("namespace Machine.VMExtensions\n")
    stop = text.index("theorem domain ", start)
    return (
        compound.model(CHECK.parent)
        + "\nnamespace Machine.Page\n"
        + section
        + "end Machine.Page\n"
        + text[start:stop]
        + "end Machine.VMExtensions\n"
    )


if __name__ == "__main__":
    check(sys.argv[1] if len(sys.argv) == 2 else None)
