"""Fail closed on missing proof, native replay, controls or empty evidence."""

import argparse
import hashlib
import json
import re
from pathlib import Path

GROUPS = {
    "proofs": [
        "RATOS 94 PASS",
        "RATOS 5714 PASS",
        "Lean/RATOS 982 fixed + 67 extra",
        "certificate 6536 PASS",
        "bounds 367 PASS",
        "PASS pool 47 paths, 127 rows",
        "Lean/RATOS 43 paths",
        "Lean/RATOS 10 paths",
        "Bridge.transport",
        "PASS shared threshold: C++ wide, C++ portable, Rust",
    ],
    "native": [
        "cpp128 94 PASS",
        "portable 94 PASS",
        "Rust 94 PASS",
        "cpp 5615 PASS",
        "rust 5615 PASS",
        "PASS: native fee table",
        "PASS pool fresh 28 transactions per engine",
        "transfer replay: 43 cases, 73 transactions and 6 refusals; agree: rules, cpp, rust",
        "four-way 4902 invalid 1048 below 586 sufficient",
    ],
    "controls": [
        "PASS: original accepted, t/3 rejected on postcondition, original restored",
        "PASS: seven certificate mutants rejected, original restored",
        "PASS: seven pool mutants rejected, original restored",
        "PASS: vote, parent and release mutants rejected, original restored",
        "PASS: fee rounding, split, lump, flat limit, debt and overflow mutants rejected, original restored",
        "PASS: seven transfer mutants rejected, original restored",
        "EXPECTED REJECTION Lean rfl",
        "EXPECTED REJECTION AnTT TypeMismatch",
        "EXPECTED REJECTION (t * 2 + 2)",
        "EXPECTED REJECTION ((total_weight % 3) * 2 + 2)",
        "EXPECTED REJECTION (2 * total as u128 + 2)",
    ],
}
COUNTS = {
    "pool.jsonl": 56,
    "transfer/cpp.jsonl": 158,
    "transfer/rust.jsonl": 158,
    "transfer/ratos.jsonl": 106,
}
TARGETS = ["quorum", "validator", "fees", "transfer", "pool", "certificates"]


def validate(group, text):
    if "SKIPPED" in text or "sorryAx" in text or "Exit status: 0" not in text:
        raise ValueError("missing or skipped suite")
    for marker in GROUPS[group]:
        if marker not in text:
            raise ValueError(marker)
    if group == "controls" and len(re.findall("^Rejected ", text, re.MULTILINE)) != 30:
        raise ValueError("mutation count")
    if group == "proofs":
        for name in TARGETS:
            if not re.search(
                rf"^[0-9a-f]{{64}}  bazel-bin/{name}/{name}\.theorem$",
                text,
                re.MULTILINE,
            ):
                raise ValueError(name)


def count_rows(path, n):
    lines = path.read_text().splitlines()
    if len(lines) != n:
        raise ValueError(f"{path}: wanted {n}, saw {len(lines)}")
    for line in lines:
        if not json.loads(line):
            raise ValueError(f"{path}: empty record")


def audit(d):
    log = (d / "suite.log").read_text()
    for group in GROUPS:
        validate(group, log)
    controls = (d / "controls.log").read_text()
    for case in ("changed", "missing", "duplicate", "extra", "restored"):
        if f"{case} exit={int(case != 'restored')}" not in controls:
            raise ValueError(case)
    for name, n in COUNTS.items():
        count_rows(d / name, n)
    for name in ("suite.log", "controls.log", *COUNTS):
        path = d / name
        print(hashlib.sha256(path.read_bytes()).hexdigest(), path.stat().st_size, name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    audit(parser.parse_args().directory)
