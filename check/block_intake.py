"""Shared proof inventory for the public Lean audit and the block replay."""

import re

NAMES = [
    "bounds",
    "cover",
    "member",
    "size",
    "complete",
    "countWitness",
    "noLogInput",
    "underdetermined",
    "projection",
    "serviceIntake",
    "tariff",
    "rates",
    "schedule",
    "tieMatters",
    "meteredOrder",
    "combine",
    "settle",
    "stale",
    "receipts",
    "Native.classify",
    "Native.liftCounts",
    "Native.reconcile",
    "Native.accepted",
    "Gate.limits",
    "Gate.deterministic",
    "Gate.width",
    "Park.happensBefore",
    "Park.exactNine",
    "Park.force",
    "Park.service",
    "Park.markerAlone",
    "Park.stablePeak",
    "Park.decision",
]


def check(output):
    proof = re.compile(
        r"'Block\.Intake\.((?:\w+\.)?\w+)' (?:depends on axioms: "
        r"\[propext(?:, Classical.choice)?(?:, Quot.sound)?\]|does not depend on any axioms)"
    )
    lines = output.splitlines()
    if len(lines) != len(NAMES):
        raise ValueError("incomplete block intake inventory")
    for name, line in zip(NAMES, lines, strict=True):
        match = proof.fullmatch(line)
        if not match or match[1] != name:
            raise ValueError(f"expected {name}, saw {line}")
