"""Check the R13 target inventory against both proof and execution gates."""

from pathlib import Path


def check(groups):
    rows = Path(__file__).with_suffix(".tsv").read_text().splitlines()[1:]
    goals = set()
    code = Path(__file__).with_name("Cells.lean").read_text().splitlines()
    required = {x.strip("'") for x in groups["proofs"]}
    for row in rows:
        target, names, group, receipt, bound = row.split("\t")
        if not target or not names or not bound or target in goals:
            raise ValueError(row)
        goals.add(target)
        for name in names.split():
            if (
                "Cells." + name not in required
                or code.count("#print axioms Cells." + name) != 1
            ):
                raise ValueError(name)
        if (
            not receipt.startswith("PASS ")
            or sum(m.startswith(receipt) for m in groups[group]) != 1
        ):
            raise ValueError(receipt)
    if len(goals) != 26:
        raise ValueError("cell target inventory")
