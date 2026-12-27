"""Check the extracted history reader debit on a 64-bit target."""

import hashlib
from pathlib import Path

from bridge_native import red_green
from compare import ROOT, source

EXPECTED = "181d45b0c188c42b4185bdfc41829914365bef533bb906cf2f0026c9736256e0"


def extract(raw):
    lines = raw.splitlines(keepends=True)
    helper = b"".join(lines[39:41] + lines[241:249])
    if hashlib.sha256(helper).hexdigest() != EXPECTED:
        raise ValueError("review the history budget helper and its error type")
    return helper


def verify(directory, refs):
    revisions = list(dict.fromkeys(refs))
    if not revisions:
        raise ValueError("missing history budget revision")
    for ref in revisions:
        helper = extract(
            source(ROOT.parent / "rtos", ref, "rtos/src/history_read_budget.rs")
        )
        print("History budget source", ref, EXPECTED, flush=True)
    # All reviewed revisions have the same helper. Prove it once.
    path = directory / "counter.rs"
    path.write_bytes(helper + Path(__file__).with_suffix(".rs").read_bytes())
    out = red_green(
        directory,
        ["kani", path.name],
        path,
        "next > limit",
        "next >= limit",
        'Failed Checks: "admission"',
    )
    if (
        out.count("VERIFICATION:- SUCCESSFUL") != 2
        or "2 successfully verified harnesses, 0 failures, 2 total" not in out
        or "Checking harness admitted..." not in out
        or "Checking harness reservations..." not in out
    ):
        raise ValueError("incomplete Kani history budget verification")
    print("PASS history budget checked addition and reservations")
