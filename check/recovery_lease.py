"""Check durable dependency leases against independent two-generation traces."""

import itertools
import subprocess

from compare import ROOT, run
from recovery_history import run_case

NAMES = (
    "binding_strict_codec_no_approval_or_unknown_fields",
    "ledger_dependency_sync_io_failure_still_requires_cold_recovery",
    "ledger_distinguishes_absent_from_mismatched_and_checks_in_one_lock",
    "ledger_durable_sync_failure_and_wrong_domain",
    "ledger_mutation_epoch_tracks_commits_poison_and_exhaustion",
    "ledger_protecting_cold_recovery_and_generation_binding",
    "ledger_release_fails_closed_when_protection_was_not_registered",
    "ledger_release_is_counted_exact_and_deferred_while_read",
    "ledger_sync_contention_preserves_authenticated_retry",
    "ledger_unknown_wal_poison_and_bad_record_fail_closed",
)
CASES = tuple(
    "publication_dependency_leases::tests::persistent_repair_" + name for name in NAMES
)
MARKERS = tuple("Lease fixture passed " + case for case in CASES)
PROFILE = (
    "PASS dependency leases 78650 paired traces 36 projected transitions 1 cold retry"
)
COLD = (0, 0, 0, 1, 19, 41, 54, 7, 37)


def outcomes(high, slots, blocked, *actions):
    # Each generation is a trit (absent, protecting, custody). The monotone
    # counter is independent of the live record count.
    owners = [slots % 3, slots // 3]
    for tag in actions:
        before = high
        if tag == 54:
            blocked, pos, flags, enabled = 0, 0, 0, False
        else:
            op, remainder = divmod(tag, 18)
            pos, request = divmod(remainder, 6)
            result, admitted = divmod(request, 2)
            allowed = admitted and not blocked
            flags = int(allowed and op == 0) + 2 * int(result != 1)
            if op == 0:
                enabled = allowed and pos == high < 2
            else:
                enabled = allowed and pos < high and owners[pos] != 0
            if enabled:
                blocked = int(result != 0)
                if result != 1:
                    high += int(op == 0)
                    owners[pos] = (1, 2, 0)[op]
        yield (
            (before, pos, flags),
            (pos, flags, int(enabled), high, owners[0] + 3 * owners[1], blocked),
        )


def compare(expected, observed):
    for i, (want, got) in enumerate(zip(expected, observed, strict=True)):
        if want != got:
            raise ValueError(("lease step", i, want, got))


def model(d):
    rows = [
        (high, *rest)
        for high in range(3)
        for rest in itertools.product(range(3**high), range(2), range(55), range(55))
    ]
    rows.append(COLD)
    data = (
        "\n".join([str(len(rows)), *(" ".join(map(str, row)) for row in rows)]) + "\n"
    )
    output = subprocess.check_output(
        ["lean", "--run", ROOT / "check/recovery/SuccessorOracle.lean", "leases"],
        cwd=d,
        input=data.encode(),
    )
    expected = []
    projected = {}
    for row in rows:
        for event, want in outcomes(*row):
            expected.append(want)
            if projected.setdefault(event, want[3]) != want[3]:
                raise ValueError("ambiguous lease projection")
    if (len(rows), len(expected), len(projected)) != (78651, 157306, 36):
        raise ValueError("lease inventory")
    compare(expected, (tuple(map(int, line.split())) for line in output.splitlines()))
    # The archive driver's master cursor checks just the generation advance.
    args = [
        str(v) for high, pos, flags in projected for v in (2, high, 0, 0, pos, flags)
    ]
    output = run(
        d, ROOT / "bazel-bin/recovery_replay/recovery_replay", "archive", *args
    )
    compare(
        ((high, 0, 2) for high in projected.values()),
        (tuple(map(int, line.split())) for line in output.splitlines()),
    )
    print(PROFILE, flush=True)


def replay(d, tools):
    if len(CASES) != 10 or len(set(CASES)) != 10:
        raise ValueError("lease fixtures")
    for i, case in enumerate(CASES):
        run_case(d / f"lease{i}", tools, case)
        print(MARKERS[i], flush=True)
