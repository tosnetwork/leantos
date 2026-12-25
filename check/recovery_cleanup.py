"""Follow cleanup of a single association across its journal, close and lease."""

import itertools
import subprocess

from compare import ROOT, run
from recovery_history import run_case

NAMES = (
    "aborted_attempt_with_a_running_child_drains_before_anything_else",
    "gone_erase_is_one_batch_decided_once_and_holds_until_acknowledged",
    "kept_attempt_releases_everything_and_keeps_the_record",
    "resume_refuses_a_journal_of_another_attempt",
    "retained_attempt_keeps_its_reservations_and_resumes_from_the_durable_journal",
    "uncertain_write_is_confirmed_by_a_synced_rewrite_before_resuming",
    "uncertain_write_that_applied_resumes_from_the_intended_state",
)
CASES = tuple(
    "validator::validator_manager::cleanup_tests::test_v2_" + name for name in NAMES
)
MARKERS = tuple("Cleanup fixture passed " + case for case in CASES)
PROFILE = (
    "PASS cleanup 33614 paired traces 138 projected transitions 6 cuts 1 sync retry"
)
RETRY = (0, 0, 1, 7, 13, 23, 45, 29, 47, 48)
# Journal, directory, close record and lease. After B1 the journal still
# says Deleting. The lease may already be gone under Releasing.
DISK = ((0, 7), (1, 7), (1, 6), (2, 6), (3, 4), (3, 0))


def outcomes(stage, gate, *tags):
    disk = DISK[stage]
    for tag in tags:
        before = DISK.index(disk)
        pos, flags = 0, 0
        if tag == 48:
            gate = 0
        elif tag >= 36:
            observed, synced = divmod(tag - 36, 2)
            if (
                synced
                and gate >= 2
                and observed == before
                and observed in (gate - 2, gate - 1)
            ):
                gate = 0
        else:
            pos, bits = divmod(tag, 6)
            result, approved = divmod(bits, 2)
            allowed = approved and gate == 0 and (pos != 1 or result == 0)
            flags = int(allowed) + 2 * int(result != 1)
            if allowed and pos == before and before < 5:
                if result:
                    gate = 1 if pos == 4 else pos + 2
                if result != 1:
                    disk = DISK[pos + 1]
        journal, mask = disk
        if disk == DISK[-1] and gate == 0:
            mask += 8
        yield (before, pos, flags), (pos, flags, DISK.index(disk), gate, journal, mask)


def compare(expected, observed):
    for i, (want, got) in enumerate(zip(expected, observed, strict=True)):
        if want != got:
            raise ValueError(("cleanup transition", i, want, got))


def traces():
    for start in [(p, 0) for p in range(6)] + [
        (0, 2),
        (1, 2),
        (2, 4),
        (3, 4),
        (3, 5),
        (4, 5),
        (4, 1),
        (5, 1),
    ]:
        for pair in itertools.product(range(49), repeat=2):
            yield (*start, *pair)
    writes = (1, 7, 13, 19, 25)
    for cut in range(6):
        yield (0, 0, *writes[:cut], 48, *writes)
    yield RETRY


def model(d):
    rows = list(traces())
    lines = [" ".join(map(str, row)) for row in rows]
    data = "\n".join([str(len(rows)), *lines]) + "\n"
    output = subprocess.check_output(
        ["lean", "--run", ROOT / "check/recovery/SuccessorOracle.lean", "cleanup"],
        cwd=d,
        input=data.encode(),
    )
    expected = []
    projected = {}
    for row in rows:
        for event, want in outcomes(*row):
            expected.append(want)
            if projected.setdefault(event, want[2]) != want[2]:
                raise ValueError("ambiguous cleanup projection")
        if len(row) > 4 and expected[-1][-1] != 8:
            raise ValueError("unfinished retry")
    if (len(rows), len(expected), len(projected)) != (33621, 67287, 138):
        raise ValueError(
            ("cleanup inventory", len(rows), len(expected), len(projected))
        )
    compare(expected, (tuple(map(int, line.split())) for line in output.splitlines()))
    args = [
        str(v)
        for before, pos, flags in projected
        for v in (5, before, 0, 0, pos, flags)
    ]
    output = run(
        d, ROOT / "bazel-bin/recovery_replay/recovery_replay", "archive", *args
    )
    compare(
        ((after, 0, 5) for after in projected.values()),
        (tuple(map(int, line.split())) for line in output.splitlines()),
    )
    print(PROFILE, flush=True)


def replay(d, tools):
    if len(CASES) != 7 or len(set(CASES)) != 7:
        raise ValueError("cleanup fixtures")
    for i, case in enumerate(CASES):
        run_case(d / f"cleanup{i}", tools, case)
        print(MARKERS[i], flush=True)
