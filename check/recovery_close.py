"""Compare outbox closure and cleanup while retaining uncertain write outcomes."""

import itertools
import re

from compare import ROOT, run
from recovery_boot import unique
from recovery_history import run_case

NAMES = (
    "cleanup_close_removal_is_exact_and_atomic_with_the_journal",
    "cleanup_close_removal_refuses_any_mismatch_changing_nothing",
    "cleanup_close_removal_uncertainty_fails_closed_until_reopen",
    "close_atomic_reopen_replay_and_active_quota",
    "close_compact_codec_quota_is_independent_of_active_payload_count",
    "close_exact_changed_event_and_generation_rejected",
    "close_history_hashes_live_ids_once_and_refuses_revival_under_a_new_record_id",
    "close_legacy_coordinates_require_exact_original_evidence",
    "close_real_compact_admission_capacity_preserves_snapshot_and_canonical",
    "close_real_snapshot_database_reopen_preserves_terminal",
    "close_reserved_generation_uncertainty_burns_generations",
    "close_uncertain_snapshot_never_exposes_payload_without_tombstone",
)
CASES = tuple("propagation_outbox::closing::tests::" + name for name in NAMES)
CAPACITY = "compact admission boundary: records=16384, bytes=30211558, rejection=Close history byte quota exhausted"
MARKERS = tuple("Close fixture passed " + case for case in CASES)
PROFILE = "PASS recovery close 2888 paired traces 48 projected transitions"


def outcomes(state, blocked, first, second):
    # Track each eligible write by its ordered stage. A reported error fences
    # both reads and writes, including when the batch reached durable storage.
    for tag in (first, second):
        prior = state
        if tag == 18:
            blocked = False
            pos, flags = 0, 0
        else:
            pos, request = divmod(tag, 6)
            result, match = divmod(request, 2)
            enabled = match and not blocked
            persisted = result != 1
            flags = int(enabled) + 2 * int(persisted)
            if enabled and pos == state:
                blocked = result != 0
                state += int(persisted)
        slot = prior if prior != state else 3
        visible = 16 if blocked else (1, 3, 4, 8)[state]
        yield (prior, pos, flags), (state, visible, slot)


def compare(expected, observed):
    for index, (wanted, got) in enumerate(zip(expected, observed, strict=True)):
        if wanted != got:
            raise ValueError(("close outcome", index, wanted, got))


def model(d):
    traces = list(itertools.product(range(4), range(2), range(19), range(19)))
    args = ["close", *(str(v) for trace in traces for v in trace)]
    result = run(d, "lean", "--run", ROOT / "check/recovery/Oracle.lean", *args)
    expected = []
    projected = {}
    for trace in traces:
        for event, row in outcomes(*trace):
            expected.append(row)
            pair = row[0], row[2]
            if projected.setdefault(event, pair) != pair:
                raise ValueError("ambiguous closure projection")
    if (len(traces), len(expected), len(projected)) != (2888, 5776, 48):
        raise ValueError("close inventory")
    compare(expected, (tuple(map(int, line.split())) for line in result.splitlines()))
    # The existing Rattle cursor starts at zero. Seed each distinct effective
    # transition with the matching prefix and check those receipts too.
    binary = ROOT / "bazel-bin/recovery_replay/recovery_replay"
    for (prior, pos, flags), pair in projected.items():
        prefix = [str(v) for i in range(prior) for v in (i, 3)]
        output = run(d, binary, "3", *prefix, str(pos), str(flags))
        compare(
            [*((i + 1, i) for i in range(prior)), pair],
            (tuple(map(int, line.split())) for line in output.splitlines()),
        )
    print(PROFILE, flush=True)


def replay(d, tools):
    if len(set(CASES)) != 12 or len(CASES) != 12:
        raise ValueError("close fixture inventory")
    for i, case in enumerate(CASES):
        log = run_case(d / f"close{i}", tools, case)
        if case.endswith(
            "close_real_compact_admission_capacity_preserves_snapshot_and_canonical"
        ):
            unique(log, re.escape(CAPACITY))
        print(MARKERS[i], flush=True)
