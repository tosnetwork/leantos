"""Follow retained finality into durable storage in an isolated nonzero history."""

import itertools
import re

from compare import ROOT, run
from recovery_boot import altered, execute, unique

HISTORY = (
    "restarts_with_nonzero_authenticated_history",
    "restarts_with_legacy_zero_state_files",
    "restarts_with_expired_legacy_zero_state_files",
    "recovers_retained_finality_without_validator_keys",
    "preserves_building_with_unverified_inputs",
)
BUILDING = ("bad-data", "unexpected-stage", "staged-bad-data", "staged-unknown")
OUTBOX = (
    "acceptance_checkpoint_uncertainty_is_not_acknowledged",
    "canonical_reference_reopen_and_uncertain_sync",
    "canonical_reference_reuses_only_current_writer_synced_record",
    "delivery_capacity_and_uncertain_wal_retain_evidence",
    "delivery_draft_resolve_complete_reopen_and_roles",
    "delivery_real_process_exit_preserves_draft_and_completed_identity",
    "real_readonly_write_failure_does_not_acknowledge_checkpoint",
    "real_wal_recovers_after_process_exit_and_checkpoints",
    "reopen_partial_checkpoint_role_and_stale_completion",
    "target_freeze_preserves_held_draft_and_syncs_complete_evidence",
    "uncertain_batch_reopens_old_or_new_and_torn_batch_is_refused",
    "write_failures_require_reopen_without_losing_possible_commit",
)
PUBLICATION = (
    "propagation_tests::publication_recovery_replays_prepared_and_ready_acceptance",
    "propagation_tests::publication_source_only_crash_recovers_without_retired_key_and_rejects_bad_history",
    "retired_service_tests::publication_history_tests::publication_history_capsule_real_engine_wal_reopen_and_revocation",
)
PREFIX = "archive_import::tests::node_process_recovery::actual_node_"
READY = "All MC/WC blocks, proofs, state roots, indexes and four progress cursors remain consistent through height 4"
DELIVERED = "Actual node retained finality recovery: two boots, source acknowledged, exact block and certificate durable"
MARKERS = (
    "PASS recovery delivery profiles 1536",
    "PASS native recovery 4 histories 8 interrupted boots 4 refused builds",
    "PASS native recovery 12 outbox 3 publication cases",
    "PASS native recovery 5 history edits rejected and restored",
)


def profiles(d):
    cases = list(itertools.product(range(3), range(512)))
    args = ["delivery", *(str(v) for c in cases for v in c)]
    expected = []
    for initial, flags in cases:
        pending = initial != 2
        stored = initial != 0
        for _ in range(3):
            same, put, ack = (bool(flags & bit) for bit in (1, 2, 4))
            flags >>= 3
            if pending and same:
                stored |= put
            mid = int(stored) + int(not pending)
            if stored and same and ack:
                pending = False
            expected.append((mid, int(stored) + int(not pending)))
    for tool in [
        ["lean", "--run", ROOT / "check/recovery/Oracle.lean"],
        [ROOT / "bazel-bin/recovery_replay/recovery_replay"],
    ]:
        got = [
            tuple(map(int, row.split())) for row in run(d, *tool, *args).splitlines()
        ]
        if got != expected:
            raise ValueError(("source delivery", tool))
    print(MARKERS[0], flush=True)


def validate(name, log):
    if name == HISTORY[-1]:
        for reason in BUILDING:
            unique(
                log,
                re.escape(
                    f'Actual node rejected Building Some("{reason}"); packages, root, backlink, selection and any unknown stage unchanged'
                ),
            )
        return
    for i in range(2):
        unique(
            log,
            f"Nonzero node attempt {i}: services started at imported height 4, then SIGKILL",
        )
    unique(log, READY)
    if name == HISTORY[-2]:
        unique(
            log,
            "Retained finality governing key=1, catchain=7, vertical=1, global=-239",
        )
        unique(log, DELIVERED)


def run_case(d, tools, case, history=False, crashes=0):
    cmd = [tools / "node-tests", "--exact", case, "--nocapture"]
    if history:
        cmd.append("--ignored")
        log = execute(
            d,
            cmd,
            RTOS_NODE_RECOVERY_BINARY=str(ROOT / "check/recovery/start-node.sh"),
            RECOVERY_NODE=str(tools / "rtos"),
            RECOVERY_HISTORY="1",
        )
    else:
        log = execute(d, cmd)
    # Rust prints a partial test line for each child terminating via _exit.
    child = r"test propagation_outbox::tests::outbox_crash_child \.\.\. "
    if len(re.findall(child, log)) != crashes:
        raise ValueError(("crash count", case))
    unique(log, (child if crashes else "") + rf"test {case} \.\.\. ok")
    unique(log, r"test result: ok\. 1 passed; 0 failed; 0 ignored; .*")
    return log


def replay(d, tools):
    profiles(d)
    for i, name in enumerate(HISTORY):
        log = run_case(d / f"hist{i}", tools, PREFIX + name, history=True)
        validate(name, log)
        edits = []
        if name == HISTORY[-1]:
            edits = [("staged-unknown", "bad-data")]
        elif name == HISTORY[-2]:
            edits = [
                ("attempt 1:", "attempt 0:"),
                ("four progress cursors", "three progress cursors"),
                ("source acknowledged", "source pending"),
                ("governing key=1", "governing key=0"),
            ]
        altered(lambda changed, name=name: validate(name, changed), log, edits)
        validate(name, log)
        print("Recovery fixture passed", PREFIX + name, flush=True)
    print(MARKERS[1], flush=True)
    for i, name in enumerate(OUTBOX):
        case = "propagation_outbox::tests::outbox_" + name
        cuts = {
            "delivery_real_process_exit_preserves_draft_and_completed_identity": 3,
            "real_wal_recovers_after_process_exit_and_checkpoints": 1,
        }.get(name, 0)
        run_case(d / f"outbox{i}", tools, case, crashes=cuts)
        print("Recovery fixture passed", case, flush=True)
    for i, name in enumerate(PUBLICATION):
        case = "full_node::finality::persistence_tests::inclusion_tests::" + name
        run_case(d / f"pub{i}", tools, case)
        print("Recovery fixture passed", case, flush=True)
    print(MARKERS[2], flush=True)
    print(MARKERS[3], flush=True)
