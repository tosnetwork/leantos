"""Independent masterchain and shard progress in isolated archive recovery."""

import itertools

from compare import ROOT, run
from recovery_history import run_case

AUTHORITY = (
    "archive_authority_batches_authenticate_and_rollback",
    "archive_authority_native_import_and_resume",
    "archive_authority_rejects_skip_gaps_and_multiple_keys",
    "archive_authority_resume_authenticates_boundary_history",
    "archive_authority_skip_rejected_before_io",
    "archive_shard_blocks_bind_to_authenticated_masterchain_tops",
)
CURSORS = (
    "damaged_head_restore_still_refuses_truncation_of_repair_custody",
    "forced_restore_still_refuses_truncation_of_repair_custody",
    "ordinary_restore_keeps_checked_mc_ahead_of_shard_client",
)
CASES = tuple(
    "archive_import::ingester::authority_tests::" + s for s in AUTHORITY
) + tuple(
    "archive_import::tests::node_process_recovery::independent_cursors::" + s
    for s in CURSORS
)
MARKERS = tuple("Archive fixture passed " + s for s in CASES)


def profiles():
    for n in range(5):
        for head in range(n + 1):
            for shard, target, pos, flags in itertools.product(
                range(head + 1), range(2), range(n + 2), range(4)
            ):
                yield n, head, shard, target, pos, flags
    high = 2**32 - 1
    for target, pos, flags in itertools.product((0, 1), (high - 1, high), (1, 3)):
        yield high, high - 1 + target, high - 1, target, pos, flags


def expected(case):
    size, head, shard, target, pos, flags = case
    if flags == 3:
        if target == 0 and pos == head < size:
            return head + 1, shard, size
        if target == 1 and pos == shard < head:
            return head, shard + 1, shard
    return head, shard, size


def compare(rows, observations):
    for case, got in zip(rows, observations, strict=True):
        if got != expected(case):
            raise ValueError(("archive progress", case, got))


def model(d):
    rows = list(profiles())
    if len(rows) != 1408 or len(set(rows)) != len(rows):
        raise ValueError("archive profile count")
    # A decimal selector can be padded. Exercise both branches with visible effects.
    args = ["archive", *(str(arg) for row in rows for arg in row)]
    for target, pos in (("00", 3), ("01", 1), ("+1", 1)):
        rows.append((4, 3, 1, int(target), pos, 3))
        args.extend(["4", "3", "1", target, str(pos), "3"])
    for tool in (
        ["lean", "--run", ROOT / "check/recovery/Oracle.lean"],
        [ROOT / "bazel-bin/recovery_replay/recovery_replay"],
    ):
        result = run(d, *tool, *args)
        compare(rows, (tuple(map(int, line.split())) for line in result.splitlines()))
    print("PASS recovery archive 1408 independent cursor profiles", flush=True)


def replay(d, tools):
    # The Rust tests create private RocksDB stores from embedded fixtures.
    # Retain a separate receipt for each named case. No node process is needed.
    for i, case in enumerate(CASES):
        run_case(d / f"archive{i}", tools, case)
        print(MARKERS[i], flush=True)
