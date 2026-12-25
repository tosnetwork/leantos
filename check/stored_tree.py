"""Read the committed state proofs before applying each successor a second time."""

import hashlib
import json
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import state_frame
from compare import ROOT, run
from recovery_history import run_case

GOOD = "8fee9afbec4b1ea61ab134322ca7dda0e55da11081a30c32f080261c4dff1d14"
BAD = "f265790b93858e91884ae801d8188f3cdcff3c61ff01abcda9bfd3eb698b1f74"
DISK = "8378a81e10dabfb3b61a141e9ec64efb129ece77a693f87607fb51c86b9fd815"
PREFIX = "Stored tree transcript"
CASES = (
    "block::tests::test_cold_restart_keeps_the_authenticated_persistent_state_file",
    *(
        "shard_states_keeper::tests::test_" + n
        for n in (
            "snapshot_cache_and_merge_require_authenticated_state_identity",
            "cleanup_floor_custody_restores_and_refuses_a_missing_floor",
            "cleanup_floor_is_re_pinned_from_the_same_db_after_restart",
            "cold_restart_resets_a_floor_from_an_unpublished_bootstrap",
            "restart_without_checkpoint_does_not_collect_below_a_stale_floor",
            "floor_adoption_crash_cuts_restart_on_the_durable_floor",
            "state_gc_follows_the_floor_in_store_order",
        )
    ),
)
MARKERS = ["PASS stored state fixture " + case for case in CASES]


def native(d, tools):
    def invoke(pair):
        i, case = pair
        run_case(d / f"floor-{i}", tools, case)

    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(invoke, enumerate(CASES)))
    for mark in MARKERS:
        print(mark, flush=True)


def checkpoint(actual, expected):
    done = int(actual["done"])
    if not 0 <= done <= len(expected):
        raise ValueError("tree cursor")
    trees = []
    for i in range(done):
        key = f"tree.{i}"
        encoded = actual.pop(key, None)
        if encoded is None:
            raise ValueError(("missing tree", i))
        if len(encoded) != len(expected[i]):
            raise ValueError(("tree size", i))
        if encoded != expected[i]:
            raise ValueError(("tree bytes", i))
        trees.append(encoded)
    if any(k.startswith("tree.") for k in actual):
        raise ValueError("unexpected tree")
    return actual, trees


def resume(raw, frame):
    ctx = json.loads(raw)
    del ctx["prev_state"]
    data = subprocess.check_output(
        [
            "uv",
            "run",
            "--frozen",
            "--no-sync",
            "python",
            ROOT / "check/block/stored_inputs.py",
        ],
        cwd=Path(os.environ["FEE_TOS"]),
        input=frame.encode(),
    )
    ctx["prev_state"] = data.decode().strip()
    return json.dumps(ctx, sort_keys=True, separators=(",", ":"))


def contexts(d, rows, trees):
    # Remove the original previous state before invoking the reader. It
    # receives only persisted proof bytes and the next block in the segment.
    path = d / "stored.jsonl"
    jobs = []
    with path.open("w") as output:
        for i, (row, tree) in enumerate(zip(rows, trees, strict=True)):
            first = i == 0 or row[0] != rows[i - 1][0]
            context = None
            if not first:
                ctx = json.loads(row[3])
                del ctx["prev_state"]
                context = {"block": ctx["block"]}
                jobs.append((ctx, row[4]))
            print(
                json.dumps([first, tree, context], separators=(",", ":")), file=output
            )
    raw = run(
        Path(os.environ["FEE_TOS"]),
        "uv",
        "run",
        "--frozen",
        "--no-sync",
        "python",
        ROOT / "check/block/stored_inputs.py",
        path,
    )
    original, wrong = [], []
    *pairs, (records, slots, orders) = map(json.loads, raw.splitlines())
    for (ctx, _), (prior, post) in zip(jobs, pairs, strict=True):
        for blob, dest in ((prior, original), (post, wrong)):
            dest.append(
                json.dumps(
                    {**ctx, "prev_state": blob}, sort_keys=True, separators=(",", ":")
                )
            )
    return original, wrong, [value for _, value in jobs], records, slots, orders


def replay(d, rows, trees, engine, planned):
    original, wrong, expected, records, slots, orders = contexts(d, rows, trees)
    if (len(trees), len(expected)) != (366, 319):
        raise ValueError("stored input inventory")
    for inputs, digest, results in [
        (original, GOOD, expected),
        (
            wrong,
            BAD,
            [{"outcome": "rejected", "reason": "prev_state_mismatch"}] * len(expected),
        ),
    ]:
        data = ("\n".join(inputs) + "\n").encode()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError("stored state contexts")
        raw = subprocess.check_output(
            [engine, "block"], cwd=d, input=data, stderr=subprocess.PIPE
        )
        if list(map(json.loads, raw.splitlines())) != results:
            raise ValueError("stored state replay")

    wire = [str(len(records))]
    for (h, depth), special, odd, payload, refs in records:
        wire.append(
            " ".join(map(str, [h, depth, special, odd, len(payload), *payload, *refs]))
        )
    packet = state_frame.project(wire, slots, trees, orders)
    for i, want, value in zip(slots, planned, trees, strict=True):
        wire.extend([str(i), want, value])
    result = ("\n".join(wire) + "\n").encode()
    if hashlib.sha256(result).hexdigest() != DISK:
        raise ValueError(
            ("stored tree projection", len(records), hashlib.sha256(result).hexdigest())
        )
    return result, packet


def marker(label, digest):
    return f"{PREFIX} {label} {digest} 366 trees 319 links 319 wrong roots 3 resume inputs 3 guards {GOOD} {BAD} {DISK}"


def validate(log, engines):
    expected = [marker(*entry) for entry in engines]
    if (
        not expected
        or [line for line in log.splitlines() if line.startswith(PREFIX)] != expected
    ):
        raise ValueError("missing, out-of-order or changed stored tree transcripts")
