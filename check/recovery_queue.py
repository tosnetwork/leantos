"""Replay the outbound queue policy in pinned C++ and Rust excerpts."""

import hashlib
import itertools
import os
import re
import subprocess

from compare import ROOT, run, source
from recovery_history import run_case
from round2 import RTOS, TOS

HERE = ROOT / "check/recovery"
HEADERS = {
    "dispatch-progress.h": "91a9c619e0104f957029b3c574b9c4660b5f916604a113c232bf165386a14b36",
    "out-msg-queue-limits.h": "a68e9787a8ac0943eb9f32f6614f41f7b9b638d21776d9336be81cada96d6449",
}
RULES = "5ab11819f5ba87ac1c659afff6bbde83a86fcd4005fc2ffbfd9c2eb0d3b42a34"


def unique(text, rx):
    rows = re.findall(rx, text, re.MULTILINE)
    if len(rows) != 1:
        raise ValueError(("queue source", rx, len(rows)))
    return rows[0]


def extract(repo, rev):
    coll = source(repo, rev, "rtos/src/validator/collator.rs").decode()
    val = source(repo, rev, "rtos/src/validator/validate_query.rs").decode()

    def body(text, name, pad):
        return unique(text, rf"^{pad}fn {name}\([^{{]+\{{[^}}]+^{pad}\}}")

    rules = "\n".join(
        [
            body(coll, "outbound_queue_reached_hard_limit", ""),
            body(val, "dispatch_progress_required", "    "),
            body(val, "outbound_queue_exceeds_hard_limit", "    "),
            body(val, "is_pre_dispatch_cleanup", "    "),
        ]
    )
    hold = unique(
        coll,
        r"^                if (!our && !to_us && collator_data\.outbound_queue_is_full\(\)) \{$",
    )
    skip = unique(
        coll,
        r"^            if (collator_data\.out_msg_queue_info\.already_processed\(&enq\)\?) \{$",
    )
    if (
        coll.index(skip) >= coll.index(hold)
        or hashlib.sha256(f"{rules}\n{hold}\n{skip}".encode()).hexdigest() != RULES
    ):
        raise ValueError("queue rule drift")
    return rules, hold, skip


def prepare(d, tips):
    # Only td::uint64 is needed by the inline C++ policy. The Rust adapter
    # supplies booleans for the previously decoded envelope and route.
    inc = d / "td/utils"
    inc.mkdir(parents=True)
    (inc / "common.h").write_text(
        "#pragma once\n#include <cstdint>\nnamespace td { using uint64 = std::uint64_t; }\n"
    )
    for name, digest in HEADERS.items():
        path = "validator/impl/" + name
        raw = source(os.environ["FEE_TOS"], TOS, path)
        if hashlib.sha256(raw).hexdigest() != digest or (
            tips and source(ROOT.parent / "tos", tips[0], path) != raw
        ):
            raise ValueError(("queue header", name))
        (d / name).write_bytes(raw)
    rules, hold, skip = extract(os.environ["FEE_RTOS"], RTOS)
    if tips and extract(ROOT.parent / "rtos", tips[1]) != (rules, hold, skip):
        raise ValueError("queue rules")
    rust = (
        (HERE / "queue.rs.in")
        .read_text()
        .replace("@RULES@", rules)
        .replace("@TRANSIT@", hold)
        .replace("@SKIP@", skip)
    )
    return (HERE / "queue.cpp.in").read_text(), rust


def profiles():
    # Include saturated machine-word additions and both sides of each comparison.
    top = 2**64 - 1
    for size, pending, hard in [
        (0, 0, 0),
        (0, 0, 1),
        (95, 4, 100),
        (95, 5, 100),
        (99, 0, 100),
        (100, 0, 100),
        (101, 1, 100),
        (1, top, top),
        (top, 0, top),
        (top - 1, 0, top),
    ]:
        for old, after, limit in [
            (0, 0, 0),
            (150, 101, 100),
            (150, 100, 100),
            (2000, 800, 1000),
            (100, 101, 100),
            (top, top - 1, top),
        ]:
            for next_size in sorted(
                {0, hard, min(top, hard + 1), old, min(top, old + 1), 2100}
            ):
                for recorded, processed, own, local, removed in itertools.product(
                    range(2), repeat=5
                ):
                    for tag in (12, 13, 4, 7):
                        yield (
                            size,
                            pending,
                            hard,
                            old,
                            recorded,
                            next_size,
                            after,
                            limit,
                            processed,
                            own,
                            local,
                            removed,
                            tag,
                        )


def decision(row):
    (
        size,
        pending,
        hard,
        old,
        recorded,
        next_size,
        after,
        limit,
        processed,
        own,
        local,
        removed,
        tag,
    ) = row
    full = size + pending >= hard
    return tuple(
        map(
            int,
            (
                full,
                next_size > hard and (not recorded or next_size > old),
                recorded and min(old, after) <= limit,
                full and not (processed or own or local),
                removed and tag in (12, 13),
            ),
        )
    )


def native(d, lang, code, data):
    file = "outbound." + lang
    (d / file).write_text(code)
    if lang == "cpp":
        run(d, "c++", "-std=c++17", "-I.", file, "-o", "outbound")
    else:
        run(
            d,
            "rustc",
            "--edition=2021",
            "-C",
            "overflow-checks=yes",
            file,
            "-o",
            "outbound",
        )
    return subprocess.check_output(["./outbound"], cwd=d, input=data, timeout=60)


NAMES = (
    "accepts_native_transit_requeue_at_capacity",
    "account_deferral_matches_native_queue_context",
    "dispatch_progress_uses_the_post_cleanup_queue_size",
    "only_validated_dequeue_descriptors_count_as_dispatch_cleanup",
    "outbound_queue_decoder_distinguishes_missing_size_from_zero",
    "outbound_queue_hard_limit_matches_native_capacity_cases",
    "unrecorded_pruned_queue_recovers_size_from_the_same_predecessor",
)
CASES = (
    "validator::collator::tests::native_outbound_capacity_counts_pending_dispatch",
) + tuple("validator::validate_query::tests::" + name for name in NAMES)
MARKERS = tuple("Outbound fixture passed " + case for case in CASES)
PROFILE = "PASS outbound policy 38528 cases 28086 scans 20 projected transitions"
NATIVE = "PASS outbound C++ and Rust excerpts 38528 rows 11 edits restored"


def compare(expected, observed):
    if expected != observed:
        raise ValueError("outbound transcript")


def pack(rows):
    return "".join(" ".join(map(str, row)) + "\n" for row in rows).encode()


def lean(d, mode, rows):
    return subprocess.check_output(
        ["lean", "--run", HERE / "SuccessorOracle.lean", mode],
        input=f"{len(rows)}\n".encode() + pack(rows),
        cwd=d,
        timeout=60,
    )


def scans(d):
    # 0 is a new foreign transit. Each nonzero mask denotes an exemption.
    rows = []
    expected = []
    projected = {}
    for n in range(5):
        for tags in itertools.product(range(8), repeat=n):
            for size, pending, hard in (
                (0, 0, 0),
                (0, 0, 2),
                (0, 0, 4),
                (2, 1, 4),
                (3, 1, 4),
                (4, 2, 4),
            ):
                rows.append((size, pending, hard, *tags))
                pos = 0
                trace = []
                for tag in tags:
                    allowed = tag != 0 or size + pending < hard
                    flags = 2 + int(allowed)
                    trace.extend((pos, flags))
                    projected[n, pos, 0, 0, pos, flags] = (pos + int(allowed), 0, n)
                    if not allowed:
                        break
                    pos += 1
                    size += int(tag == 0)
                expected.append((pos, size, *trace))
    if (len(rows), len(projected)) != (28086, 20):
        raise ValueError("transit inventory")
    compare(pack(expected), lean(d, "transit", rows))
    args = [str(v) for event in projected for v in event]
    output = run(
        d, ROOT / "bazel-bin/recovery_replay/recovery_replay", "archive", *args
    )
    compare(pack(projected.values()), output)


def model(d, tips):
    rows = list(profiles())
    data = pack(rows)
    expected = pack(map(decision, rows))
    if (
        len(rows) != 38528
        or len(set(rows)) != 38528
        or hashlib.sha256(data).hexdigest()
        != "e14a1c484c77d56b61ed77635267625c90c504190cbf97c20a1c001cdb1970a8"
        or hashlib.sha256(expected).hexdigest()
        != "57e131a84d4170ae50977e223a01700f9b2256d490ebf1ecd5302a5e086e5565"
    ):
        raise ValueError("outbound inventory")
    compare(expected, lean(d, "outbound", rows))
    scans(d)
    print(PROFILE, flush=True)
    cpp, rust = prepare(d, tips)

    def check_edit(old, output, changed):
        actual = sum(
            a != b
            for a, b in zip(expected.splitlines(), output.splitlines(), strict=True)
        )
        if actual != changed:
            raise ValueError(("outbound edit", old, actual))

    for name, old, new, changed in [
        ("out-msg-queue-limits.h", ">= hard_limit", "> hard_limit", 15104),
        (
            "out-msg-queue-limits.h",
            "return new_size > limit",
            "return new_size >= limit",
            7680,
        ),
        (
            "dispatch-progress.h",
            "post_cleanup_size <= soft_limit",
            "post_cleanup_size < soft_limit",
            3584,
        ),
    ]:
        header = d / name
        raw = header.read_text()
        if raw.count(old) != 1:
            raise ValueError(("queue header edit", old))
        try:
            header.write_text(raw.replace(old, new))
            check_edit(old, native(d, "cpp", cpp, data), changed)
        finally:
            header.write_text(raw)

    for lang, code, edits in (
        (
            "cpp",
            cpp,
            [
                (
                    "recorded && dispatch_progress_required",
                    "dispatch_progress_required",
                    15680,
                ),
                ("after, limit, limit", "next, limit, limit", 5696),
                ("tag == 12 || tag == 13", "tag == 12", 4816),
            ],
        ),
        (
            "rs",
            rust,
            [
                ("saturating_add", "wrapping_add", 3456),
                ("size > hard_limit.max", "size >= hard_limit.max", 7680),
                ("!our && !to_us", "!our || !to_us", 9632),
                ("old_size <= limit ||", "old_size <= limit &&", 10112),
                (" | OutMsg::DequeueShort(_)", "", 4816),
            ],
        ),
    ):
        for old, new, changed in edits:
            if code.count(old) != 1:
                raise ValueError(("queue edit", old))
            check_edit(old, native(d, lang, code.replace(old, new), data), changed)
        compare(expected, native(d, lang, code, data))
    print(NATIVE, flush=True)


def replay(d, tools):
    if len(CASES) != 8 or len(set(CASES)) != 8:
        raise ValueError("outbound fixtures")
    for i, case in enumerate(CASES):
        run_case(d / f"outbound{i}", tools, case)
        print(MARKERS[i], flush=True)
