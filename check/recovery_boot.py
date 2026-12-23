"""Cold reads through real Manager/RootDb and InternalDb on separate local fixtures."""

import hashlib
import itertools
import os
import re
import shutil
import signal
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from compare import ROOT, run

PINS = {
    "genesis.boc": "4e833bf9650c48448969688b862abfd6ad31dd504aa9ab68757db683e47bb162",
    "b571525": "e3332b5e126739904760a4ba892284c7642cd2b76e896a4fd99fc7fbe35a1b6d",
    "ss571525": "97098b119a765d185c64520470eaf1bc7aebe3b6327bac64bf26e20eb5aaaa28",
    "manager": "1478f807b6fa9a1d3c2a2e34d7b6d125bce7c0a876d1cc44de55d939be00342e",
    "cold": "615f25e98b105f406f9886be383d7769c84420bc2376c2505f1c2a1c16beef2d",
    "node-tests": "8dd4a6b2c214a6116c9997b25564a761a9b90cb805d0fe5ce28fe855203a0a74",
    "rtos": "acf7df99ebcf1c882c8141ae4daa8e5c0ab1eaa28117db59e5e1c6563bd14f28",
}
# Each profile is independent. Do not compare C++ and Rust fixture roots.
CPP = (
    "manager",
    "joined",
    "cut1",
    "cut2",
    "cut3",
    "cut4",
    "cut5",
    "continue",
    "cut6",
    "accept",
)
DB_TESTS = (
    "node_db_counter_wal_import_preserves_existing_dynamic_cells",
    "node_db_counter_wal_archival_mode_preserves_existing_dynamic_cells",
    "node_db_counter_wal_legacy_open_negative_control",
    "pending_archive_root_precedes_ledger_creation_and_other_node_services",
    "pending_archive_bootstrap_rebuilds_real_lease_protection_on_same_provider",
    "actual_node_restart_finishes_cleaned_recovery_and_preserves_data",
    "node_executable_restarts_after_cleaned_recovery_with_consistent_data",
)
DURABILITY = (
    "archival_state_is_durable_before_it_is_reported_saved",
    "dynamic_state_is_reported_saved_only_after_durable_flag",
    "archive_gc_waits_for_durable_authority_before_deleting",
    "archive_gc_refuses_after_a_failed_write",
    "restored_rotation_is_not_overwritten_by_older_queued_value",
    "durable_applied_flag_is_stored_on_return",
    "interrupted_recovery_keeps_its_beacon_and_is_repeated",
    "storage_shutdown_joins_held_metadata_writer_before_reopen",
)
MARKERS = (
    "PASS native recovery Manager/RootDb 10 cases 4 publication cuts",
    "PASS native recovery standalone acceptance 2 refusals CheckProof 2 startup 3",
    "PASS native recovery InternalDb 15 cases 2 interrupted boots 1 refused",
    "PASS native recovery 19 log edits rejected and restored",
)
HEX = r"[A-F0-9]{64}"
BLOCK = rf"\(-1,8000000000000000,1\):{HEX}:{HEX}"
SECOND = rf"\(-1,8000000000000000,2\):{HEX}:{HEX}"


def tool_marks():
    return [f"PASS recovery input {name} {digest}" for name, digest in PINS.items()]


def model(d):
    events = list(itertools.product(range(16), range(8)))
    args = ["startup", *(str(x) for event in events for x in event)]
    expected = {}
    for mask, writes in events:
        start = {0: 0, 1: 1, 3: 2, 7: 3, 15: 4}.get(mask, 5)
        expected[mask, writes] = tuple(
            min(4, start + (writes % (1 << n)).bit_count()) if 0 < start < 4 else start
            for n in range(4)
        )
    for tool in [
        ["lean", "--run", ROOT / "check/recovery/Oracle.lean"],
        [ROOT / "bazel-bin/recovery_replay/recovery_replay"],
    ]:
        actual = [
            tuple(map(int, line.split())) for line in run(d, *tool, *args).splitlines()
        ]
        if actual != list(expected.values()):
            raise ValueError(("startup model", tool))
    print("PASS recovery publication profiles 128", flush=True)
    return expected


def execute(d, cmd, *, fixtures=(), **env):
    d.mkdir()
    if fixtures:
        static = d / "src/tests/static"
        static.mkdir(parents=True)
        for path in fixtures:
            shutil.copyfile(path, static / path.name)
    # Limit both children and grandchildren to this private test invocation.
    with subprocess.Popen(
        cmd,
        cwd=d,
        env={"PATH": os.defpath, "TMPDIR": str(d), "HOME": str(d), **env},
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        start_new_session=True,
    ) as proc:
        try:
            raw, err = proc.communicate(timeout=240)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.communicate()
            raise
        if proc.returncode:
            raise ValueError((cmd, proc.returncode, raw[-800:], err[-1200:]))
        return raw.decode() + "\n" + err.decode()


def unique(log, pattern, count=1):
    values = re.findall("^" + pattern + "$", log, re.MULTILINE)
    if len(values) != count or len(set(values)) != 1:
        raise ValueError((pattern, values[:5]))
    return values[0]


def validate_accept(log, block):
    if sum(line.startswith("N5_ACCEPT_BLOCK_") for line in log.splitlines()) != 6:
        raise ValueError("standalone acceptance receipt count")
    unique(log, r"N5_ACCEPT_BLOCK_DB_ROOT=.+/n5-accept-block-[A-Za-z0-9]{6}")
    unique(log, f"N5_ACCEPT_BLOCK_QUERY_OK block={re.escape(block)}")
    unique(log, f"N5_ACCEPT_BLOCK_WRITTEN_PROOF_HASH={HEX}")
    for mode, detail in (
        ("bad-hash", "0 : N5 cold BlockProof bytes differ from writer"),
        ("absent", "651 : N5 cold handle: block handle not in db"),
    ):
        unique(
            log,
            rf"N5_ACCEPT_BLOCK_COLD_NEGATIVE_OK mode=--n5-reopen-{mode} error=\[Error : {detail}\]",
        )


def validate_consumer(log, session, cert, proof):
    if sum(line.startswith("N5_CUT6_") for line in log.splitlines()) != 9:
        raise ValueError("consumer receipt count")
    source = unique(log, r"N5_JOINED_DB_ROOT=(.+/n5-joined-finalcert-[A-Za-z0-9]{6})")
    unique(log, f"N5_CUT6_WRITER_EXIT_OK root={re.escape(source)} proof={proof}")
    unique(log, f"N5_CUT6_CHECKPROOF_OK source={re.escape(source)} proof={proof}")
    unique(log, f"N5_CUT6_SOURCE_PROOF_MATCHES_FINALCERT cert={cert} signatures=3")
    unique(log, f"N5_CUT1_MANAGER_RESTORED_FROM_ROOTDB root={session}", 5)
    error = re.escape("[Error : 0 : pq signatures: invalid signature]")
    consumer = re.escape(str(Path(source).parent)) + r"/n5-cut6-consumer-[A-Za-z0-9]{6}"
    good = unique(
        log,
        rf"N5_CUT6_CHECK label=valid accepted=1 proof_present=1 proof_absent=0 error=none root=({consumer})",
    )
    bad = unique(
        log,
        rf"N5_CUT6_CHECK label=altered-signature accepted=0 proof_present=0 proof_absent=1 error={error} root=({consumer})",
    )
    if len({good, bad, source}) != 3:
        raise ValueError("consumer root reuse")
    tip = re.escape(f"(-1,8000000000000000,0):{session}:{PINS['genesis.boc'].upper()}")
    for label, verdict, handle in (
        ("valid", "verified", "present proof=true received=false applied=false"),
        (
            "altered-signature",
            error,
            "present proof=false received=false applied=false",
        ),
        ("moved-tip", "frontier-moved", "absent"),
    ):
        unique(
            log,
            f"N5_CUT6_STARTUP_PROBE label={label} ok=1 verdict={verdict} effects=tip={tip} handle={handle}",
        )
    unique(log, "N5_CUT6_STARTUP_PROBE_OK")


def validate_cpp(logs, stages):
    manager = logs["manager"]
    unique(
        manager,
        "N5_MANAGER_DB_WRONG_ROOT_REJECTED reason=missing-handle finalcert=absent",
    )
    session = unique(manager, f"N5_MANAGER_DB_SAME_ROOT_REOPEN_OK state=({HEX})")
    unique(
        manager,
        rf"N5_FINALCERT_JOURNAL_COLD_READ_OK session={session} key_hash={HEX} tl_bytes=[1-9][0-9]*",
    )
    # The block, post-state and candidate must agree across all interrupted
    # executions. Certificates and proof bytes are compared within each run.
    reference = None
    for name in CPP[1:]:
        log = logs[name]
        block, root = unique(
            log,
            rf"N5_ACCEPT_BLOCK_COLD_OK block=({BLOCK}) root=({HEX})",
            2 if name in ("cut3", "cut4") else 1,
        )
        if name == "accept":
            if (block, root) != reference[:2]:
                raise ValueError("standalone block or state")
            validate_accept(log, block)
            continue
        candidate, cert = unique(
            log,
            rf"N5_JOINED_COLD_JOURNAL_MARKER_OK slot=0 candidate_hash=({HEX}) finalcert_hash=({HEX})",
            {"joined": 2, "cut4": 4, "cut5": 4, "continue": 4, "cut6": 3}.get(name, 1),
        )
        if name == "joined":
            reference = block, root, candidate
        if (block, root, candidate) != reference:
            raise ValueError(("changed block, state or candidate", name))
        if name in ("cut1", "cut2", "cut3"):
            unique(
                log,
                f"N5_CUT1_COLD_JOURNAL_NO_MARKER_OK slot=0 candidate_hash={candidate} finalcert_hash={cert}",
            )
            unique(log, f"N5_CUT1_MANAGER_RESTORED_FROM_ROOTDB root={session}")
            unique(
                log,
                rf"N5_{name.upper()}_RECOVERY_OK block={re.escape(block)} proof_hash={HEX}",
            )
            if name == "cut1":
                unique(log, f"N5_CUT1_FINALCERT_SAVED_BEFORE_MARKER hash={cert}")
                unique(
                    log, f"N5_CUT1_COLD_NO_TARGET_HANDLE_OK block={re.escape(block)}"
                )
                mask = 1
            elif name == "cut2":
                unique(log, "N5_CUT2_COLD_SIGNATURES_MATCH count=3 proof=notready")
                unique(log, f"N5_CUT2_SIGNATURES_WRITTEN_BEFORE_PROOF cert={cert}")
                mask = 3
            else:
                unique(log, "N5_JOINED_COLD_PROOF_SIGNATURES_MATCH count=3", 2)
                unique(log, f"N5_CUT3_PROOF_WRITTEN_BEFORE_MARKER cert={cert}")
                mask = 7
        else:
            proof = unique(
                log,
                rf"N5_JOINED_SAME_CERT_WRITTEN slot=0 candidate_hash={candidate} block={re.escape(block)} proof_hash=({HEX})",
            )
            unique(log, "N5_JOINED_COLD_WRONG_SIGNATURE_REJECTED")
            if name == "cut4":
                unique(
                    log,
                    f"N5_CUT4_EXACT_REPLAY_NO_REAPPLY_OK cert={cert} block={re.escape(block)} proof_hash={proof}",
                )
            elif name == "cut5":
                unique(
                    log,
                    f"N5_CUT5_DB_ARCHIVE_ONLY_OK candidate={candidate} finalcert={cert} proof={proof}",
                )
                unique(log, "N5_CUT5_WRONG_ROOT_CERT_ABSENT_OK")
                unique(log, "N5_CUT5_JOURNAL_ONLY_ROOTDB_ABSENT_OK")
            elif name == "cut6":
                validate_consumer(log, session, cert, proof)
                continue
            elif name == "continue":
                unique(log, "N5_CONTINUE_SEQ1_REPLAY_ONCE_NO_REAPPLY_OK")
                unique(log, "N5_CONTINUE_TWO_FINALCERTS_ONLY first=1 second=1")
                second, p2 = unique(
                    log,
                    rf"N5_CONTINUE_COLD_SUCCESSOR_OK first={re.escape(block)} second=({SECOND}) proof2=({HEX})",
                )
                unique(
                    log,
                    f"N5_CONTINUE_THIRD_COLD_CHAIN_OK first={re.escape(block)} second={re.escape(second)} proof1={proof} proof2={p2}",
                )
                unique(log, rf"N5_CONTINUE_POOL_ANCHOR_OK slot=1 candidate={HEX}")
            else:
                continue
            mask = 15
        # Only the cut and the final state are observed. Intervening stages
        # are the model's shortest successful path, not native trace rows.
        if stages[mask, 7][0] != mask.bit_count() or stages[mask, 7][-1] != 4:
            raise ValueError(("publication profile", name))
    return reference


def validate_boot(log):
    for i in range(2):
        unique(log, f"Actual node attempt {i}: services started, then SIGKILL")
    unique(
        log, r"Checking [1-9][0-9]* acknowledged rows after two node process restarts"
    )
    unique(
        log,
        "Recovered node head, applied handle and zerostate root match the independent fixture",
    )
    unique(
        log,
        "Conflicting progress rejected by actual node; state rows and recovery marker preserved",
    )


def altered(fn, log, edits):
    for old, new in edits:
        changed = log.replace(old, new, 1)
        if changed == log:
            raise ValueError(("missing edit target", old))
        try:
            fn(changed)
        except ValueError:
            continue
        raise ValueError(("accepted recovery edit", old))


def cpp_controls(logs, stages, block, root):
    for name, old, new in [
        ("cut1", "N5_CUT1_COLD_NO_TARGET_HANDLE_OK", "missing"),
        ("cut2", "proof=notready", "proof=ready"),
        ("cut3", block + " root=" + root, block + " root=" + "0" * 64),
        ("cut4", "N5_CUT4_EXACT_REPLAY_NO_REAPPLY_OK", "missing"),
        ("cut5", "N5_CUT5_JOURNAL_ONLY_ROOTDB_ABSENT_OK", "missing"),
        ("continue", "first=1 second=1", "first=2 second=1"),
        ("accept", "--n5-reopen-bad-hash", "--n5-reopen-absent"),
        ("accept", "block handle not in db", "unknown"),
        ("cut6", "N5_CUT6_CHECKPROOF_OK source=", "N5_CUT6_CHECKPROOF_OK source=other"),
        ("cut6", "signatures=3", "signatures=2"),
        ("cut6", "accepted=0 proof_present=0", "accepted=0 proof_present=1"),
        ("cut6", "proof=true received=false", "proof=true received=true"),
        ("cut6", "proof=false received=false", "proof=true received=false"),
        ("cut6", "handle=absent", "handle=present"),
        (
            "accept",
            "N5_ACCEPT_BLOCK_DB_ROOT=",
            "N5_ACCEPT_BLOCK_OTHER\nN5_ACCEPT_BLOCK_DB_ROOT=",
        ),
        (
            "cut6",
            "N5_CUT6_STARTUP_PROBE_OK",
            "N5_CUT6_STARTUP_PROBE_OK\nN5_CUT6_STARTUP_PROBE_OK",
        ),
    ]:
        altered(
            lambda revised, name=name: validate_cpp({**logs, name: revised}, stages),
            logs[name],
            [(old, new)],
        )
    validate_cpp(logs, stages)


def replay(d):
    tools = Path(os.environ["RECOVERY_TOOLS"]).resolve()
    for filename, digest in PINS.items():
        with (tools / filename).open("rb") as f:
            if hashlib.file_digest(f, "sha256").hexdigest() != digest:
                raise ValueError(("recovery tool", filename))
    for line in tool_marks():
        print(line, flush=True)
    stages = model(d)

    def cpp(name):
        cmd = (
            [tools / "manager"]
            if name == "manager"
            else [tools / "cold", "--n5-" + name]
        )
        return execute(d / name, [*cmd, tools / "genesis.boc"])

    with ThreadPoolExecutor(max_workers=2) as pool:
        logs = dict(zip(CPP, pool.map(cpp, CPP), strict=True))
    block, root, candidate = validate_cpp(logs, stages)
    cpp_controls(logs, stages, block, root)
    print("Cold C++ replay", block, root, candidate, flush=True)
    print(MARKERS[0], flush=True)
    print(MARKERS[1], flush=True)
    for index, name in enumerate((*DB_TESTS, *DURABILITY)):
        module = "node_db_recovery_tests" if name in DB_TESTS else "durability_tests"
        case = f"internal_db::{module}::{name}"
        cmd = [tools / "node-tests", "--exact", case, "--nocapture"]
        if name == DB_TESTS[-1]:
            cmd.append("--ignored")
        inputs = (tools / "b571525", tools / "ss571525") if name in DURABILITY else ()
        log = execute(
            d / f"db{index}",
            cmd,
            fixtures=inputs,
            RTOS_NODE_RECOVERY_BINARY=str(ROOT / "check/recovery/start-node.sh"),
            RECOVERY_NODE=str(tools / "rtos"),
        )
        unique(log, rf"test {case} \.\.\. ok")
        unique(log, r"test result: ok\. 1 passed; 0 failed; 0 ignored; .*")
        if name == DB_TESTS[-1]:
            validate_boot(log)
            altered(
                validate_boot,
                log,
                [
                    ("Actual node attempt 1:", "Actual node attempt 0:"),
                    ("Recovered node head", "changed head"),
                    ("Conflicting progress rejected", "accepted"),
                ],
            )
            validate_boot(log)
        print("Recovery fixture passed", case, flush=True)
    print(MARKERS[2], flush=True)
    print(MARKERS[3], flush=True)
    return tools
