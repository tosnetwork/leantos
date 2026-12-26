"""Interrupt and resume ordered REL02 execution in an offline replay journal."""

import argparse
import hashlib
import json
import os
import re
import sqlite3
import subprocess
import tempfile
from pathlib import Path

import account_path
import causal
import composition
import footprint
import immediate
import queue_delta
import rebind
import recovery_archive
import recovery_boot
import recovery_cleanup
import recovery_close
import recovery_history
import recovery_lease
import recovery_partial
import recovery_queue
import recovery_receipts
import recovery_store
import refund
import refusal
import root_update
import settlement
import state_frame
import state_roots
import stored_tree
import successor
import tree_history
import value_flow
from compare import ROOT, controls, run
from native_scope import RUST_BASE, cpp_engines, cpp_receipt, engines, reviewed
from round7 import PINS

HERE = ROOT / "check/recovery"


def pinned(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(path)
    return data


def corpus(log):
    contexts = pinned(
        log / "contexts",
        "59787a63599ab8a06cc752f72ed202db22e22dad789d46ec6551d7aa0336f232",
    )
    expected = json.loads(
        pinned(
            log / "expected.json",
            "92b7dab827416dd27f4a4466cb52b437b8670dd4e6f15ab18d6e3bd7fb40cf14",
        )
    )
    effects = pinned(
        log / "TRANSFER_CLI.jsonl",
        "d578e8fd688ed5246f95c0830a08f9043880095b09cee5180204ddbdfed3affd",
    )
    rows = []
    chains = []
    for raw, line in zip(
        contexts.splitlines(), effects.splitlines()[:366], strict=True
    ):
        context = json.loads(raw)
        result = json.loads(line)
        command, receipts = expected[result["block_root_hash"]]
        if not rows or rows[-1][2] != command[0]:
            chains.append(0)
        chains[-1] += 1
        # A chain boundary explicitly installs a separate fixture snapshot.
        rows.append(
            (
                len(chains),
                command[0],
                command[1],
                json.dumps(context["context"], sort_keys=True, separators=(",", ":")),
                result,
                receipts,
            )
        )
    if (
        len(rows),
        len(chains),
        max(chains),
        sum(len(r[4]["transactions"]) for r in rows),
        sum(r[5][-1][4] for r in rows),
    ) != (366, 47, 146, 576, 112):
        raise ValueError("fixture inventory")
    ids = [tx["transaction_hash"] for r in rows for tx in r[4]["transactions"]]
    if len(set(ids)) != 576 or sum(r[5][-1][2] for r in rows) != 635046055:
        raise ValueError("transaction identity or fee inventory")
    labels = json.loads(
        pinned(
            log / "labels.json",
            "417e9ee5c3df599592dde5f224e78747bf6eb320a70e20ec3b13163cec3b07ce",
        )
    )
    return rows, chains, expected, labels


def compare_trace(d, args, cursors):
    size = int(args[0])
    expected = []
    previous = 0
    for current in cursors:
        if not previous <= current <= min(size, previous + 1):
            raise ValueError("invalid cursor")
        expected.append((current, size if current == previous else previous))
        previous = current
    for tool in [
        ["lean", "--run", HERE / "Oracle.lean"],
        [ROOT / "bazel-bin/recovery_replay/recovery_replay"],
    ]:
        got = [
            tuple(map(int, line.split())) for line in run(d, *tool, *args).splitlines()
        ]
        if got != expected:
            raise ValueError(("recovery trace", tool, size))
        emitted = [slot for _, slot in got if slot != size]
        if emitted != list(range(previous)):
            raise ValueError("reordered or duplicated effects")


def check_reader(d):
    for args, reason in [
        ("queue 0 1 5 5 xyz", "unsigned decimal"),
        ("archive 4 3 1 ++1 1 3", "unsigned decimal"),
        ("startup -1 0", "unsigned decimal"),
        ("delivery 0 4294967296", "unsigned overflow"),
        ("1 0 4", "cursor flags"),
        ("1 0", "cursor event"),
        ("joint 1 5 2 7", "missing outputs"),
        ("joint 0 ack 0 0 2", "joint durability"),
    ]:
        result = subprocess.run(
            ["lean", "--run", HERE / "Oracle.lean", *args.split()],
            cwd=d,
            capture_output=True,
            check=False,
        )
        if (
            result.returncode != 1
            or result.stdout
            or reason.encode() not in result.stderr
        ):
            raise ValueError(("recovery input", args, result))


def model(d, sizes):
    controls()
    os.environ["LEAN_PATH"] = str(d)
    proofs = run(
        ROOT,
        "lean",
        "-DwarningAsError=true",
        "-o",
        d / "Recovery.olean",
        HERE / "Recovery.lean",
    )
    if (
        proofs.count(b"'Recovery.") != 149
        or proofs.count(b"'Recovery.Rescan.") != 11
        or proofs.count(b"'Recovery.Applied.") != 17
        or sorted(re.findall(rb"^'Recovery\.Floor\.(\w+)'", proofs, re.MULTILINE))
        != [
            b"advanceKeeps",
            b"coveredReads",
            b"keeps",
            b"margin",
            b"reads",
            b"respects",
            b"shortHead",
        ]
        or sorted(re.findall(rb"^'Recovery\.Retain\.(\w+)'", proofs, re.MULTILINE))
        != [
            b"approved",
            b"preservedEntry",
            b"refused",
            b"repeated",
            b"required",
            b"restart",
            b"retainedIff",
            b"stop",
            b"unchanged",
        ]
        or sorted(re.findall(rb"^'Recovery\.Ready\.(\w+)'", proofs, re.MULTILINE))
        != [
            b"afterRestart",
            b"available",
            b"coldFlag",
            b"dropUnsaved",
            b"exact",
            b"joint",
            b"keep",
            b"markStable",
            b"needSaved",
            b"noTable",
            b"ordinary",
            b"preApplied",
            b"unsaved",
        ]
        or b"sorryAx" in proofs
    ):
        raise ValueError(proofs)
    print(proofs.decode(), flush=True)
    archive = run(
        ROOT,
        "lean",
        "-DwarningAsError=true",
        "-o",
        d / "ArchiveQueue.olean",
        HERE / "ArchiveQueue.lean",
    )
    if archive.count(b"'Recovery.ArchiveQueue.") != 9 or b"sorryAx" in archive:
        raise ValueError(archive)
    print(archive.decode(), flush=True)
    catchup = run(ROOT, "lean", "-DwarningAsError=true", HERE / "Catchup.lean")
    if catchup.count(b"'Recovery.Catchup.") != 18 or b"sorryAx" in catchup:
        raise ValueError(catchup)
    print(catchup.decode(), flush=True)
    envelope = run(ROOT, "lean", "-DwarningAsError=true", HERE / "Envelope.lean")
    if envelope.count(b"'Recovery.Envelope.") != 52 or b"sorryAx" in envelope:
        raise ValueError(envelope)
    print(envelope.decode(), flush=True)
    admission = run(ROOT, "lean", "-DwarningAsError=true", HERE / "Admission.lean")
    if admission.count(b"'Recovery.Admission.") != 26 or b"sorryAx" in admission:
        raise ValueError(admission)
    print(admission.decode(), flush=True)
    partial = run(ROOT, "lean", "-DwarningAsError=true", HERE / "PartialCleanup.lean")
    if partial.count(b"'Recovery.PartialCleanup.") != 16 or b"sorryAx" in partial:
        raise ValueError(partial)
    recovery_partial.check(partial.decode())
    print(partial.decode(), flush=True)
    successor.model(d)
    check_reader(d)
    recovery_archive.model(d)
    recovery_close.model(d)
    recovery_lease.model(d)
    recovery_cleanup.model(d)
    high = 2**32 - 1
    recovery_store.queue_model(
        d,
        [
            ((0, 0, 0, 0, 1), 0),
            ((0, 2, high, high, "00"), 0),
            ((1, 2, high, high, 1), 0),
            ((0, 2, high, high, "01"), 1),
            ((0, 2, high, high, 1), 1),
            ((1, 2, 0, high, 1), 1),
            ((1, 2, high, high, "+1"), 2),
            ((high, high, 0, 0, 1), 2),
        ],
    )
    print("PASS recovery outbox edge trace 8", flush=True)
    print("PASS recovery padded selectors 2 archive 2 queue", flush=True)
    print("PASS recovery unsigned fields 2 plus signs 8 refusals", flush=True)
    count = 0
    for size in sorted(set(sizes) | {0, 1}):
        args = [str(size)]
        expected = []
        for pos in range(size + 1):
            for target, flags in [
                (pos + 1, 3),
                (pos, 0),
                (pos, 1),
                (pos, 2),
                (pos, 3),
                (pos, 3),
                (0, 3),
            ]:
                args.extend([str(target), str(flags)])
                expected.append(min(size, pos + int(len(expected) % 7 >= 4)))
        compare_trace(d, args, expected)
        count += len(expected)
    # Exercise the no-effect sentinel at the largest representable length.
    high = str(2**32 - 1)
    compare_trace(
        d,
        [high, high, "3", "0", "3", "0", "3", "1", "1", "1", "3", high, "3"],
        [0, 1, 1, 1, 2, 2],
    )
    print("PASS recovery transition rows", count + 6, flush=True)


def connection(db):
    c = sqlite3.connect(db)
    c.execute("PRAGMA synchronous=FULL")
    return c


def journal(db, rows):
    c = connection(db)
    if c.execute("PRAGMA journal_mode=WAL").fetchone() != ("wal",):
        raise ValueError("WAL required")
    c.executescript("""
    CREATE TABLE progress (n INTEGER PRIMARY KEY CHECK(n=0), done INTEGER, root INTEGER);
    CREATE TABLE pending (pos INTEGER PRIMARY KEY, block TEXT UNIQUE);
    CREATE TABLE applied (pos INTEGER PRIMARY KEY, block TEXT UNIQUE, effect TEXT);
    CREATE TABLE transactions (pos INTEGER NOT NULL, ordinal INTEGER NOT NULL,
        tx TEXT NOT NULL UNIQUE, account TEXT NOT NULL, PRIMARY KEY(pos, ordinal));
    INSERT INTO progress VALUES(0,0,NULL);
    """)
    c.executemany(
        "INSERT INTO pending VALUES(?,?)",
        enumerate(r[4]["block_root_hash"] for r in rows),
    )
    c.commit()
    c.close()


def snapshot(c, rows, done):
    heads = [r[4]["block_root_hash"] for r in rows]
    if c.execute("SELECT done,root FROM progress").fetchall() != [
        (done, rows[done - 1][2] if done else None)
    ]:
        raise ValueError("checkpoint")
    if c.execute("SELECT * FROM pending ORDER BY pos").fetchall() != list(
        enumerate(heads[done:], done)
    ):
        raise ValueError("pending")
    actual = c.execute("SELECT * FROM applied ORDER BY pos").fetchall()
    wanted = [
        (i, heads[i], json.dumps(r[4:], sort_keys=True))
        for i, r in enumerate(rows[:done])
    ]
    if actual != wanted:
        raise ValueError("ordered receipts")
    persisted = c.execute("SELECT * FROM transactions ORDER BY pos, ordinal").fetchall()
    prefix = [
        (pos, ordinal, tx["transaction_hash"], tx["account_hash"])
        for pos, row in enumerate(rows[:done])
        for ordinal, tx in enumerate(row[4]["transactions"])
    ]
    if persisted != prefix:
        raise ValueError("transaction prefix")


def publish(c, rows, pos, result, cut):
    c.execute("BEGIN IMMEDIATE")
    done, root = c.execute("SELECT done,root FROM progress").fetchone()
    if pos != done or done >= len(rows):
        c.rollback()
        return False
    chain, old, new, _, ref, receipts = rows[pos]
    if pos and rows[pos - 1][0] == chain and old != root:
        raise ValueError("link")
    if result != ref:
        raise ValueError("execution drift")
    key = result["block_root_hash"]
    if (
        c.execute("DELETE FROM pending WHERE pos=? AND block=?", (pos, key)).rowcount
        != 1
    ):
        raise ValueError("queue")
    if cut == "dequeue":
        os._exit(71)
    c.execute(
        "INSERT INTO applied VALUES(?,?,?)",
        (pos, key, json.dumps([result, receipts], sort_keys=True)),
    )
    if cut == "effect":
        os._exit(72)
    for ordinal, tx in enumerate(result["transactions"]):
        c.execute(
            "INSERT INTO transactions VALUES(?,?,?,?)",
            (pos, ordinal, tx["transaction_hash"], tx["account_hash"]),
        )
        if cut == "transaction" and ordinal == 0:
            os._exit(76)
    c.execute("UPDATE progress SET done=?,root=?", (pos + 1, new))
    if cut == "before":
        os._exit(73)
    c.commit()
    if cut == "after":
        os._exit(74)
    if cut == "checkpoint":
        if c.execute("PRAGMA wal_checkpoint(TRUNCATE)").fetchone()[0] != 0:
            raise ValueError("checkpoint busy")
        os._exit(75)
    return True


def worker(db, rows, engine, stop, cut):
    c = connection(db)
    start = c.execute("SELECT done FROM progress").fetchone()[0]
    snapshot(c, rows, start)
    for pos in ([start - 1] if start else []) + [start + 1]:
        if publish(c, rows, pos, {}, None):
            raise ValueError("duplicate or gap accepted")
    data = "".join(r[3] + "\n" for r in rows[start:stop]).encode()
    lines = subprocess.check_output([engine, "block"], input=data).splitlines()
    for i, line in zip(range(start, stop), lines, strict=True):
        if not publish(c, rows, i, json.loads(line), cut if i == stop - 1 else None):
            raise ValueError("missing commit")
    snapshot(c, rows, stop)
    c.close()


def recover(db, rows, engine):
    journal(db, rows)
    # Force cuts in the longest shard segment, which has nonzero fees and outputs.
    cuts = [
        i + 1 for i, r in enumerate(rows) if r[0] == 39 and r[5][-1][4] and r[5][-1][2]
    ]
    if len(cuts) != 13:
        raise ValueError("fee-bearing shard cut points")
    args = [str(len(rows))]
    observed = []
    start = 0

    def trace(stop, done):
        for pos in ([start - 1] if start else []) + [start + 1]:
            args.extend([str(pos), "3"])
            observed.append(start)
        for pos in range(start, stop):
            args.extend([str(pos), "3" if pos < done else "1"])
            observed.append(min(pos + 1, done))

    # Every cut uses a distinct nonempty block. Crash between two tx inserts.
    plan = [
        (0, "dequeue", 71, False),
        (2, "effect", 72, False),
        (4, "transaction", 76, False),
        (6, "before", 73, False),
        (9, "after", 74, True),
        (12, "checkpoint", 75, True),
    ]
    for index, cut, status, committed in plan:
        stop = cuts[index]
        if cut == "transaction" and len(rows[stop - 1][4]["transactions"]) < 2:
            raise ValueError("partial transaction cut requires a second receipt")
        pid = os.fork()
        if not pid:
            try:
                worker(db, rows, engine, stop, cut)
            except (ValueError, sqlite3.Error, OSError, subprocess.CalledProcessError):
                import traceback

                traceback.print_exc()
            os._exit(1)
        if os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1]) != status:
            raise ValueError(cut)
        c = connection(db)
        done = c.execute("SELECT done FROM progress").fetchone()[0]
        snapshot(c, rows, stop - int(not committed))
        trace(stop, done)
        start = done
        c.close()
    worker(db, rows, engine, len(rows), None)
    c = connection(db)
    trace(len(rows), len(rows))
    if publish(c, rows, len(rows) - 1, {}, None):
        raise ValueError("last duplicate")
    snapshot(c, rows, len(rows))
    args.extend([str(len(rows) - 1), "3"])
    observed.append(len(rows))
    compare_trace(db.parent, args, observed)
    # A second index with a distinct position must still reject the same tx.
    prior = c.execute("SELECT tx, account FROM transactions LIMIT 1").fetchone()
    try:
        c.execute("INSERT INTO transactions VALUES(?,?,?,?)", (len(rows), 0, *prior))
    except sqlite3.IntegrityError as exc:
        if exc.sqlite_errorname != "SQLITE_CONSTRAINT_UNIQUE":
            raise
    else:
        raise ValueError("duplicate transaction accepted")
    c.rollback()
    for sql, problem in [
        ("UPDATE progress SET done=done-1", "checkpoint"),
        ("DELETE FROM transactions WHERE ordinal=0", "transaction prefix"),
        (
            "UPDATE transactions SET account='changed' WHERE ordinal=0",
            "transaction prefix",
        ),
        ("INSERT INTO pending VALUES(0,'duplicate')", "pending"),
        ("UPDATE applied SET effect='[]' WHERE pos=0", "ordered receipts"),
    ]:
        c.execute(sql)
        try:
            snapshot(c, rows, len(rows))
        except ValueError as err:
            if str(err) != problem:
                raise
        else:
            raise ValueError("accepted journal mutation")
        c.rollback()
    snapshot(c, rows, len(rows))
    c.close()


def replay(d, tips):
    rows, sizes, commands, labels = corpus(Path(os.environ["BLOCK_LOG"]))
    model(d, sizes)
    recovery_queue.model(d, tips)
    roots, updates = root_update.project(d, rows, commands, labels)
    anchors, wire = state_roots.project(d, updates)
    rebuilt = rebind.project(rows, updates)
    diagnosis = refusal.project(d)
    typed, events = causal.project(d, rows, commands, labels)
    deliveries, descriptors = immediate.project(d, rows, labels, events)
    deltas, attempts, reports = queue_delta.prepare(d)
    balances, flows = value_flow.project(d, rows, commands, labels)
    refunds = refund.project(d, rows, commands, labels)
    accounts, groups = account_path.project(d, rows, commands, labels)
    dictionaries, settlements = settlement.project(d, labels, groups, flows)
    joint = composition.project(rows, updates, settlements, descriptors, diagnosis[0])
    subtrees = footprint.project(d, labels, groups)
    tools = recovery_boot.replay(d)
    stored_tree.native(d, tools)
    recovery_history.replay(d, tools)
    recovery_archive.replay(d, tools)
    recovery_close.replay(d, tools)
    recovery_lease.replay(d, tools)
    recovery_cleanup.replay(d, tools)
    recovery_queue.replay(d, tools)
    queue_delta.replay(d, tools, deltas, attempts)

    checked = None

    def execute(label, name, digest):
        nonlocal checked
        binary = Path(os.environ[name])
        pinned(binary, digest)
        recover(d / f"journal-{label}", rows, binary)
        snapshots, actions, history, refused, stored, packet = recovery_store.replay(
            d / f"db-{label}", rows, binary, name, commands, labels, rebuilt
        )
        state_frame.check(d, packet, checked)
        checked = packet
        print(state_frame.marker(label, digest), flush=True)
        recovery_receipts.publish(label, digest, snapshots)
        print(successor.marker(label, digest), flush=True)
        if [code for code, _ in refused] != diagnosis[0]:
            raise ValueError("native composition verdicts")
        tree_history.replay(d, rows, updates, wire, actions, history, stored, joint)
        print(composition.marker(label, digest), flush=True)
        print(stored_tree.marker(label, digest), flush=True)
        print(tree_history.marker(label, digest), flush=True)
        root_update.check(
            d,
            roots,
            typed,
            balances,
            refunds,
            accounts,
            dictionaries,
            subtrees,
            anchors,
            rebuilt,
            (*diagnosis, refused),
            deliveries,
            deltas,
            reports,
            binary,
            label,
            digest,
            tips[1] if tips else RUST_BASE,
        )
        print("PASS recovery engine", binary, flush=True)

    # Complete both frozen runs before changing the loader's library path.
    execute("frozen-cpp", "TRANSFER_CLI", PINS["TRANSFER_CLI"])
    execute("frozen-rust", "BLOCK_RUST", PINS["BLOCK_RUST"])
    if tips:
        tos, rtos = tips
        if not reviewed(tos, rtos):
            raise ValueError("unreviewed tips")
        if rtos != RUST_BASE:
            pins = engines(rtos)
            execute("main-rust", "BLOCK_RUST", pins["block_conformance"])
            cpp = cpp_engines(tos)
            if cpp:
                execute("main-cpp", "TRANSFER_CLI", cpp["conformance-ref-cli"])
                print(cpp_receipt("recovery", tos), flush=True)
    print(
        "PASS recovery 366 blocks 47 segments 576 transactions 112 messages 6 cuts per engine"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--main", action="store_true")
    tips = None
    if parser.parse_args().main:
        tips = [
            run(ROOT.parent / r, "git", "rev-parse", "origin/main").decode().strip()
            for r in ("tos", "rtos")
        ]
    with tempfile.TemporaryDirectory() as tmp:
        replay(Path(tmp), tips)
