"""Interrupt and resume ordered REL02 execution in an offline replay journal."""

import argparse
import hashlib
import json
import os
import sqlite3
import subprocess
import tempfile
from pathlib import Path

from compare import ROOT, controls, run
from native_scope import RUST_BASE, engines, reviewed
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
    return rows, chains


def model(d, sizes):
    controls()
    os.environ["LEAN_PATH"] = str(d)
    run(
        ROOT,
        "lean",
        "-DwarningAsError=true",
        "-o",
        d / "Recovery.olean",
        HERE / "Recovery.lean",
    )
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
        for tool in [
            ["lean", "--run", HERE / "Oracle.lean"],
            [ROOT / "bazel-bin/recovery_replay/recovery_replay"],
        ]:
            got = list(map(int, run(d, *tool, *args).splitlines()))
            if got != expected:
                raise ValueError((tool, size))
        count += len(expected)
    print("PASS recovery transition rows", count, flush=True)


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

    for j, cut in enumerate(["dequeue", "effect", "before", "after", "checkpoint"]):
        stop = cuts[3 * j]
        pid = os.fork()
        if not pid:
            try:
                worker(db, rows, engine, stop, cut)
            except (ValueError, sqlite3.Error, OSError, subprocess.CalledProcessError):
                import traceback

                traceback.print_exc()
            os._exit(1)
        if os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1]) != 71 + j:
            raise ValueError(cut)
        c = connection(db)
        done = c.execute("SELECT done FROM progress").fetchone()[0]
        snapshot(c, rows, stop - int(j < 3))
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
    for tool in [
        ["lean", "--run", HERE / "Oracle.lean"],
        [ROOT / "bazel-bin/recovery_replay/recovery_replay"],
    ]:
        if list(map(int, run(db.parent, *tool, *args).splitlines())) != observed:
            raise ValueError(("recovery trace", tool))
    for sql, problem in [
        ("UPDATE progress SET done=done-1", "checkpoint"),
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


def main(d, latest):
    rows, sizes = corpus(Path(os.environ["BLOCK_LOG"]))
    model(d, sizes)
    tools = []
    for name in ("TRANSFER_CLI", "BLOCK_RUST"):
        binary = Path(os.environ[name])
        pinned(binary, PINS[name])
        tools.append(binary)
    if latest:
        tos, rtos = [
            run(ROOT.parent / r, "git", "rev-parse", "origin/main").decode().strip()
            for r in ("tos", "rtos")
        ]
        if not reviewed(tos, rtos):
            raise ValueError("unreviewed tips")
        if rtos != RUST_BASE:
            engines(rtos)
            tools.append(Path(os.environ["BLOCK_RUST"]))
    for i, engine in enumerate(tools):
        recover(d / f"journal-{i}", rows, engine)
        print("PASS recovery engine", engine, flush=True)
    print(
        "PASS recovery 366 blocks 47 segments 576 transactions 112 messages 5 cuts per engine"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--main", action="store_true")
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp), parser.parse_args().main)
