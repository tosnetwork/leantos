"""Replay one immutable REL02 log through both production RocksDB batch APIs."""

import hashlib
import json
import os
import subprocess
from pathlib import Path

import recovery_receipts
import stored_tree
import successor
from compare import ROOT, run

HERE = ROOT / "check/recovery"
TOOLS = {
    "TRANSFER_CLI": (
        "store-cpp",
        "2ffd1fb6805f8f8af43676e66a3732c8d531a2a1397fd8ec7ea289a5e34749ca",
    ),
    "BLOCK_RUST": (
        "store-rust",
        "22cb8d278d6658d50815d0fd1c86a9b2e0ebf2ca36cec7a7b599bae83aabd4fc",
    ),
}
SOURCES = {
    "store.cpp": "37c51ccaccb22c1614643c750dd0f441641c75762aec0a9541ccf1d98f70d650",
    "store.rs": "bc908b790e921d5cfa965104635dad1cd039eb946451a24d22e4aa842bda3c84",
}
CUTS = {"commit": 0, "before": 81, "after": 82, "flush": 83}


def check_sources():
    for filename, digest in SOURCES.items():
        if hashlib.sha256((HERE / filename).read_bytes()).hexdigest() != digest:
            raise ValueError(f"review adapters and binaries after changing {filename}")


def marker(name):
    filename, digest = TOOLS[name]
    return f"PASS recovery RocksDB {filename} {digest} 6 cuts 112 acknowledgments 7 edits 496 joint attempts"


def batch(guards, puts, deletes=(), cut="commit"):
    lines = [
        "begin",
        *(f"?{k}\t{v}" for k, v in guards.items()),
        *(f"+{k}\t{v}" for k, v in puts.items()),
        *(f"-{k}\t" for k in deletes),
        "end " + cut,
    ]
    return "\n".join(lines) + "\n"


def write(path, tool, requests, cut="commit"):
    # The deliberate _exit is before the last reply, never before earlier ones.
    expected = [status for _, status in requests]
    if cut != "commit" and expected.pop() != "applied":
        raise ValueError("cut on a rejected batch")
    proc = subprocess.run(
        [tool],
        cwd=path,
        text=True,
        input="".join(r for r, _ in requests),
        stdout=subprocess.PIPE,
        check=False,
    )
    if proc.returncode != CUTS[cut] or proc.stdout.splitlines() != expected:
        raise ValueError(("batch outcome", cut, proc.returncode, proc.stdout[-80:]))


def read(path, tool):
    rows = [line.split("\t") for line in run(path, tool, "read").decode().splitlines()]
    data = dict(rows)
    if len(data) != len(rows) or list(data) != sorted(data):
        raise ValueError("store iteration")
    return data


def receipt(result, effects):
    return json.dumps([result, effects], sort_keys=True, separators=(",", ":"))


def outputs(row):
    ids = [x[2] for x in row[5] if len(x) == 3]
    if len(ids) != row[5][-1][4]:
        raise ValueError("output projection")
    return ids


def snapshot(rows, done, sent):
    committed = rows[:done]
    ids = [msg for row in committed for msg in outputs(row)]
    if sent > len(ids):
        raise ValueError("unpublished acknowledgment")
    expected = {
        "done": str(done),
        "root": committed[-1][4]["new_state_hash"] if done else "initial",
        "fees": str(sum(r[5][-1][2] for r in committed)),
        "ready": str(len(ids)),
        "sent": str(sent),
    }
    for i, r in enumerate(rows):
        if i >= done:
            expected[f"block.{i}"] = r[4]["block_root_hash"]
        else:
            expected[f"effect.{i}"] = receipt(*r[4:])
            for j, tx in enumerate(r[4]["transactions"]):
                expected["tx." + tx["transaction_hash"]] = (
                    f"{i}/{j}/{tx['account_hash']}"
                )
    for i, msg in enumerate(ids):
        expected[("claimed." if i < sent else "out.") + str(i)] = str(msg)
    return expected


def verify(actual, expected):
    if actual != expected:
        key = next(
            k
            for k in sorted(actual.keys() | expected.keys())
            if actual.get(k) != expected.get(k)
        )
        raise ValueError(key)


def blocks(rows, engine, start, stop, cut, trees, disk):
    payload = [r[3] for r in rows[start:stop]]
    if start:
        if start != len(disk) or rows[start][0] != rows[start - 1][0]:
            raise ValueError("unexpected tree restart")
        payload[0] = stored_tree.resume(payload[0], disk[-1])
    data = ("\n".join(payload) + "\n").encode()
    native = subprocess.check_output([engine, "block"], input=data).splitlines()
    fees = sum(r[5][-1][2] for r in rows[:start])
    ready = sum(r[5][-1][4] for r in rows[:start])
    for i, line in zip(range(start, stop), native, strict=True):
        chain, old, _, _, ref, effects = rows[i]
        result = json.loads(line)
        if result != ref:
            raise ValueError(("native result", i))
        key = f"block.{i}"
        guards = {
            "done": i,
            "ready": ready,
            "fees": fees,
            key: result["block_root_hash"],
        }
        if i and rows[i - 1][0] == chain:
            if rows[i - 1][2] != old:
                raise ValueError("link")
            guards["root"] = rows[i - 1][4]["new_state_hash"]
            guards[f"tree.{i - 1}"] = trees[i - 1]
        guards[f"tree.{i}"] = ""
        fees += effects[-1][2]
        puts = {
            "done": i + 1,
            "fees": fees,
            "root": result["new_state_hash"],
            f"effect.{i}": receipt(result, effects),
            f"tree.{i}": trees[i],
        }
        for j, tx in enumerate(result["transactions"]):
            tx_key = "tx." + tx["transaction_hash"]
            guards[tx_key] = ""
            puts[tx_key] = f"{i}/{j}/{tx['account_hash']}"
        for msg in outputs(rows[i]):
            puts[f"out.{ready}"] = msg
            ready += 1
        puts["ready"] = ready
        yield batch(guards, puts, [key], cut if i + 1 == stop else "commit"), "applied"


def ack(pos, msg, cut):
    key = f"out.{pos}"
    return batch(
        {"sent": pos, key: msg},
        {"sent": pos + 1, f"claimed.{pos}": msg},
        [key],
        cut,
    )


def queue_model(d, trace):
    args = ["queue", *(str(n) for event, _ in trace for n in event)]
    expected = [n for _, n in trace]
    for tool in [
        ["lean", "--run", HERE / "Oracle.lean"],
        [ROOT / "bazel-bin/recovery_replay/recovery_replay"],
    ]:
        got = list(map(int, run(d, *tool, *args).splitlines()))
        if got != expected:
            raise ValueError(("acknowledgment model", tool))


def compare_joint(expected, observed):
    for i, (wanted, got) in enumerate(zip(expected, observed, strict=True)):
        if got != wanted:
            raise ValueError(("joint progression", i, wanted, got))


def joint_model(d, rows, ids, trace):
    # Each batch's durable cursor is read from RocksDB. Infer the intermediate
    # prefix from the checked request order and exact contents after reopen.
    joint = ["joint", str(len(rows))]
    fees = [0]
    counts = [0]
    for row in rows:
        msgs = outputs(row)
        fee = row[5][-1][2]
        joint.extend(map(str, [fee, len(msgs), *msgs]))
        fees.append(fees[-1] + fee)
        counts.append(counts[-1] + len(msgs))
    blocks = [str(len(rows))]
    slots = []
    claims = []
    states = []
    done = sent = 0
    for kind, pos, msg, durable, cursor in trace:
        joint.extend(map(str, [kind, pos, msg, durable]))
        if kind == "block":
            blocks.extend(map(str, [pos, 1 + 2 * durable]))
            slots.append((cursor, done if cursor != done else len(rows)))
            done = cursor
        elif kind == "ack":
            ready = counts[done]
            front = ids[sent] if sent < ready else 0
            claims.append(((pos, ready, msg, front, durable), cursor))
            sent = cursor
        else:
            raise ValueError("joint operation")
        ready = counts[done]
        if sent > ready:
            raise ValueError("joint unpublished claim")
        states.append(
            (
                done,
                ready,
                sent,
                fees[done],
                ids[sent] if sent < ready else 0,
                ids[sent - 1] if sent else 0,
            )
        )
    if (len(slots), len(claims), done, sent) != (370, 126, 366, 112):
        raise ValueError("joint recovery inventory")
    # Compare the two Rattle decision projections and the combined Lean state.
    binary = ROOT / "bazel-bin/recovery_replay/recovery_replay"
    output = run(d, binary, *blocks)
    compare_joint(
        slots, (tuple(map(int, line.split())) for line in output.splitlines())
    )
    queue_model(d, claims)
    output = run(d, "lean", "--run", HERE / "Oracle.lean", *joint)
    compare_joint(
        states, (tuple(map(int, line.split())) for line in output.splitlines())
    )


def mutations(path, tool, expected):
    tx = next(k for k in expected if k.startswith("tx."))
    for key, value in [
        ("done", "0"),
        ("root", "wrong"),
        ("fees", "0"),
        (tx, None),
        ("sent", "0"),
        ("claimed.0", expected["claimed.1"]),
        ("out.0", "duplicate"),
    ]:

        def edit(v, key=key):
            change = batch({}, {key: v}) if v is not None else batch({}, {}, [key])
            write(path, tool, [(change, "applied")])

        edit(value)
        try:
            verify(read(path, tool), expected)
        except ValueError as err:
            if err.args != (key,):
                raise
        else:
            raise ValueError("accepted mutation")
        edit(expected.get(key))
    verify(read(path, tool), expected)


def damaged(path, tool, trees, state, retry):
    # The next committed block needs this exact predecessor. Try it against
    # each damaged store and verify that neither the batch nor the reader
    # can advance. Repair with the original bytes between independent edits.
    index = int(state["done"]) - 1
    key = f"tree.{index}"
    frame = trees[index]
    if index < 1 or len(trees[index - 1]) != len(frame):
        raise ValueError("wrong proof must have equal size")
    for replacement, problem in [
        (None, "missing tree"),
        (frame[:-4], "tree size"),
        (trees[index - 1], "tree bytes"),
    ]:
        if replacement == frame:
            raise ValueError("identical edit")
        change = (
            batch({key: frame}, {}, [key])
            if replacement is None
            else batch({key: frame}, {key: replacement})
        )
        write(path, tool, [(change, "applied")])
        write(path, tool, [(retry, "skip")])
        current = read(path, tool)
        try:
            stored_tree.checkpoint(current, trees)
        except ValueError as e:
            if e.args != ((problem, index),):
                raise
        else:
            raise ValueError("changed tree accepted")
        write(path, tool, [(batch({key: replacement or ""}, {key: frame}), "applied")])
        repaired, _ = stored_tree.checkpoint(read(path, tool), trees)
        verify(repaired, state)


def replay(d, rows, engine, name, commands, labels, proofs):
    trees = [r[2] for r in proofs]
    if len(trees) != len(rows):
        raise ValueError("stored proof count")
    check_sources()
    filename, digest = TOOLS[name]
    tool = Path(os.environ["RECOVERY_TOOLS"]).resolve() / filename
    if hashlib.sha256(tool.read_bytes()).hexdigest() != digest:
        raise ValueError(tool)
    ids = [msg for row in rows for msg in outputs(row)]
    cuts = [
        i + 1 for i, r in enumerate(rows) if r[0] == 39 and outputs(r) and r[5][-1][2]
    ]
    if len(cuts) != 13 or len(ids) != 112:
        raise ValueError("recovery cuts")
    d.mkdir()
    initial = batch({"done": ""}, snapshot(rows, 0, 0))
    final = snapshot(rows, len(rows), len(ids))
    continuous = d / "continuous"
    continuous.mkdir()
    write(
        continuous,
        tool,
        [
            (initial, "applied"),
            *blocks(rows, engine, 0, len(rows), "commit", trees, []),
            *((ack(i, msg, "commit"), "applied") for i, msg in enumerate(ids)),
        ],
    )
    reference, _ = stored_tree.checkpoint(read(continuous, tool), trees)
    verify(reference, final)
    snapshots = [recovery_receipts.snapshot("continuous", reference)]

    path = d / "interrupted"
    path.mkdir()
    write(path, tool, [(initial, "applied")])
    state, disk = stored_tree.checkpoint(read(path, tool), trees)
    verify(state, snapshot(rows, 0, 0))
    snapshots.append(recovery_receipts.snapshot("initial", state))
    duplicate = None
    trace = []
    reopens = {}
    # Each ack cut leaves further work. More outputs are appended before retry.
    for stop, target, cut in [
        (cuts[2], 15, "before"),
        (cuts[6], 41, "after"),
        (cuts[12], 69, "flush"),
        (len(rows), len(ids), "commit"),
    ]:
        start = int(state["done"])
        sent = int(state["sent"])
        requests = list(blocks(rows, engine, start, stop, cut, trees, disk))
        if duplicate:
            requests.insert(0, (duplicate, "skip"))
            trace.append(("block", start - 1, 0, 1, start))
        # Retain the last durable block's original batch for a delayed redelivery.
        duplicate = requests[-1 - int(cut == "before")][0].replace(
            "end " + cut + "\n", "end commit\n"
        )
        write(path, tool, requests, cut)
        state, disk = stored_tree.checkpoint(read(path, tool), trees)
        verify(state, snapshot(rows, stop - int(cut == "before"), sent))
        if cut == "before":
            retry = requests[-1][0].replace("end before\n", "end commit\n")
            damaged(path, tool, trees, state, retry)
        snapshots.append(recovery_receipts.snapshot(cut + "-block", state))
        done = int(state["done"])
        for p in range(start, stop):
            trace.append(("block", p, 0, int(p < done), min(p + 1, done)))
        reopens[len(trace)] = state
        # Wrong ID, out of order, and a retry of a previous acknowledgment.
        rejected = [(sent, 0), (sent + 1, ids[sent + 1])]
        if sent:
            rejected.append((sent - 1, ids[sent - 1]))
        requests = []
        for p, msg in rejected:
            requests.append((ack(p, msg, "commit"), "skip"))
            trace.append(("ack", p, msg, 1, sent))
        for p in range(sent, target):
            at = cut if p + 1 == target else "commit"
            requests.append((ack(p, ids[p], at), "applied"))
        write(path, tool, requests, cut)
        state, disk = stored_tree.checkpoint(read(path, tool), trees)
        verify(state, snapshot(rows, done, target - int(cut == "before")))
        snapshots.append(recovery_receipts.snapshot(cut + "-claim", state))
        observed = int(state["sent"])
        for p in range(sent, target):
            durable = int(p < observed)
            trace.append(("ack", p, ids[p], durable, p + durable))
        reopens[len(trace)] = state
        if cut == "before":
            # Rejected inputs have no write request. Reopen the partially
            # drained store after the native batch to check all keys.
            refused = successor.refusals(engine, commands)
            verify(stored_tree.checkpoint(read(path, tool), trees)[0], state)
    verify(state, reference)
    # Try the same ID outside the queue and a repeated final delivery.
    end = len(ids)
    write(path, tool, [(ack(p, ids[-1], "commit"), "skip") for p in (end, end - 1)])
    trace.extend([("ack", p, ids[-1], 1, end) for p in (end, end - 1)])
    stale, disk = stored_tree.checkpoint(read(path, tool), trees)
    stored, packet = stored_tree.replay(d, rows, disk, engine, trees)
    verify(stale, reference)
    snapshots.append(recovery_receipts.snapshot("stale", stale))
    joint_model(d, rows, ids, trace)
    reopens[len(trace)] = stale
    actions, history = successor.replay(
        d, rows, commands, labels, trace, reopens, refused
    )
    mutations(path, tool, {**final, **{f"tree.{i}": v for i, v in enumerate(trees)}})
    print(marker(name), flush=True)
    return snapshots, actions, history, refused, stored, packet
