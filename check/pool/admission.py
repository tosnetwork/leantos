"""Isolated V1 admission checks. No key generation or transaction submission."""

import json
import os
import subprocess
import sys
from functools import cache
from pathlib import Path

from native import MessageAny, Transaction, encode, keys, l, request, root, state
from pytosiq_core import Builder, Cell


@cache
def witnesses(values):
    lines = subprocess.check_output(
        [os.environ["POOL_PATHS"], *map(str, values)], text=True
    ).splitlines()
    assert len(lines) == 3 * len(values)
    out = []
    for i in range(0, len(lines), 3):
        initial, index, low, j, high = map(int, lines[i].split())
        w = (
            Builder()
            .store_uint(index, 32)
            .store_uint(low, 256)
            .store_uint(j, 32)
            .store_uint(high, 256)
        )
        for line in lines[i + 1 : i + 3]:
            fields = list(map(int, line.split()))
            assert len(fields) == 72
            tail = None
            for k in reversed(range(0, 72, 3)):
                chunk = Builder()
                for x in fields[k : k + 3]:
                    chunk.store_uint(x, 256)
                if tail is not None:
                    chunk.store_ref(tail)
                tail = chunk.end_cell()
            w.store_ref(tail)
        out.append((initial, low, w.end_cell()))
    return out


def roots(pool):
    s = l.account_of(pool).storage.state.state_init.data.begin_parse()
    s.skip_bits(48)
    anchor = s.load_uint(256)
    s.skip_bits(96)
    return anchor, s.load_uint(256)


def replace(cell, i, new):
    refs = cell.refs.copy()
    refs[i] = new
    return Cell(cell.bits.copy(), refs)


def duplicate(msg, pool, history, pair):
    original = MessageAny.deserialize(l.load(msg).begin_parse())
    body = original.body
    anchor, current = roots(pool)
    # The attempted duplicate equals the predecessor of the next unused
    # integer. Its membership path is genuine, so the strict inequality
    # must fail at 116, after authentication of the predecessor at 115.
    prefix = history
    bundle = Builder()
    for value in pair:
        duplicate = value in prefix
        target = value + 1 if duplicate else value
        initial, low, path = witnesses(prefix + (target,))[-1]
        if prefix == history:
            assert initial == current
        bundle.store_ref(path)
        if duplicate:
            assert low == value
            if prefix == history:
                bundle.store_ref(body.refs[3].refs[1])
            break
        prefix = prefix + (value,)
    else:
        raise ValueError("expected a duplicate")
    proof = (
        Builder()
        .store_uint(anchor, 256)
        .store_uint(pair[0], 256)
        .store_uint(pair[1], 256)
    )
    for ref in body.refs[0].refs:
        proof.store_ref(ref)
    original.body = replace(replace(body, 0, proof.end_cell()), 3, bundle.end_cell())
    return encode(original.serialize())


def inputs(msg, kind):
    original = MessageAny.deserialize(l.load(msg).begin_parse())
    body = original.body
    proof, _, auth, _ = body.refs

    def changed(b):
        original.body = b
        return encode(original.serialize())

    def flip(c, i):
        bits = c.bits.copy()
        bits[i] = not bits[i]
        return Cell(bits, c.refs.copy())

    # Well-sized but undecodable proof input, distinct from layout rejection.
    malformed = Builder().store_uint(0, 768).store_ref(proof.refs[1].refs[0]).end_cell()
    yield "decode", 11, changed(replace(body, 0, replace(proof, 1, malformed)))
    yield "digest", 137, changed(flip(body, -65))
    yield "signature2", 138, changed(replace(body, 2, replace(auth, 3, auth.refs[1])))
    yield (
        "proof-layout",
        241,
        changed(replace(body, 0, replace(proof, 1, Cell.empty()))),
    )
    yield (
        "note",
        262,
        changed(replace(body, 0, replace(proof, 0, flip(proof.refs[0], 255)))),
    )
    if kind == "withdrawal":
        s = body.begin_parse()
        header = s.load_uint(168)
        amount = s.load_coins()
        fee = s.load_coins()
        for name, x, y, code in [
            ("amount", amount + 1, fee, 202),
            ("amount-binding", 10_000_000_000, fee, 262),
            ("fee", amount, fee + 1, 262),
        ]:
            yield (
                name,
                code,
                changed(
                    Builder()
                    .store_uint(header, 168)
                    .store_coins(x)
                    .store_coins(y)
                    .store_slice(s.copy())
                    .end_cell()
                ),
            )
        yield "recipient", 262, changed(flip(body, -257))


def replay(client, version, kind, log):
    rows = json.loads((root / kind / f"comparison-v{version}.json").read_text())
    msg = rows[-1]["context"]["message"]
    original = MessageAny.deserialize(l.load(msg).begin_parse())
    p = original.body.refs[0].begin_parse()
    anchor, a, b = [p.load_uint(256) for _ in range(3)]
    fresh = 1
    assert len({fresh, a, b}) == 3 and min(a, b) > 2
    labels = {a: 1, b: 2, fresh: 3}
    receipts = {}
    paths = {}

    def execute(name, shard, message, index, exit_code):
        ctx = dict(
            rows[0]["context"],
            shard_account=shard,
            message=message,
            lt=2000000001 + 100 * index,
        )
        res = client.run(ctx)
        log.write(json.dumps([version, kind, client.name, name, ctx, res]) + "\n")
        assert res["outcome"] == "accepted"
        cell = l.load(res["transaction"])
        tx = Transaction.deserialize(cell.begin_parse())
        assert cell.refs[0].begin_parse().load_maybe_ref().hash == l.load(message).hash
        code = tx.description.compute_ph.exit_code
        assert code == exit_code and tx.description.aborted == (code != 0), (
            name,
            code,
            exit_code,
        )
        after = res["shard_account"]
        receipts[name] = {k: res[k] for k in keys}
        assert tx.outmsg_cnt <= 1
        out = (
            MessageAny.deserialize(l.only_message(cell).begin_parse()).info
            if tx.outmsg_cnt
            else None
        )
        if code:
            assert state(shard)[2] == state(after)[2]
            assert out and out.bounced
        cash = [
            l.balance_of(shard),
            MessageAny.deserialize(l.load(message).begin_parse()).info.value.tomis,
            tx.total_fees.tomis,
            out.value.tomis if out else 0,
            out.fwd_fee if out else 0,
        ]
        assert cash[2] > 0 and sum(cash[:2]) == sum(cash[2:]) + l.balance_of(after)
        return after, cash

    def event(after, cash, pair, ok, phase, valid=1, message=msg):
        op, amount, fee, _ = request(message)
        fields, backing, _ = state(after)
        return [
            [op, amount, fee, backing, valid, *pair, *cash],
            [ok, *fields, phase, fields[2] - 1, l.balance_of(after)],
        ]

    pool = l.empty_shard()
    prefix = []
    for i, row in enumerate(rows):
        before = pool
        message = row["context"]["message"]
        pool, cash = execute(row["name"], pool, message, i, 0)
        assert receipts[row["name"]] == row["cpp"] == row["rtos"]
        phase = int(i == 3 and kind == "withdrawal")
        if i:
            prefix.append(
                event(
                    pool, cash, [1, 2] if i == 3 else [0, 0], 1, phase, message=message
                )
            )
    assert roots(before)[0] == anchor
    for k, old in enumerate((a, b)):
        for slot in ["same", "first", "second"]:
            spent = () if slot == "same" else (a, b)
            start = pool if spent else before
            pair = {"same": (old, old), "first": (old, fresh), "second": (fresh, old)}[
                slot
            ]
            name = f"{slot}/{k}"
            message = duplicate(msg, start, spent, pair)
            after, cash = execute(name, start, message, 5, 116)
            paths[name] = (prefix if spent else prefix[:-1]) + [
                event(after, cash, [labels[x] for x in pair], 0, phase if spent else 0)
            ]
    for name, code, message in inputs(msg, kind):
        after, cash = execute(name, before, message, 5, code)
        paths["input/" + name] = prefix[:-1] + [
            event(after, cash, [1, 2], 0, 0, 0, message)
        ]
    return receipts, paths


if __name__ == "__main__":
    cpp = l.Emulator(os.environ["TRANSFER_EMULATOR"], os.environ["TRANSFER_CLI"])
    rust = l.Executor(os.environ["TRANSFER_EXECUTOR"])
    combined = {}
    with open(sys.argv[2], "x") as log:
        for version in (16, 17):
            for kind in ("transfer", "withdrawal"):
                left = replay(cpp, version, kind, log)
                right = replay(rust, version, kind, log)
                assert left == right
                for name, path in left[1].items():
                    combined[f"{version}/{kind}/{name}"] = path
    Path(sys.argv[1]).write_text(json.dumps(combined, sort_keys=True) + "\n")
