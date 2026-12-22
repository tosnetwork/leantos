"""Replay two real in-flight payments on isolated native executors."""

import hashlib
import json
import os
import sys
from pathlib import Path

from native import (
    Cell,
    MessageAny,
    Transaction,
    charge,
    destination,
    encode,
    keys,
    l,
    request,
    root,
    state,
)

history = Path(
    "tools/shielded-pool-circuit/fixtures/pool-history-development.json"
).read_bytes()
assert (
    hashlib.sha256(history).hexdigest()
    == "d89bb603adcc72c896514470bff79e3072dd860990fe2f21a1bda603a88181b6"
)
rows = json.loads(history)["transactions"]


def message(encoded):
    return MessageAny.deserialize(l.load(encoded).begin_parse())


def payment(body):
    s = body.begin_parse()
    s.skip_bits(32)
    query = s.load_uint(64)
    digest = s.load_ref().begin_parse().load_uint(256)
    assert query == digest % (2**64)
    return digest


def replay(client, version, log):
    d = root / "withdrawal"
    base = json.loads((d / f"comparison-v{version}.json").read_text())[0]["context"]
    cost = charge(base["config"], version)
    receipts = {}
    empty = l.empty_shard()

    def go(label, shard, msg, i, refused=False):
        context = dict(
            base,
            now=1700000000,
            shard_account=shard,
            message=msg,
            lt=2000000001 + 100 * i,
        )
        result = client.run(context)
        assert result["outcome"] == "accepted" and label not in receipts
        receipts[label] = {k: result[k] for k in keys}
        log.write(json.dumps([version, client.name, label, context, result]) + "\n")
        cell = l.load(result["transaction"])
        tx = Transaction.deserialize(cell.begin_parse())
        assert cell.refs[0].begin_parse().load_maybe_ref().hash == l.load(msg).hash
        assert tx.description.aborted == refused
        assert getattr(tx.description.compute_ph, "exit_code", None) == (
            None if refused else 0
        )
        assert tx.outmsg_cnt <= 1
        out = encode(l.only_message(cell)) if tx.outmsg_cnt else None
        info = message(out).info if out else None
        cash = [
            l.balance_of(shard),
            message(msg).info.value.tomis,
            tx.total_fees.tomis,
            info.value.tomis if info else 0,
            info.fwd_fee if info else 0,
        ]
        after = result["shard_account"]
        assert cash[2] > 0 and sum(cash[:2]) == sum(cash[2:]) + l.balance_of(after)
        return after, out, cash

    def observation(key, op, amount, fee, pool, account, cash, phase):
        fields, backing, _ = state(pool)
        return [
            [*divmod(key, 2**128), op, amount, fee, backing, *cash],
            [1, *fields, phase, l.balance_of(account)],
        ]

    pool = empty
    payments = []
    prefix = []
    for i in (0, 1, 2, 3, 4, 5, 6, 8):
        row = rows[i]
        cell = Cell.one_from_boc(bytes.fromhex(row["boc"]))
        assert cell.hash.hex() == row["hash"]
        msg = encode(cell.refs[0].begin_parse().load_maybe_ref())
        pool, out, cash = go(str(i), pool, msg, i)
        if i == 5:
            initial = state(pool)[0]
            assert initial == [4000000000, 4, 1, 0]
        if i < 6:
            assert not out
            continue
        op, amount, fee, dst = request(msg)
        assert (op, amount, fee) == (3, 1000000000, 20000000)
        m = message(out)
        assert (
            m.info.bounce
            and l.raw(dst) == l.raw(m.info.dest)
            and amount == m.info.value.tomis
        )
        key = payment(m.body)
        s = message(msg).body.begin_parse()
        s.skip_bits(len(s.bits) - 256)
        assert key == s.load_uint(256)
        payments.append((key, out))
        prefix.append(observation(key, op, amount, fee, pool, pool, cash, 1))
    assert payments[0][0] != payments[1][0]
    assert state(pool)[0] == [1960000000, 10, 5, 2]
    target = message(payments[1][1]).info.dest
    dest, _, _ = go("deploy", empty, destination(d, target), 0)
    paths = {}
    for steps in ("abcd", "acbd", "acdb", "cabd", "cadb", "cdab", "abe", "aeb", "eab"):
        # a,c return. b,d recover. e delivers the second payout.
        current = pool
        bounces = {}
        events = prefix.copy()
        for j, step in enumerate(steps):
            index = int(step in "cde")
            key, pay = payments[index]
            label = f"{steps}/{step}"
            if step in "ac":
                account, bounce, cash = go(label, empty, pay, 10 + j, True)
                m = message(bounce)
                assert m.info.bounced and payment(m.body.refs[0]) == key
                assert m.body.refs[0].hash == message(pay).body.hash
                bounces[index] = bounce
                op, amount, fee, phase = 6, 0, 0, 2
            elif step in "bd":
                bounce = bounces.pop(index)
                current, out, cash = go(label, current, bounce, 10 + j)
                assert not out
                account = current
                op, amount, fee, phase = 4, message(bounce).info.value.tomis, cost, 4
            else:
                account, out, cash = go(label, dest, pay, 10 + j)
                assert not out and l.balance_of(account) > l.balance_of(dest)
                op, amount, fee, phase = 5, cash[1], 0, 3
            events.append(
                observation(key, op, amount, fee, current, account, cash, phase)
            )
        assert not bounces
        assert state(current)[0][3] == int("e" in steps)
        paths[steps] = [initial, events]
    return paths, receipts


if __name__ == "__main__":
    cpp = l.Emulator(os.environ["TRANSFER_EMULATOR"], os.environ["TRANSFER_CLI"])
    rust = l.Executor(os.environ["TRANSFER_EXECUTOR"])
    combined = {}
    with open(sys.argv[2], "x") as log:
        for version in (16, 17):
            left = replay(cpp, version, log)
            right = replay(rust, version, log)
            assert left == right
            for name, path in left[0].items():
                combined[f"{version}/{name}"] = path
    Path(sys.argv[1]).write_text(json.dumps(combined, sort_keys=True) + "\n")
