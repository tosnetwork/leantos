import base64
import json
import os
import sys
from pathlib import Path

sys.path.insert(0, "formal/transfer")
import ledger as l
from pytosiq_core import Address, Cell, InternalMsgInfo, MessageAny, StateInit
from pytosiq_core.tlb.block import CurrencyCollection
from pytosiq_core.tlb.transaction import Transaction


def encode(c):
    return base64.b64encode(c.to_boc()).decode()


if not __debug__:
    raise RuntimeError("checks require assertions")
root = Path(os.environ["POOL_SOURCE"])
keys = ["transaction_hash", "account_hash", "shard_account_hash", "outcome"]


def state(shard):
    data = l.account_of(shard).storage.state.state_init.data
    s = data.begin_parse()
    assert s.load_uint(32) == 1397773873 and s.load_uint(16) == 1
    s.skip_bits(256)
    n = s.load_uint(64)
    r = s.load_uint(32)
    s.skip_bits(256)
    u = s.load_uint(64)
    s.skip_bits(32)
    debt = s.load_coins()
    floor = s.load_coins()
    assert floor == 50000000000
    return [debt, n, u, r], l.balance_of(shard) - floor, data.hash


def charge(config, version):
    p = l.HashMap.parse(l.load(config).begin_parse(), 32)
    s = p[8].load_ref().begin_parse()
    assert s.load_uint(8) == 196 and s.load_uint(32) == version
    g = p[21].load_ref().begin_parse()
    assert g.load_uint(8) == 209
    limit, flat = g.load_uint(64), g.load_uint(64)
    assert g.load_uint(8) == 222
    return flat + ((240000 - limit) * g.load_uint(64) + 65535) // 65536


def request(msg):
    b = MessageAny.deserialize(l.load(msg).begin_parse()).body.begin_parse()
    code = b.load_uint(32)
    b.skip_bits(64)
    if code == 1397248001:
        return 1, b.load_coins(), 0, None
    assert code == 1397248002
    b.skip_bits(72)
    amount, fee = b.load_coins(), b.load_coins()
    return (3 if amount else 2), amount, fee, b.load_address() if amount else None


def destination(d, dst):
    assert l.raw(dst) == l.raw(
        Address(json.loads((d / "fixture.json").read_text())["destination"]["address"])
    )
    msg = MessageAny(
        info=InternalMsgInfo(
            ihr_disabled=True,
            bounce=False,
            bounced=False,
            src=Address("0:" + "11" * 32),
            dest=dst,
            value=CurrencyCollection(1000000000),
            ihr_fee=0,
            fwd_fee=0,
            created_lt=0,
            created_at=0,
        ),
        init=StateInit(
            code=Cell.one_from_boc((d / "destination-code.boc").read_bytes()),
            data=Cell.empty(),
        ),
        body=Cell.empty(),
    )
    return encode(msg.serialize())


def replay(client, log, version, kind):
    d = root / kind
    rows = json.loads((d / f"comparison-v{version}.json").read_text())
    assert len(rows) == 4
    cost = charge(rows[0]["context"]["config"], version)
    receipts = {}

    def go(name, shard, msg, index, exit_code=0):
        c = dict(
            rows[0]["context"],
            shard_account=shard,
            message=msg,
            lt=2000000001 + index * 100,
        )
        res = client.run(c)
        log.write(json.dumps([version, kind, client.name, name, c, res]) + "\n")
        assert res["outcome"] == "accepted"
        receipts[name] = {k: res[k] for k in keys}
        cell = l.load(res["transaction"])
        tx = Transaction.deserialize(cell.begin_parse())
        assert cell.refs[0].begin_parse().load_maybe_ref().hash == l.load(msg).hash
        assert tx.description.aborted == (exit_code != 0)
        assert getattr(tx.description.compute_ph, "exit_code", None) == exit_code
        assert tx.outmsg_cnt <= 1
        m = l.only_message(cell) if tx.outmsg_cnt else None
        info = MessageAny.deserialize(m.begin_parse()).info if m else None
        inbound = MessageAny.deserialize(l.load(msg).begin_parse()).info
        cash = [
            l.balance_of(shard),
            inbound.value.tomis,
            tx.total_fees.tomis,
            info.value.tomis if m else 0,
            info.fwd_fee if m else 0,
        ]
        after = res["shard_account"]
        assert sum(cash[:2]) == sum(cash[2:]) + l.balance_of(after)
        return after, encode(m) if m else None, info, cash

    def event(pool, account, cash, phase, op, amount, fee, valid=1):
        fields, backing, _ = state(pool)
        labels = [1, 2] if op in (2, 3) else [0, 0]
        return [
            [op, amount, fee, backing, valid, *labels, *cash],
            [valid, *fields, phase, fields[2] - 1, l.balance_of(account)],
        ]

    prefix = []
    empty = l.empty_shard()
    pool = empty
    for i, row in enumerate(rows):
        msg = row["context"]["message"]
        pool, pay, info, cash = go(row["name"], pool, msg, i)
        assert receipts[row["name"]] == row["cpp"] == row["rtos"]
        if i == 0:
            assert state(pool)[0] == [0, 0, 1, 0] and not pay
            continue
        op, amount, fee, dst = request(msg)
        assert op == (1 if i < 3 else (2 if kind == "transfer" else 3))
        phase = int(op == 3)
        assert bool(pay) == bool(phase)
        prefix.append(event(pool, pool, cash, phase, op, amount, fee))
    refused, _, refund, cash = go("repeat", pool, msg, 6, 152)
    assert refund.bounced and state(pool)[2] == state(refused)[2]
    paths = {
        "repeat": prefix + [event(refused, refused, cash, phase, op, amount, fee, 0)]
    }
    if pay:
        assert (
            info.bounce
            and not info.bounced
            and info.value.tomis == amount
            and l.raw(info.dest) == l.raw(dst)
        )
        dest, _, _, _ = go("setup", empty, destination(d, dst), 0)
        received, extra, _, cash = go("deliver", dest, pay, 4)
        assert not extra and l.balance_of(received) > l.balance_of(dest)
        paths["deliver"] = prefix + [event(pool, received, cash, 0, 5, amount, 0)]
        absent, bounce, ret, cash = go("return", empty, pay, 4, None)
        assert ret.bounced and l.raw(ret.dest) == l.raw(info.src)
        returning = event(pool, absent, cash, 2, 6, amount, 0)
        restored, extra, _, cash = go("recover", pool, bounce, 5)
        assert not extra
        paths["recover"] = prefix + [
            returning,
            event(restored, restored, cash, 0, 4, ret.value.tomis, cost),
        ]
    return paths, receipts


def main():
    cpp = l.Emulator(os.environ["TRANSFER_EMULATOR"], os.environ["TRANSFER_CLI"])
    rust = l.Executor(os.environ["TRANSFER_EXECUTOR"])
    paths = {}
    with open(sys.argv[2], "x") as log:
        for version in [16, 17]:
            for kind in ["transfer", "withdrawal"]:
                left = replay(cpp, log, version, kind)
                right = replay(rust, log, version, kind)
                assert left == right
                for key, path in left[0].items():
                    paths[f"{version}/{kind}/{key}"] = path
    Path(sys.argv[1]).write_text(json.dumps(paths, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
