"""Translate the same input commands to decimal arguments, never expected outputs."""

import copy
import hashlib
import json
import os
import subprocess
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path("formal/transfer").resolve()))
import replay

NAMES = ["sender", "receiver"]
KINDS = ["refused", "skipped", "failed", "done", "send"]
ACTIONS = ["", "sent", "ignored", "no_funds", "none", "none", "none"]
BOUNCES = ["", "none", "none", "none", "sent", "no_funds", "none"]


def encode(text):
    lines = [line.split() for line in text.splitlines()]
    data = []
    for chain in ["0", "1"]:
        price = lines.pop(0)
        if price[:2] != ["prices", chain] or len(price) != 11:
            raise ValueError(price)
        data.extend(price[2:])
    if lines.pop(0) != ["start"]:
        raise ValueError("missing start")
    accounts = {}
    while lines[0][0] == "account":
        _, name, chain, balance = lines.pop(0)
        accounts[name] = (chain, balance)
    if list(accounts) not in (NAMES, NAMES[:1]):
        raise ValueError(accounts)
    chains, balances = zip(
        accounts["sender"], accounts.get("receiver", ("0", "0")), strict=True
    )
    data.extend((*chains, *balances, len(lines)))
    for index, row in enumerate(lines):
        if index == 0:
            if row[:2] != ["external", "sender"]:
                raise ValueError(row)
            ext = row[2:4]
            rent = row[4:8]
            computation = row[8:]
            size = [0, 0]
        else:
            if row[0] != "deliver":
                raise ValueError(row)
            ext = [0, 0]
            rent = row[1:5]
            computation = row[5:-2]
            size = row[-2:]
        kind = KINDS.index(computation[0])
        fields = [0, 0, 0, 0, 0, 0, *size]
        if kind == 4:
            _, used, dst, value, bounce, pay, ignore, cells, bits = computation
            if index or dst not in accounts:
                raise ValueError(row)
            fields = [used, NAMES.index(dst), value, bounce, pay, ignore, cells, bits]
        elif kind >= 2:
            _, fields[0] = computation
        elif len(computation) != 1:
            raise ValueError(row)
        data.extend((*ext, *rent, kind, *fields))
    return list(map(str, data)), list(map(int, balances)), len(lines)


def decode(raw, balances, count):
    steps = []
    for i, line in enumerate(raw.splitlines()):
        (
            key,
            status,
            account,
            balance,
            owed,
            cost,
            paid,
            gas,
            charge,
            fees,
            dst,
            value,
            carry,
            flag,
            total,
        ) = map(int, line.split())
        if (
            key != i
            or not 0 <= status <= 6
            or account not in (0, 1)
            or dst not in (0, 1)
            or flag not in (0, 1)
        ):
            raise ValueError(line)
        step = {
            "outcome": "refused" if not status else "accepted",
            "self": NAMES[account],
            "total": total,
        }
        if not status:
            if balance != balances[account] or any(
                [owed, cost, paid, gas, charge, fees, value, carry, flag]
            ):
                raise ValueError("refusal changed state")
        else:
            msg = None
            if status in (1, 4):
                msg = {
                    "src": NAMES[account],
                    "dst": NAMES[dst],
                    "value": value,
                    "fwd_fee": carry,
                    "bounce": bool(flag),
                    "bounced": status == 4,
                }
            elif value or carry or flag:
                raise ValueError("unreported output")
            balances[account] = balance
            step.update(
                balance=balance,
                owed=owed,
                import_fee=cost,
                rent_fee=paid,
                gas_fee=gas,
                send_fee=charge,
                fees=fees,
                action=ACTIONS[status],
                bounce=BOUNCES[status],
                out=msg,
            )
        steps.append(step)
    if len(steps) != count:
        raise ValueError("step count mismatch")
    return steps


def extra():
    # Fixed lump 10, flat gas 2, zero rent price. Debt below is supplied separately.
    prices = "".join(f"prices {i} 10 0 0 32768 0 2 0 0 0\n" for i in (0, 1))
    for name, b, v, bounce, pay, tail in [
        ("exact-debit", 32, 10, 1, 1, "done 0"),
        ("one-short", 31, 10, 1, 1, None),
        ("exact-deduction", 22, 10, 0, 0, "skipped"),
        ("below-fee", 22, 9, 0, 0, None),
        ("exact-bounce", 34, 12, 1, 1, "failed 0"),
        ("short-bounce", 33, 11, 1, 1, "failed 0"),
        ("large", 2**120 - 1, 2**119, 0, 1, "done 0"),
        ("protected", 35, 13, 1, 1, "failed 0"),
        ("unprotected", 35, 13, 0, 1, "skipped"),
    ]:
        text = prices + f"start\naccount sender 0 {b}\naccount receiver 1 0\n"
        text += (
            f"external sender 0 0 0 0 0 0 send 0 receiver {v} {bounce} {pay} 0 8 0\n"
        )
        if tail:
            debt = 15 if name in ("protected", "unprotected") else 0
            text += f"deliver 0 0 0 {debt} {tail} 0 0\n"
        if name in ("protected", "exact-bounce"):
            text += "deliver 0 0 0 0 skipped 0 0\n"
        yield name, text
    yield (
        "unaffordable-gas",
        prices + "start\naccount sender 0 11\nexternal sender 0 0 0 0 0 0 done 0\n",
    )


def compare(expected, actual):
    diff = replay.compare_frozen(expected, actual)
    if diff:
        raise ValueError(diff[:3])


def controls(expected):
    name = "delivered/basechain"
    for key in ("balance", "fees", "out", "missing", "duplicate", "extra"):
        wrong = copy.deepcopy(expected)
        steps = wrong[name]
        if key == "out":
            steps[0]["out"]["fwd_fee"] += 1
        elif key == "missing":
            steps.pop()
        elif key == "duplicate":
            steps.append(steps[-1])
        elif key == "extra":
            wrong["extra"] = steps
        else:
            steps[0][key] += 1
        try:
            compare(expected, wrong)
        except ValueError as e:
            print("EXPECTED REJECTION", key, str(e)[:110])
        else:
            raise RuntimeError(f"accepted {key}")


def record(name, **fields):
    if "TRANSFER_LOG" in os.environ:
        path = Path(os.environ["TRANSFER_LOG"]) / "leantos.jsonl"
        with path.open("a") as log:
            print(json.dumps({"case": name, **fields}), file=log)


def main(rules, driver):
    doc = replay.ledger.read(replay.CASES)
    replay.paths.check_document(doc)
    inputs = {c["id"]: replay.expectation_input(c, doc["config"]) for c in doc["cases"]}
    if len(inputs) != 43:
        raise ValueError("case count")
    fixed = set(inputs)
    inputs.update(extra())
    expected, actual = {}, {}
    digest = hashlib.sha256()
    for name, text in inputs.items():
        args, balances, count = encode(text)
        record(name, commands=text, arguments=args)
        oracle = subprocess.check_output([rules], input=text, text=True)
        expected[name] = [json.loads(line) for line in oracle.splitlines()]
        res = subprocess.run(
            [driver, *args], text=True, capture_output=True, check=False
        )
        record(
            name, lean=oracle, leantos=res.stdout, error=res.stderr, code=res.returncode
        )
        if res.returncode:
            raise RuntimeError(f"{name} {text} {res.stdout} {res.stderr}")
        digest.update((name + "\n" + res.stdout).encode())
        actual[name] = decode(res.stdout, balances, count)
    compare(
        {n: expected[n] for n in fixed},
        replay.without_hashes(replay.ledger.read(replay.RESULTS)),
    )
    controls(expected)
    compare(expected, actual)
    for group, size, ok, refused in [
        (fixed, 43, 73, 6),
        (set(inputs) - fixed, 10, 18, 1),
    ]:
        counts = Counter(s["outcome"] for n in group for s in actual[n])
        if len(group) != size or counts != {"accepted": ok, "refused": refused}:
            raise ValueError(f"unexpected coverage {len(group)} {counts}")
        print("Lean/LEANTOS", len(group), "paths", sorted(counts.items()), "PASS")
    print("path digest", digest.hexdigest())


if __name__ == "__main__":
    main(*sys.argv[1:])
