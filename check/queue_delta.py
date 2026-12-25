"""Compare frozen offline candidate validation, nonempty queue deltas and restart traces."""

import hashlib
import json
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import causal
import delivery
import recovery_store as store
from compare import ROOT, run, source
from recovery_history import run_case
from round2 import RTOS
from round7 import PINS

VALIDATOR = "a221a7cf3b6e64d502e1e102c94f9727fc60a9c1df698a145645903fc6123d6c"
FIELDS = "cb9975028a4e5307fea145ebe802af4455cdc2225985af8b48e58dd6dee4b0c8"
CODEC = "48d5c6e6dc95a5fd4028f2aed905e84fdd8833040abf21638f6f31a7b01f1285"
PREFIX = "Queue delta transcript"
FAMILIES = (
    "cross-workchain-transit",
    "roundtrip-queue",
    "finalized-short-dequeue",
    "finalized-relay-dequeue",
    "long-dequeue",
    "queue-account-mutants",
    "queue-descriptor-mutants",
)
INPUTS = (
    "8fa38aa3569c48283b32102930bb6718234049079b6235fab9fff1295b9e3737",
    "9a9c8161ddfa6816342954790952c3008947e076a804cb9763c01746fb61f609",
)
OUTCOMES = (
    "00b35ea85a48cef1817bbc66b3b0be13c7d3b7d07c48a3204bafeacf986d0ee0",
    "27e1ff0c7f92f5e50b37ac3a3076dfc228fec29e8e1964cec35d2bae33b41123",
)
SNAPSHOTS = "0e474c35aca4ab8a8051886d7ef6494cbb5e81fadd0fa2cd7ca8448c613d6038"
REQUEUE = "validator::validate_query::tests::accepts_native_transit_requeue_at_capacity"


def pinned(file, digest):
    if hashlib.sha256(file.read_bytes()).hexdigest() != digest:
        raise ValueError(("queue tool", file))
    return file


def encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


def expand(x, blobs):
    if isinstance(x, dict):
        if list(x) == ["blob"]:
            return blobs[x["blob"]]
        return {k: expand(v, blobs) for k, v in x.items()}
    if isinstance(x, list):
        return [expand(v, blobs) for v in x]
    return x


def fixtures(d):
    repo = os.environ["FEE_RTOS"]
    for filename in ("old.boc", "next.boc", "descriptors.boc"):
        (d / filename).write_bytes(
            source(
                repo, RTOS, "rtos/src/validator/tests/data/native-requeue/" + filename
            )
        )
    rejected = []
    for i, names in enumerate((FAMILIES[:5], FAMILIES[5:])):
        cases = []
        effects = []
        for name in names:
            base = "rtos/tests/data/conformance/validate/fixtures/native-" + name
            blobs = (
                {}
                if name == "roundtrip-queue"
                else json.loads(source(repo, RTOS, base + ".blobs.json"))
            )
            for line in source(repo, RTOS, base + ".jsonl").splitlines():
                row = json.loads(line)
                ctx = expand(row["context"], blobs)
                cases.append(encode(ctx))
                effects.append(encode(row["effects"]))
                if i:
                    rejected.append(int(ctx["block_id"]["root_hash"], 16))
        inputs = ("\n".join(cases) + "\n").encode()
        outputs = ("\n".join(effects) + "\n").encode()
        if (
            len(cases) != (267 if i else 15)
            or hashlib.sha256(inputs).hexdigest() != INPUTS[i]
            or hashlib.sha256(outputs).hexdigest() != OUTCOMES[i]
        ):
            raise ValueError("queue fixtures")
        (d / ("rejected" if i else "input")).write_bytes(inputs)
    return rejected


def verdicts(d, binary):
    for i, name in enumerate(("input", "rejected")):
        records = subprocess.check_output(
            [binary, "validate"],
            cwd=d,
            input=(d / name).read_bytes(),
            timeout=180,
            stderr=subprocess.PIPE,
        )
        lines = [encode(json.loads(row)) for row in records.splitlines()]
        if (
            hashlib.sha256(("\n".join(lines) + "\n").encode()).hexdigest()
            != OUTCOMES[i]
        ):
            raise ValueError(("queue verdicts", binary, name))


def flat(rows):
    return [v for row in rows for v in row]


def command(row):
    block, old, new, (start, stop, a, b, notes), _ = row
    # The last case is a dictionary fixture and uses its descriptor root as ID.
    ident = int(row[4][2][0] if block == "requeue" else block, 16)
    fields = [ident, int(old, 16), int(new, 16), start, stop]
    for count, minimum, items in (a, b):
        fields.extend([count, minimum, *flat(items)])
    return [*fields, len(notes), *flat(notes)]


def attempts(ids, rejected):
    # Each tuple is position, verdict/durability flags, candidate ID, expected
    # cursor, expected emitted slot and the physical cut selected for this write.
    n = len(ids)
    for bad in rejected:
        yield 0, 2, bad, 0, n, "commit"
    for i, ident in enumerate(ids):
        yield i, 2, ident, i, n, "commit"
        yield i, 3, ident + 1, i, n, "commit"
        yield i, 1, ident, i, n, "before"
        yield i, 3, ident, i + 1, i, "after" if i % 2 == 0 else "flush"
        yield i, 3, ident, i + 1, n, "commit"


def model(d, rows, trace):
    expected = []
    commands = []
    for row in rows:
        commands.append(command(row))
        _, _, a, b, notes = row[3]
        old, new = a[2], b[2]
        edits = 5 + sum(3 * len(items) + (len(items) > 1) for items in (old, new))
        edits += 5 * len(notes) + sum(r[1] in (7, 13) for r in notes)
        expected.append(
            [sum(i not in new for i in old), sum(i not in old for i in new), edits]
        )
    if (
        list(map(sum, zip(*expected, strict=True))) != [22, 13, 376]
        or len(trace) != 347
    ):
        raise ValueError("queue change inventory")
    slots = [[r[3], r[4]] for r in trace]
    inputs, relays, requests = delivery.project(d / "deltas", commands)
    inputs.extend([[len(trace)], *[r[:3] for r in trace]])
    data = "".join(" ".join(map(str, line)) + "\n" for line in inputs).encode()
    result = subprocess.check_output(
        [
            "lean",
            "-DwarningAsError=true",
            "--run",
            ROOT / "check/recovery/SuccessorOracle.lean",
            "queue-delta",
        ],
        cwd=d,
        input=data,
    )
    if [
        list(map(int, s.split())) for s in result.splitlines()
    ] != expected + relays + slots:
        raise ValueError("queue transition model")
    args = [len(rows)]
    for pos, flags, block, *_ in trace:
        args.extend([pos, flags if block == commands[pos][0] else flags & 2])
    output = run(d, ROOT / "bazel-bin/recovery_replay/recovery_replay", *map(str, args))
    if [list(map(int, s.split())) for s in output.splitlines()] != slots:
        raise ValueError("queue Rattle cursor")
    return requests


def prepare(d):
    base = d / "deltas"
    base.mkdir()
    rejected = fixtures(base)
    raw = run(
        Path(os.environ["FEE_TOS"]),
        "uv",
        "run",
        "--frozen",
        "--no-sync",
        "python",
        ROOT / "check/block/queue_inputs.py",
        base,
    )
    if hashlib.sha256(raw).hexdigest() != FIELDS:
        raise ValueError("queue projection")
    rows = list(map(json.loads, raw.splitlines()))
    ids = [command(row)[0] for row in rows]
    if len(set(ids + rejected)) != 283:
        raise ValueError("queue candidate identity")
    trace = list(attempts(ids, rejected))
    requests = model(d, rows, trace)
    print(MODEL, flush=True)
    return rows, trace, requests


def marker(label, digest, pin):
    return f"{PREFIX} {label} {digest} {pin} 16 queue pairs 48 cells {CODEC}"


def check(d, rows, binary, label, digest, pin):
    causal.check_cells(
        d,
        [r for row in rows for r in row[4]],
        binary,
        label,
        {"roots": 1, "canonical": False},
        CODEC,
    )
    print(marker(label, digest, pin), flush=True)


def validate(log, paired):
    expected = [marker(*entry) for entry in paired]
    if (
        not expected
        or [line for line in log.splitlines() if line.startswith(PREFIX)] != expected
    ):
        raise ValueError("missing, out-of-order or changed queue delta transcripts")


def record(r, after):
    # Keep the full ordered entries with their authenticated endpoint root.
    return encode([r[1 + after], r[3][2 + after]])


def snapshot(rows, cursor):
    values = {"cursor": str(cursor), "approved": "1"}
    for i, r in enumerate(rows):
        values[f"block.{i}"] = str(command(r)[0])
        key = "installed" if i < cursor else "pending"
        values[f"{key}.{i}"] = record(r, i < cursor)
    return values


def request(rows, pos, flags, block, cut):
    before = f"pending.{pos}"
    after = f"installed.{pos}"
    guards = {
        "cursor": pos,
        "approved": flags & 1,
        f"block.{pos}": block,
        before: record(rows[pos], False),
        after: "",
    }
    return store.batch(
        guards, {"cursor": pos + 1, after: record(rows[pos], True)}, [before], cut
    )


def persisted(d, tool, rows, trace):
    clean = d / "clean"
    path = d / "cut"
    clean.mkdir()
    path.mkdir()
    initial = (store.batch({"cursor": ""}, snapshot(rows, 0)), "applied")
    ordinary = [
        (request(rows, i, 3, command(r)[0], "commit"), "applied")
        for i, r in enumerate(rows)
    ]
    store.write(clean, tool, [initial, *ordinary])
    target = store.read(clean, tool)
    store.verify(target, snapshot(rows, len(rows)))
    store.write(path, tool, [initial])
    pending = []
    transcript = hashlib.sha256()
    observed = []
    for pos, flags, block, cursor, slot, cut in trace:
        status = "applied" if slot < len(rows) or cut == "before" else "skip"
        pending.append((request(rows, pos, flags, block, cut), status))
        # Each skip is checked by the adapter. Reopen after every crash and
        # after the final retry, comparing all pre/post states and ordinals.
        if cut == "commit" and cursor != len(rows):
            continue
        store.write(path, tool, pending, cut)
        pending = []
        actual = store.read(path, tool)
        store.verify(actual, snapshot(rows, cursor))
        observed.append(int(actual["cursor"]))
        transcript.update((encode(actual) + "\n").encode())
    if pending or observed != [v for i in range(len(rows)) for v in (i, i + 1)] + [
        len(rows)
    ]:
        raise ValueError("recovery cursor cuts")
    store.verify(actual, target)
    return transcript.hexdigest()


MODEL = "PASS queue changes 22 removals 13 insertions 376 edits 347 cursor checks"
MARKERS = (
    "PASS queue fixture " + REQUEUE,
    *(
        f"PASS queue validator {label} {pin} 15 acceptances 267 refusals 33 snapshots {SNAPSHOTS}"
        for label, pin in (("cpp", PINS["TRANSFER_CLI"]), ("rust", VALIDATOR))
    ),
)


def replay(d, tools, rows, trace):
    base = d / "deltas"
    run_case(base / "requeue", tools, REQUEUE)
    store.check_sources()
    print(MARKERS[0], flush=True)

    def execute(config):
        name, binary, digest = config
        verdicts(base, pinned(binary.resolve(), digest))
        filename, pin = store.TOOLS[name]
        directory = base / filename
        directory.mkdir()
        observed = persisted(directory, pinned(tools / filename, pin), rows, trace)
        if observed != SNAPSHOTS:
            raise ValueError(("queue snapshots", name, observed))

    configs = [
        ("TRANSFER_CLI", Path(os.environ["TRANSFER_CLI"]), PINS["TRANSFER_CLI"]),
        (
            "BLOCK_RUST",
            Path(os.environ.get("RECOVERY_VALIDATE", tools / "validate_conformance")),
            VALIDATOR,
        ),
    ]
    # Both readers consume immutable files, and each adapter owns its stores.
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(execute, configs))
    for mark in MARKERS[1:]:
        print(mark, flush=True)
