"""Compare fixed-session signing traces with independently executed rule tables."""

import argparse
import hashlib
import itertools
import os
import subprocess
import tempfile
from pathlib import Path

import round2
import round6
from compare import ROOT, parse, run, source
from round2 import RTOS, TOS

HERE = ROOT / "check/finality"


def paths():
    def group(kind, slot, branch=0):
        return [(v, kind, slot, branch) for v in range(3)]

    a = group(0, 0)
    final = group(1, 0)
    skips = group(2, 1)
    child = group(0, 2)
    late = group(1, 2)
    for order in itertools.permutations(range(3)):
        first = [a[i] for i in order]
        yield (
            "delay-" + "".join(map(str, order)),
            4,
            1,
            first[:2] + final + first[2:] + final + child + skips + child + late,
        )
    yield (
        "recover",
        4,
        1,
        a + final + skips + child + late + a + final + skips + child + late,
    )
    yield "no-parent", 4, 1, child + skips + child
    yield "gap", 4, 1, a + skips[:2] + child + late
    yield (
        "fork",
        4,
        1,
        a + final + group(0, 0, 1) + group(1, 0, 1) + skips + group(0, 2, 1),
    )
    yield "locks", 4, 1, a + group(2, 0) + final + skips + child + late
    yield "three", 4, 1, a + final + skips + child + late + group(0, 3) + group(1, 3)
    # At exactly 1/3 faulty weight, one faulty signer is shared by two quorums.
    yield (
        "boundary",
        3,
        1,
        [(i, k, 0, b) for k in [0, 1] for b in [0, 1] for i in [2, b]],
    )


def tables(directory, engine, n):
    cert, decide = directory / "cert", directory / "decision"

    def table(d, cmd, rows):
        data = round2.invoke(d, [d / cmd], dict(enumerate(rows)))
        out = parse(cmd, data)
        if set(out) != set(range(len(rows))):
            raise ValueError(cmd)
        return {row: out[i] for i, row in enumerate(rows)}

    subsets = [ids for k in range(n + 1) for ids in itertools.combinations(range(n), k)]
    weights = table(
        cert, engine, [(n, n, *([1] * n), len(ids), *ids) for ids in subsets]
    )
    quorum = {
        r[-r[n + 2] :] if r[n + 2] else (): w > 0 and w % 2 == 0
        for r, w in weights.items()
    }
    pairs = [(0, a + 10 * b) for a, b in itertools.product(range(1, 8), repeat=2)]
    parents = [
        (1, s, p, 0, 0, e, m)
        for s, p in enumerate((0, 1, 1, 3))
        for e in range(2)
        for m in range(1 << (s - p))
    ]
    gates = table(decide, "rust" if engine == "rust" else "cpp", pairs + parents)
    return quorum, gates


def native(tables, n, f, events):
    quorum, gates = tables
    signed = set()

    def cert(k, s, b):
        return quorum[tuple(i for i in range(n) if (i, k, s, b) in signed)]

    def token(k, b):
        return 7 if k == 2 else 1 + 3 * k + b

    for index, event in enumerate(events):
        who, k, s, b = event
        after = (0, 1, 1, 3)[s]
        evidence = int(after > 0 and (cert(0, after - 1, b) or cert(1, after - 1, b)))
        mask = sum(1 << (j - after) for j in range(after, s) if cert(2, j, 0))
        ready = gates[(1, s, after, 0, 0, evidence, mask)] == 0
        free = all(
            gates[(0, token(t, h) + 10 * token(k, b))] % 3 != 2
            for i, t, j, h in signed
            if i == who and j == s
        )
        ok = who + f >= n or (free and (ready, cert(0, s, b), True)[k])
        again = event in signed
        if ok:
            signed.add(event)
        yield [index, int(ok), int(again), int(cert(k, s, b)), len(signed)]


def compare(key, expected, actual):
    if not expected or actual != expected:
        raise ValueError(f"{key}: {expected} vs {actual}")


def controls():
    good = [[0, 1, 0, 0, 1], [1, 1, 0, 0, 2]]
    for bad in [
        [],
        good[:-1],
        good + good[:1],
        good + [[2, 0, 0, 0, 2]],
        [[0, 0, 0, 0, 1], good[1]],
    ]:
        try:
            compare("control", good, bad)
        except ValueError:
            continue
        raise ValueError("bad trace accepted")
    compare("restore", good, good)
    print("PASS finality comparator controls")


def build(d, tos, rtos):
    os.environ["LEAN_PATH"] = str(d / "cert")
    for name in ["decision", "cert"]:
        (d / name).mkdir()
    round2.cpp(d / "decision", ROOT.parent / "tos", tos)
    round2.rust(d / "decision", ROOT.parent / "rtos", rtos)
    round6.build(d / "cert", tos, rtos)
    c = d / "cert"
    (c / "Cert.lean").write_bytes((c / "Rules.lean").read_bytes())
    for name in [
        "Simplex/Vote",
        "Simplex/Protocol",
        "Simplex/Trace",
        "Simplex/Witness",
        "Cert",
        "Finality",
    ]:
        if name.startswith("Simplex"):
            (c / (name + ".lean")).write_bytes(
                source(ROOT.parent / "tos", tos, "formal/lean/" + name + ".lean")
            )
        if name == "Finality":
            (c / "Finality.lean").write_bytes((HERE / "Finality.lean").read_bytes())
        report = run(
            c, "lean", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"
        )
        if b"sorryAx" in report or (
            name == "Finality"
            and report.count(
                b"depends on axioms: [propext, Classical.choice, Quot.sound]"
            )
            != 6
        ):
            raise ValueError(report)
        if name == "Finality":
            print(report.decode())


def replay(d, tos, rtos):
    build(d, tos, rtos)
    cache = {
        (engine, n): tables(d, engine, n)
        for n in [3, 4]
        for engine in ["cpp", "portable", "rust"]
    }
    traces = list(paths())
    encoded = [
        [n, f, len(events), *(v for event in events for v in event)]
        for _, n, f, events in traces
    ]
    data = "".join(" ".join(map(str, line)) + "\n" for line in encoded)
    lean = iter(
        subprocess.check_output(
            ["lean", "-DwarningAsError=true", "--run", HERE / "Oracle.lean"],
            input=data,
            text=True,
            cwd=d / "cert",
        ).splitlines()
    )
    digest = hashlib.sha256(data.encode())
    count = 0
    for (key, n, f, events), line in zip(traces, encoded, strict=True):
        expected = [list(map(int, next(lean).split())) for _ in events]
        for engine in ["cpp", "portable", "rust"]:
            compare(
                key + "/" + engine,
                expected,
                list(native(cache[engine, n], n, f, events)),
            )
        binary = ROOT / "bazel-bin/finality_replay/finality_replay"
        raw = run(d, binary, *map(str, line))
        compare(
            key, expected, [list(map(int, row.split())) for row in raw.splitlines()]
        )
        if key == "boundary":
            compare(key, [1, 1], [expected[i][3] for i in [5, 7]])
        if key == "recover":
            split = len(events) // 2
            prefix = run(
                d,
                binary,
                str(n),
                str(f),
                str(split),
                *map(str, line[3 : 3 + 4 * split]),
            )
            compare(key, raw.splitlines()[:split], prefix.splitlines())
            compare(key, [1] * split, [row[2] for row in expected[split:]])
        if key == "gap":
            compare(key, [0] * 6, [row[1] for row in expected[-6:]])
        digest.update(raw)
        count += len(events)
    if next(lean, None) is not None:
        raise ValueError("extra Lean output")
    print(
        "PASS finality",
        len(traces),
        "traces",
        count,
        "events",
        digest.hexdigest(),
        tos,
        rtos,
    )


if __name__ == "__main__":
    controls()
    parser = argparse.ArgumentParser()
    parser.add_argument("--main", action="store_true")
    refs = [(TOS, RTOS)]
    if parser.parse_args().main:
        tips = tuple(
            run(ROOT.parent / r, "git", "rev-parse", "origin/main").decode().strip()
            for r in ["tos", "rtos"]
        )
        if tips not in refs:
            refs.append(tips)
    for pair in refs:
        with tempfile.TemporaryDirectory() as tmp:
            replay(Path(tmp), *pair)
