"""Exact unsigned arithmetic with private stack slots for the quorum wrappers."""

import argparse
import hashlib
import json
import operator
import re
import subprocess
from pathlib import Path

import z3 as z
from ir import translate
from validate import PINS, build

if not __debug__:
    raise RuntimeError("run with Python assertions enabled")
if z.get_version_string() != "4.15.3":
    raise RuntimeError("use z3-solver 4.15.3")

# Bind every byte including attributes and metadata outside our interpreter.
PINS_IR = {
    "portable.raw.ll": "27119d9aae5906bca00ec74204905b25fd386cd7cdcd139ad298da57f8753642",
    "rust.raw.ll": "78018a50e7ef08dce5ff535e47957cd57f020611367ea79ec9773507e40a53ee",
    "wide.raw.ll": "ee58e9b072254645a2e60dee48fed3a4e8910de9bd5557a3e4d4720ded8b215e",
    "portable.in.ll": "9ae7125cfc2d30527b8d99e746fa0c021d3e84362bcbfd8612e30ef8be92bbc7",
    "rust.in.ll": "98135d40bfd3de949f327513fe479eb8aebef6b4a6289b340b7ea87daf322f79",
    "wide.in.ll": "0caab29331c9cdbf11b17c4341f78aa5f023c6bbf87448e6f5af5f2ca27bafb6",
}
t = z.Int("t")
domain = z.And(0 <= t, t < 2**64)


def execute(text):
    pairs = re.findall(
        r"^define [^\n]*?@(\w+)\(i64 noundef (%\w+)\)[^\n]*\{\n(.*?)^\}",
        text,
        re.MULTILINE | re.DOTALL,
    )
    funcs = {n: (arg, body) for n, arg, body in pairs}
    assert len(funcs) == len(pairs) == text.count("\ndefine ")
    # Each call owns its allocas. No pointers escape or cross a call.
    # Every reachable scalar result must fit without wrapping.
    checks = []
    trace = []

    def call(name, arg, stack):
        assert name not in stack and name in funcs, "call"
        param, body = funcs[name]
        env = {param: (64, arg)}
        slots = {}
        lines = [line.split(";")[0].strip() for line in body.splitlines()]

        def get(k, b):
            if k.isdecimal():
                assert int(k) < 2**b
                return z.IntVal(int(k))
            assert env[k][0] == b
            return env[k][1]

        pc = 0
        while pc < len(lines):
            line = lines[pc]
            pc += 1
            if not line or line == "start:":
                continue
            trace.append(name + " " + line)
            lhs, eq, op = line.partition(" = ")
            if not eq:
                op, lhs = lhs, None
            else:
                assert lhs not in slots and lhs not in env
            if m := re.fullmatch(r"alloca (ptr|i32|i64|i128), align (\d+)", op):
                ty, a = m.groups()
                n = 8 if ty == "ptr" else int(ty[1:]) // 8
                assert lhs and int(a) == n
                explicit = f"@llvm.lifetime.start.p0(i64 {n}, ptr {lhs})" in body
                slots[lhs] = [ty, n, not explicit, None, explicit]
                continue
            if m := re.fullmatch(
                r"call void @llvm.lifetime\.(start|end)\.p0\(i64 (\d+), ptr (%\w+)\)(?: #\d+)?",
                op,
            ):
                kind, n, ptr = m.groups()
                s = slots[ptr]
                assert not lhs and int(n) == s[1] and s[2] != (kind == "start"), (
                    "lifetime"
                )
                s[2] = kind == "start"
                s[3] = None
                continue
            if m := re.fullmatch(
                r"(load|store) i(64|128)(?: (%\w+))?, ptr (%\w+), align (\d+), !tbaa !\d+",
                op,
            ):
                mode, w, x, ptr, a = m.groups()
                s = slots[ptr]
                assert s[0] == "i" + w and s[1] == int(a), "layout"
                assert s[2], "dead"
                b = int(w)
                if mode == "store":
                    assert not lhs and x
                    s[3] = get(x, b)
                    continue
                assert not x and s[3] is not None, "uninitialized"
                y = s[3]
            elif m := re.fullmatch(
                r"call noundef i64 @(\w+)\(i64 noundef (%\w+)\)(?: #\d+)?", op
            ):
                b = 64
                y = call(m[1], get(m[2], 64), stack + [name])
            elif m := re.fullmatch(r"(zext|trunc) i(64|128) (%\w+) to i(64|128)", op):
                b = int(m[4])
                assert (int(m[2]) < b) == (m[1] == "zext") and int(m[2]) != b
                y = get(m[3], int(m[2]))
            elif m := re.fullmatch(
                r"(mul|add|udiv|urem) i(64|128) ([%\w]+), ([%\w]+)", op
            ):
                b = int(m[2])
                u, v = get(m[3], b), get(m[4], b)
                if m[1] in ("udiv", "urem"):
                    assert m[4].isdecimal() and int(m[4]) > 0, "divisor"
                if m[1] == "mul":
                    assert m[3].isdecimal() or m[4].isdecimal()
                y = {
                    "mul": operator.mul,
                    "add": operator.add,
                    "udiv": operator.truediv,
                    "urem": operator.mod,
                }[m[1]](u, v)
            elif m := re.fullmatch(r"icmp ugt i128 (%\w+), (\d+)", op):
                b = 1
                y = z.If(get(m[1], 128) > get(m[2], 128), 1, 0)
            elif m := re.fullmatch(
                r"br i1 (%\w+), label %([.\w]+), label %([.\w]+)", op
            ):
                assert not lhs and lines.count(m[3] + ":") == 1
                # Only the normal edge is modeled. Discharge this for all inputs.
                checks.append(get(m[1], 1) == 0)
                target = lines.index(m[3] + ":")
                assert pc <= lines.index(m[2] + ":") < target, "edge"
                pc = target + 1
                continue
            elif m := re.fullmatch(r"ret i64 (%\w+)", op):
                assert not lhs and all(not s[4] or not s[2] for s in slots.values()), (
                    "lifetime"
                )
                return get(m[1], 64)
            else:
                raise ValueError(op)
            assert lhs
            checks.extend([0 <= y, y < 2**b])
            env[lhs] = (b, y)
        raise ValueError("no return")

    value = call("threshold", t, [])
    return value, z.And(*checks), trace


def query(path, prop, expected):
    solver = z.SolverFor("QF_LIA")
    solver.set(timeout=15000)
    solver.add(domain, z.Not(prop))
    path.write_text(solver.to_smt2())
    replay = z.SolverFor("QF_LIA")
    replay.set(timeout=15000)
    replay.add(z.parse_smt2_file(str(path)))
    answer = replay.check()
    assert answer == expected, (path, answer)
    print(path, answer, replay.model()[t] if answer == z.sat else "-")


def verify(d, v):
    def stage(k):
        return (d / f"{v}.{k}.ll").read_text()

    for a, b, p in [("raw", "in", "cgscc(inline)"), ("in", "split", "function(sroa)")]:
        subprocess.run(
            ["opt-21", "-S", "-passes=" + p, f"{v}.{a}.ll", "-o", f"{v}.{b}.ll"],
            check=True,
            cwd=d,
        )
    joined, split = stage("pre").splitlines(), stage("split").splitlines()
    assert joined[0] == f"; ModuleID = '{v}.raw.ll'"
    assert split[0] == f"; ModuleID = '{v}.in.ll'"
    assert joined[1:] == split[1:]
    for suffix in ("raw", "in"):
        name = f"{v}.{suffix}.ll"
        if hashlib.sha256((d / name).read_bytes()).hexdigest() != PINS_IR[name]:
            raise ValueError(f"unreviewed module: {name}")
    raw, inline = stage("raw"), stage("in")
    x, c1, tr = execute(raw)
    y, c2, ti = execute(inline)
    a, c3 = translate(stage("pre"), t)
    b, c4 = translate(stage("post"), t)
    (d / f"{v}.trace").write_text("\n".join(tr + ["---"] + ti) + "\n")
    query(
        d / f"{v}.chain.smt2",
        z.And(c1, c2, c3, c4, x == y, y == a, a == b, b == (2 * t + 2) / 3),
        z.unsat,
    )
    for i, s in enumerate([raw, inline]):
        mutant, n = re.subn(r"(add i(?:128|64) %\w+, )2\n", r"\g<1>1\n", s)
        assert n == 1
        m, ok, _ = execute(mutant)
        query(d / f"{v}.round{i}.smt2", z.And(ok, m == a), z.sat)
    if v == "wide":
        mutant = raw.replace("18446744073709551615", "1")
        _, c, _ = execute(mutant)
        query(d / "throw.smt2", c, z.sat)
        for cause, old, new in [
            ("layout", "load i64, ptr %2, align 8", "load i64, ptr %2, align 16"),
            ("uninitialized", "store i64 %0, ptr %2, align 8, !tbaa !5", ""),
            (
                "dead",
                "%9 = load i128",
                "call void @llvm.lifetime.end.p0(i64 16, ptr %3) #5\n  %9 = load i128",
            ),
            ("divisor", "udiv i128 %11, 3", "udiv i128 %11, 0"),
            (
                "call",
                "call noundef i64 @_ZN3tos16quorum_thresholdEm",
                "call noundef i64 @threshold",
            ),
            ("edge", "label %15, label %22", "label %22, label %15"),
        ]:
            assert old in raw
            try:
                execute(raw.replace(old, new, 1))
            except AssertionError as e:
                assert str(e) == cause, (cause, e)
            else:
                raise ValueError(cause)
            print("refused", cause)
    rx, rc, _ = execute(stage("raw"))
    query(d / f"{v}.recover.smt2", z.And(rc, rx == b, b == (2 * t + 2) / 3), z.unsat)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--sources", type=Path, required=True)
    args = parser.parse_args()
    formula = Path(__file__).resolve().parents[1] / "bridge/threshold.expr"
    if formula.read_text().strip() != "(((2 * t) + 2) / 3)":
        raise ValueError("review shared term")
    out = args.out.resolve()
    out.mkdir()
    for label, pair in PINS.items():
        d = out / label
        build(d, args.sources.resolve(), pair)
        for variant in ("wide", "portable", "rust"):
            verify(d, variant)
        hashes = {
            p.name: hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(d.iterdir())
            if p.is_file()
        }
        (d / "early.json").write_text(json.dumps(hashes, indent=2) + "\n")
    print("PASS early quorum", len(PINS) * 3, "chains")


if __name__ == "__main__":
    main()
