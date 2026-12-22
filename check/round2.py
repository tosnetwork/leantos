"""Round 2. Build exact native rule excerpts, Lean models and replay RATOS."""

import argparse
import hashlib
import itertools
import os
import shutil
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

from compare import ROOT, compare, parse, run, source
from native_scope import SETTLEMENT

HERE = ROOT / "check/validator"
TOS = "f076bc6d556836f1dab542f93fa8ddccad82867c"
RTOS = "44ef248666a7de7a61e2ea2ca6c1f11cdd6ebcfc"
VECTOR_HASH = "d0d84119883e72004a06c2798d4e6d53da4308353362862c388b4b01c14c62d8"


def section(text, start, end):
    if text.count(start) != 1:
        raise ValueError(f"source drift: expected exactly one {start!r}")
    pos = text.index(start)
    return text[pos : text.index(end, pos)]


def cpp(d, repo, rev):
    def load(path):
        return source(repo, rev, "validator/consensus/" + path).decode()

    declarations = section(
        load("signing-ledger.h"), "enum class DecisionKind", "// ===== Limits"
    )
    methods = section(
        load("signing-ledger.cpp"),
        "Check DecisionIndex::check(",
        "std::optional<std::int64_t> DecisionIndex::seq_of(",
    )
    (d / "decision.inc").write_text(declarations + methods)
    pool = load("simplex/pool.cpp")
    (d / "parent.inc").write_text(
        section(pool, "bool maybe_resolve_request(", "void maybe_resolve_requests()")
    )
    cast = section(
        pool,
        "auto seqno = co_await owning_bus().publish<PersistOwnVoteIntent>",
        "\n  }",
    )
    (d / "cast.inc").write_text(cast)
    run(d, "g++", "-std=c++20", "-O2", "-I.", HERE / "native.cpp", "-o", "cpp")


def rust(d, repo, rev):
    for name in ["decision_rule", "parent_rule"]:
        (d / (name + ".rs")).write_bytes(
            source(repo, rev, f"rtos/simplex/src/{name}.rs")
        )
    text = source(repo, rev, "rtos/simplex/src/signing_coordinator.rs").decode()
    # Preserve both pending branches and the original ordering. Skip the
    # after_sign checkpoint and live check (both no-ops here), then use
    # opaque bytes in place of verification and wire encoding.
    body = section(text, 'self.checkpoint("before_intent")?', "\n        })();")
    codec = section(
        body, 'self.checkpoint("after_sign")?', "record.signed = Some(bytes.clone());"
    )
    (d / "authorize.inc").write_text(
        "{\n" + body.replace(codec, "let bytes = signature;\n") + "\n}\n"
    )
    shutil.copy(HERE / "native.rs", d)
    run(d, "rustc", "--edition=2021", "-O", "native.rs", "-o", "rust")


def lean(d, args, tos, rtos):
    os.environ["LEAN_PATH"] = str(d)
    for mod in [
        "Simplex/Quorum",
        "Simplex/Vote",
        "Simplex/Protocol",
        "Simplex/Journal",
        "Simplex/Release",
        "Transfer/Rules",
        *(["Transfer/Settle"] if tos == SETTLEMENT else []),
        "Vectors",
        "Rules",
        "Oracle",
    ]:
        path = d / (mod + ".lean")
        path.parent.mkdir(exist_ok=True)
        if mod in ("Rules", "Oracle"):
            shutil.copy(HERE / path.name, path)
        else:
            path.write_bytes(source(args.tos, tos, f"formal/lean/{mod}.lean"))
        report = run(
            d,
            "lean",
            "-DwarningAsError=true",
            "-o",
            mod + ".olean",
            path.name if mod in ("Rules", "Oracle") else mod + ".lean",
        )
        if b"sorryAx" in report:
            raise ValueError("unproved Lean declaration")
        if report:
            print(report.decode(), end="")
    table = run(d, "lean", "--run", "Vectors.lean", "decision-log")
    for repo, rev in [(args.tos, tos), (args.rtos, rtos)]:
        if source(repo, rev, "formal/vectors/decision-log.txt") != table:
            raise ValueError(f"decision table drift: {repo} {rev}")
    if hashlib.sha256(table).hexdigest() != VECTOR_HASH:
        raise ValueError("decision table changed, review the corpus before updating")
    return table


def decisions(table):
    tokens = ["NA", "NB", "NC", "FA", "FB", "FC", "S"]
    for i, line in enumerate(table.decode().splitlines()):
        votes, results = line.split(" : ")
        digits = [tokens.index(v) + 1 for v in votes.split()]
        if len(digits) != len(results.split()):
            raise ValueError("decision count mismatch")
        out = 1
        for v in results.split():
            out = 3 * out + ["new", "same", "conflict"].index(v)
        yield i, (0, int("".join(map(str, reversed(digits))))), out


def parents():
    # None is encoded as after = 0. One additional case per slot exercises
    # the C++ entry precondition, normalized to Reject by the adapter.
    for s in range(6):
        yield (1, s, s + 1, 0, 0, 1, 0)
        for a, f, o in itertools.product(range(s + 1), range(s + 2), range(2)):
            evidence = (0,) if not a else (1, 2) if a == f else (0, 1, 2)
            for e, m in itertools.product(evidence, range(1 << (s - a))):
                yield (1, s, a, f, o, e, m)
    top = 2**32 - 1
    for gap in (0, 1, 2, 31, 32):
        for mask in sorted({0, (1 << gap) - 1}):
            yield (1, top, top - gap, top - gap, 0, 1, mask)


def wire(rows):
    return "".join(" ".join(map(str, (k, *v))) + "\n" for k, v in rows.items()).encode()


def invoke(d, cmd, rows):
    return subprocess.run(
        cmd, cwd=d, input=wire(rows), check=True, stdout=subprocess.PIPE
    ).stdout


def replay(d, args, tos, rtos):
    print("commits", tos, rtos, flush=True)
    cpp(d, args.tos, tos)
    rust(d, args.rtos, rtos)
    table = lean(d, args, tos, rtos)
    rows, expected = {}, {}
    for k, v, out in decisions(table):
        rows[k] = v
        expected[k] = out
    if len(set(rows.values())) != 2800:
        raise ValueError("incomplete decision traces")
    rest = (
        list(parents())
        + [(2, p, e) for p in range(9) for e in range(11)]
        + [(3, f) for f in range(4)]
    )
    if Counter(v[0] for v in rest) != {1: 2811, 2: 99, 3: 4} or len(set(rest)) != len(
        rest
    ):
        raise ValueError("incomplete or duplicate validator inputs")
    extra = dict(enumerate(rest, len(rows)))
    model = parse("Lean", invoke(d, ["lean", "--run", "Oracle.lean"], extra))
    if model.keys() != extra.keys():
        raise ValueError("Lean output missing inputs")
    if [model[k] for k, v in extra.items() if v[0] == 3] != [3, 0, 1, 1]:
        raise ValueError("signing gate observations changed")
    rows.update(extra)
    expected.update(model)
    print("cases by mode", sorted(Counter(v[0] for v in rows.values()).items()))
    for mode in (1, 2, 3):
        print(
            "mode",
            mode,
            "outcomes",
            sorted(
                Counter(expected[k] for k, v in rows.items() if v[0] == mode).items()
            ),
        )
    native = {k: v for k, v in rows.items() if v[0] != 2}
    for label in ("cpp", "rust"):
        compare(label, invoke(d, [d / label], native), {k: expected[k] for k in native})
        print(label, len(native), "PASS")
    driver = ROOT / "bazel-bin/replay/replay"
    keys = list(rows)
    output = b""
    for i in range(0, len(keys), 512):
        argv = wire({k: rows[k] for k in keys[i : i + 512]}).decode().split()
        output += run(d, driver, *argv)
    compare("RATOS", output, expected)
    print("RATOS", len(expected), "PASS", hashlib.sha256(output).hexdigest())


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--tos", type=Path, default=ROOT.parent / "tos")
    ap.add_argument("--rtos", type=Path, default=ROOT.parent / "rtos")
    ap.add_argument("--main", action="store_true")
    args = ap.parse_args()
    refs = [(TOS, RTOS)]
    if args.main:
        refs.append(
            tuple(
                run(r, "git", "rev-parse", "origin/main").decode().strip()
                for r in (args.tos, args.rtos)
            )
        )
    for pair in refs:
        with tempfile.TemporaryDirectory() as tmp:
            replay(Path(tmp), args, *pair)


if __name__ == "__main__":
    main()
