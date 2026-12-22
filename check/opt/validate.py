"""Translation validation for the three x86-64 quorum functions."""

import argparse
import hashlib
import json
import re
import shutil
import subprocess
from pathlib import Path

import z3
from ir import translate

HERE = Path(__file__).resolve().parent
PINS = {
    "baseline": (
        "9eb45461ccb653cf0ed8997ee13f62ec049ab392",
        "aff10f52f35306bf772e2b2f951c2d7116a9a74d",
    ),
    "reviewed": (
        "73a5562b33e28f5251b13fcdd25ba332fc3c85ff",
        "03b6288e41d95d9beb2348c9c0c1a41852fbcfc2",
    ),
}


def verify(pre, post, path, expected):
    t = z3.Int("t")
    a, ok_a = translate(pre, t)
    b, ok_b = translate(post, t)
    s = z3.SolverFor("QF_LIA")
    s.set(timeout=30000)
    s.add(t >= 0, t < 2**64)
    s.add(
        z3.Not(
            z3.And(
                ok_a,
                ok_b,
                a == b,
                a == (2 * t + 2) / 3,
                3 * b >= 2 * t,
                z3.Or(b == 0, 3 * (b - 1) < 2 * t),
            )
        )
    )
    path.write_text(s.to_smt2())
    verdict = s.check()
    if verdict != expected:
        raise ValueError((path, verdict))
    print(path.name, verdict, s.model() if verdict == z3.sat else "")


def build(d, source, commits):
    d.mkdir()
    commands = []

    def run(*args):
        commands.append(args)
        return subprocess.check_output(args, cwd=d)

    def extract(repo, rev, name, target):
        path = d / target
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(run("git", "-C", str(source / repo), "show", rev + ":" + name))

    cpp, rust = commits
    extract("tos", cpp, "tos/quorum.h", "tos/quorum.h")
    extract(
        "tos", cpp, "formal/esbmc/include/tos/tos-types.h", "include/tos/tos-types.h"
    )
    extract("rtos", rust, "block/src/quorum.rs", "quorum.rs")
    for file in ("wrapper.cpp", "wrapper.rs"):
        shutil.copy(HERE / file, d)
    versions = [
        run(*c).decode()
        for c in (
            ("opt-21", "--version"),
            ("clang++-21", "--version"),
            ("rustc", "-vV"),
        )
    ]
    if "LLVM version: 21." not in versions[2] or z3.get_version_string() != "4.15.3":
        raise ValueError("use Rust with LLVM 21 and z3-solver 4.15.3")
    for variant in ("wide", "portable", "rust"):
        raw = variant + ".raw.ll"
        if variant == "rust":
            run(
                "rustc",
                "--edition=2021",
                "--crate-type=lib",
                "--emit=llvm-ir",
                "-C",
                "opt-level=3",
                "-C",
                "no-prepopulate-passes",
                "-C",
                "panic=abort",
                "wrapper.rs",
                "-o",
                raw,
            )
        else:
            flag = ["-DTOS_QUORUM_FORCE_PORTABLE"] if variant == "portable" else []
            run(
                "clang++-21",
                "-Iinclude",
                "-std=c++20",
                "-O3",
                "-Xclang",
                "-disable-llvm-passes",
                "-S",
                "-emit-llvm",
                *flag,
                "wrapper.cpp",
                "-o",
                raw,
            )
        pre, post = variant + ".pre.ll", variant + ".post.ll"
        run("opt-21", "-S", "-passes=cgscc(inline),function(sroa)", raw, "-o", pre)
        run("opt-21", "-S", "-passes=default<O3>", pre, "-o", post)
        before, after = ((d / n).read_text() for n in (pre, post))
        if any('target triple = "x86_64-' not in f for f in (before, after)):
            raise ValueError("expected x86-64")
        verify(before, after, d / (variant + ".smt2"), z3.unsat)
        # Mutate the checked text in memory. Require a concrete counterexample.
        bound = re.search(r"range\(i64 0, -?\d+\)", after)
        if not bound:
            raise ValueError("review optimizer range annotations")
        for label, old, new in (
            ("round", ", 2\n", ", 1\n"),
            ("range", bound[0], "range(i64 0, 1)"),
        ):
            changed = after.replace(old, new, 1)
            if changed == after:
                raise ValueError((variant, label))
            verify(before, changed, d / (variant + "." + label + ".smt2"), z3.sat)
        if variant == "portable":
            changed = after.replace("shl nuw i64", "shl nuw nsw i64", 1)
            verify(before, changed, d / "portable.signed.smt2", z3.sat)
        if variant == "wide":
            changed = before.replace(", 18446744073709551615\n", ", 10\n")
            verify(changed, after, d / "wide.throw.smt2", z3.sat)
        for token, replacement in (
            ("ret i64 ", "call void @noop()\n  ret i64 "),
            ("udiv ", "sdiv "),
        ):
            changed = after.replace(token, replacement, 1)
            try:
                translate(changed, z3.Int("t"))
            except ValueError as err:
                if "outside the threshold fragment" not in str(err):
                    raise
                print(variant, "EXPECTED REJECTION", token)
            else:
                raise ValueError("accepted unsupported IR")
        verify(before, after, d / (variant + ".restored.smt2"), z3.unsat)
    hashes = {
        str(p.relative_to(d)): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted(d.rglob("*"))
        if p.is_file()
    }
    tools = {}
    for tool in ("rustc", "clang++-21", "opt-21"):
        exe = Path(shutil.which(tool)).resolve()
        tools[str(exe)] = hashlib.sha256(exe.read_bytes()).hexdigest()
    record = {
        "tools": tools,
        "revisions": commits,
        "commands": commands,
        "versions": versions,
        "z3": z3.get_version_string(),
        "sha256": hashes,
    }
    (d / "manifest.json").write_text(json.dumps(record, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    parser.add_argument("--sources", type=Path, default=HERE.parents[2])
    args = parser.parse_args()
    if (
        HERE.parent / "bridge/threshold.expr"
    ).read_text().strip() != "(((2 * t) + 2) / 3)":
        raise ValueError("review shared term")
    args.out.mkdir()
    for name, pair in PINS.items():
        build(args.out.resolve() / name, args.sources.resolve(), pair)
