"""Check one arithmetic witness by definitional equality in both kernels."""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from compare import ROOT, run, source
from round2 import TOS

HERE = ROOT / "check/bridge"
RATTLE = (ROOT.parent / "rattle").resolve()
LIB = RATTLE / "antt/lib"
ANTT = RATTLE / "rattle/build/cargo/release/antt"


def witness():
    # Restrict the shared text to a single variable, decimal naturals and
    # fully parenthesized binary operators. No notation or free identifiers.
    raw = (HERE / "threshold.expr").read_text().strip()
    parts = iter(re.findall(r"[0-9]+|[^0-9 ]", raw))

    def parse():
        token = next(parts)
        if token == "t" or re.fullmatch("0|[1-9][0-9]*", token):
            return token
        if token != "(":
            raise ValueError(token)
        a = parse()
        op = next(parts)
        b = parse()
        if op not in ("+", "*", "/") or next(parts) != ")":
            raise ValueError(op)
        return f"({a} {op} {b})"

    if parse() != raw or next(parts, None) is not None:
        raise ValueError("noncanonical expression")
    return raw


def check(d, rev):
    expr = witness()
    print("bridge", rev, expr, hashlib.sha256(expr.encode()).hexdigest(), flush=True)
    mod = d / "Simplex"
    mod.mkdir()
    lean = source(ROOT.parent / "tos", rev, "formal/lean/Simplex/Quorum.lean").decode()
    module = mod / "Quorum.lean"
    module.write_text(lean)
    shutil.copy(ROOT / "check/Contract.lean", d)
    (d / "Threshold.lean").write_text(
        (HERE / "Threshold.lean").read_text().replace("@EXPR@", expr)
    )
    os.environ["LEAN_PATH"] = str(d)
    cmd = ["lean", "-DwarningAsError=true"]

    def compile_lean():
        for name in ("Simplex/Quorum", "Contract", "Threshold"):
            out = run(d, *cmd, "-o", name + ".olean", name + ".lean")
            if b"sorryAx" in out or (
                name == "Threshold"
                and out.count(
                    b"depends on axioms: [propext, Classical.choice, Quot.sound]"
                )
                + out.count(b"does not depend on any axioms")
                != 5
            ):
                raise ValueError(out)
        print(out.decode(), end="")

    compile_lean()
    src = d / "src"
    src.mkdir()
    (d / "antt-project.json").write_text(
        json.dumps(
            {
                "name": "bridge",
                "mounts": {"std": str(LIB), "native": str(LIB / "native")},
                "native-extensions": ["nat"],
            }
        )
    )
    spec = (ROOT / "quorum/specs/Lib.antt").read_text()
    target = src / "Lib.antt"
    template = (HERE / "Threshold.antt").read_text().replace("@EXPR@", expr)

    def write_antt(text):
        target.write_text(
            text.replace("from std.Path use ◌≡◌", "from std.Path use ◌≡◌, refl")
            + "\n"
            + template
        )

    write_antt(spec)
    antt = [ANTT, "check", "--no-cache", "src"]

    def compile_antt():
        log = subprocess.check_output(antt, cwd=d, stderr=subprocess.STDOUT, text=True)
        if "9 declaration(s) admitted, 0 rejected, 0 with holes" not in log:
            raise ValueError(log)
        print(log.splitlines()[0])

    compile_antt()

    def reject(label, command, needle):
        r = subprocess.run(command, cwd=d, capture_output=True, text=True, check=False)
        output = r.stdout + r.stderr
        if not r.returncode or needle not in output:
            raise ValueError(output)
        print("EXPECTED REJECTION", label, needle)

    # Change each real definition alone, with the witness held fixed.
    # Isolate the Lean definition from its downstream theorems in this control.
    prefix = lean.split("/-- The node")[0]
    marker = "(2 * total + 2) / 3"
    if prefix.count(marker) != 1:
        raise ValueError("Lean source drift")
    module.write_text(prefix.replace(marker, "(2 * total + 1) / 3") + "\nend Simplex\n")
    run(d, *cmd, "-o", "Simplex/Quorum.olean", "Simplex/Quorum.lean")
    (d / "Bad.lean").write_text(
        (d / "Threshold.lean")
        .read_text()
        .split("theorem least")[0]
        .replace("import Contract", "import Simplex.Quorum")
        + "\nend Bridge\n"
    )
    reject("Lean", [*cmd, "Bad.lean"], "rfl")
    module.write_text(lean)
    write_antt(
        spec.split("-- Check the arithmetic")[0].replace("2 * t + 2", "2 * t + 1")
    )
    reject("AnTT", antt, "TypeMismatch: in `source`")
    write_antt(spec)
    compile_lean()
    compile_antt()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--main", action="store_true")
    args = parser.parse_args()
    refs = [TOS]
    if args.main:
        refs.append(
            run(ROOT.parent / "tos", "git", "rev-parse", "origin/main").decode().strip()
        )
    for commit in dict.fromkeys(refs):
        with tempfile.TemporaryDirectory() as d:
            check(Path(d), commit)
