"""Check common conditional expressions against both decision models."""

import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from bridge import ANTT, LIB
from compare import ROOT, run, source
from round2 import TOS

# Pin the reviewed widths, preconditions and result clauses, including order.
PINS = {
    "validator": "3cf1a8822db94fb6124a0d3855195e14a0a4f729ff20229d91b7b488cf8ebead",
    "restart": "8d831cddb419c4f4250cf2a0936e3648090801232d249f9f514910941a15fcf8",
    "recovery": "c906a42a738dd1cbce68ffb3f71d73fadef855a57a41bef57e612c42ffcfde0e",
}
FUNCTIONS = {
    "validator": ["pair", "parent", "recover", "normal", "step"],
    "restart": ["action"],
    "recovery": ["next"],
}


def term(text, args, previous):
    """Parse a closed subset. A single tree supplies both renderings."""
    tokens = re.findall(r"[A-Za-z0-9_]+|[^\s]", text)[::-1]
    arity = {"cond": 3, "eqb": 2, "ltb": 2, **previous}

    def parse():
        t = tokens.pop()
        if t == "(":
            expr = parse()
            if tokens[-1] == "+":
                tokens.pop()
                expr = ("+", expr, parse())
            if tokens.pop() != ")":
                raise ValueError(text)
            return expr
        if t in args or t.isdecimal():
            return t
        if t not in arity:
            raise ValueError(t)
        return (t, *(parse() for _ in range(arity[t])))

    tree = parse()
    if tokens:
        raise ValueError(tokens)
    return tree


def render(tree, lean):
    if isinstance(tree, str):
        return tree
    op, *children = tree
    parts = [render(c, lean) for c in children]
    if op == "+":
        return f"({parts[0]} + {parts[1]})"
    if lean:
        if op == "cond":
            return f"(if {parts[0]} then {parts[1]} else {parts[2]})"
        if op in ("eqb", "ltb"):
            cmp = "=" if op == "eqb" else "<"
            return f"({parts[0]} {cmp} {parts[1]})"
        op = "common_" + op
    elif op not in ("cond", "eqb", "ltb"):
        op = "shared_" + op
    return "(" + " ".join([op, *parts]) + ")"


def programs(module, mutant=False):
    impl = (ROOT / module / "src/lib.rt").read_bytes()
    if hashlib.sha256(impl).hexdigest() != PINS[module]:
        raise ValueError(f"review decision contracts for {module}")
    specs = (ROOT / module / "specs/Lib.antt").read_text()
    clean = re.sub(r"--[^\n]*", "", specs)
    decls = clean.split("abbrev pub ")[1:]
    previous = {}
    lean = []
    antt = ["from std.Path use ◌≡◌, refl", specs]
    for decl in decls:
        sig, body = decl.split("\n", 1)
        name, types = sig.split(" : ")
        lhs, rhs = body.split("=", 1)
        fn, *args = lhs.split()
        dom = types.split(" → ")
        if fn != name or dom.pop() != "ℕ" or len(dom) != len(args):
            raise ValueError(decl)
        tree = term(rhs, args, previous)
        previous[name] = len(args)
        if mutant and name == "next":
            tree = term(rhs.replace("done + 1", "done + 2"), args, previous)
        params = " ".join(f"({a} : {t})" for a, t in zip(args, dom, strict=True))
        params_lean = params.replace("ℕ", "Nat")
        lean.append(f"def common_{name} {params_lean} : Nat := {render(tree, True)}")
        xs = " ".join(args)
        antt.extend(
            [
                f"abbrev pub shared_{name} : {types}\nshared_{name} {xs} = {render(tree, False)}",
                f"pub map_{name} : {params} → {name} {xs} ≡ shared_{name} {xs}\nmap_{name} {xs} = refl",
            ]
        )
    if list(previous) != FUNCTIONS[module]:
        raise ValueError(module)
    return "\n".join(lean), "\n\n".join(antt) + "\n"


def check(d, mutant):
    defs = ["import Restart", "import Recovery", "namespace DecisionMap"]
    for module, functions in FUNCTIONS.items():
        le, ant = programs(module, mutant)
        defs.append(le)
        src = d / module / "src"
        src.mkdir(parents=True, exist_ok=True)
        (src / "Lib.antt").write_text(ant)
        (src.parent / "antt-project.json").write_text(
            json.dumps(
                {
                    "name": module,
                    "mounts": {"std": str(LIB), "native": str(LIB / "native")},
                    "native-extensions": ["nat"],
                }
            )
        )
        if mutant and module != "recovery":
            continue
        proc = subprocess.run(
            [ANTT, "check", "--no-cache", "src"],
            cwd=src.parent,
            check=False,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        if mutant:
            if proc.returncode != 1 or "TypeMismatch: in `map_next`" not in proc.stdout:
                raise ValueError(proc.stdout)
        elif (
            proc.returncode
            or f"{3 * len(functions)} declaration(s) admitted, 0 rejected, 0 with holes"
            not in proc.stdout
        ):
            raise ValueError(proc.stdout)
    defs.append((ROOT / "check/bridge/Decisions.lean").read_text())
    (d / "Maps.lean").write_text("\n".join(defs))
    proc = subprocess.run(
        ["lean", "-DwarningAsError=true", "Maps.lean"],
        cwd=d,
        check=False,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if mutant:
        if (
            proc.returncode != 1
            or "error: `grind` has failed" not in proc.stdout
            or "'DecisionMap.advance' depends on axioms: [sorryAx]" not in proc.stdout
        ):
            raise ValueError(proc.stdout)
    elif (
        proc.returncode
        or "sorryAx" in proc.stdout
        or set(
            re.findall(
                r"^'DecisionMap\.(\w+)' (?:depends on axioms: \[propext(?:, Classical.choice)?(?:, Quot.sound)?\]|does not depend on any axioms)$",
                proc.stdout,
                re.MULTILINE,
            )
        )
        != {"vote", "mapped", "recover", "step", "restart", "advance"}
    ):
        raise ValueError(proc.stdout)
    else:
        print(proc.stdout)


def main(d):
    os.environ["LEAN_PATH"] = str(d)
    for mod in [
        "Simplex/Quorum",
        "Simplex/Vote",
        "Simplex/Protocol",
        "Simplex/Journal",
        "Simplex/Release",
        "Guard",
        "Restart",
        "Recovery",
    ]:
        p = d / (mod + ".lean")
        p.parent.mkdir(exist_ok=True)
        if mod.startswith("Simplex/"):
            data = source(ROOT.parent / "tos", TOS, "formal/lean/" + mod + ".lean")
        else:
            rel = {
                "Guard": "validator/Rules",
                "Restart": "restart/Restart",
                "Recovery": "recovery/Recovery",
            }[mod]
            data = (ROOT / "check" / (rel + ".lean")).read_bytes()
        p.write_bytes(data)
        log = run(
            d, "lean", "-DwarningAsError=true", "-o", mod + ".olean", mod + ".lean"
        )
        if b"sorryAx" in log:
            raise ValueError(mod)
    for mutant in [False, True, False]:
        check(d, mutant)
    print("PASS six decision maps, both advance mutants rejected and restored")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        main(Path(temp))
