"""Check expression derivations against the actual settlement printer."""

import subprocess

from compare import ROOT, run, source

REVISION = "f7340282d42d2501d664015b536f65c92042161b"


ATTEMPT = "8498c70b64f95099243a2f862ee83d38ae527be9"


def check_printed(d, revision=REVISION):
    repo = ROOT.parent / "tos"
    directory = ROOT / "check/printer"
    if (
        source(repo, revision, "formal/lean/Transfer/Rules.lean")
        != (d / "Transfer/Rules.lean").read_bytes()
    ):
        raise ValueError("transfer rules differ")

    def compile_module(name, text):
        path = d / "Transfer" / (name + ".lean")
        path.write_bytes(text)
        log = run(
            d, "lean", "-DwarningAsError=true", "-o", path.with_suffix(".olean"), path
        )
        if b"sorryAx" in log:
            raise ValueError(name)

    settle = source(repo, revision, "formal/lean/Transfer/Settle.lean")
    if revision == REVISION:
        compile_module("Settle", settle)
    elif revision == ATTEMPT:
        if (
            settle != (d / "Transfer/Settle.lean").read_bytes()
            or source(repo, revision, "formal/lean/Transfer/Conservation.lean")
            != (d / "Transfer/Conservation.lean").read_bytes()
        ):
            raise ValueError("attempt dependencies changed")
        compile_module(
            "Attempt", source(repo, revision, "formal/lean/Transfer/Attempt.lean")
        )
    else:
        raise ValueError(revision)
    original = source(repo, revision, "formal/lean/Transfer/Printed.lean")
    if revision == ATTEMPT:
        prior = (d / "Transfer/Printed.lean").read_bytes()
        marker = b"/-! ### Printing -/"
        if original[original.index(marker) :] != prior[prior.index(marker) :]:
            raise ValueError("printer implementation changed")
    compile_module("Printed", original)
    names = b"look funds share allowed fine forward first debit verdict left"
    if revision == ATTEMPT:
        names += b" sum too_big too_much answer"
    if (
        run(
            d,
            "lean",
            "-DwarningAsError=true",
            "--run",
            directory / "Emit.lean",
            "names",
        )
        != names + b"\n"
    ):
        raise ValueError("printer rule inventory")
    for language, suffix in [("cpp", "h"), ("rust", "rs")]:
        result = run(
            d,
            "lean",
            "-DwarningAsError=true",
            "--run",
            directory / "Emit.lean",
            language,
        )
        if result != source(repo, revision, "formal/rules/settlement." + suffix):
            raise ValueError(language)
    print("PASS printed settlement files", revision, flush=True)
    if revision == ATTEMPT:
        # The identical printer has already been mutated in the settlement pass.
        return
    for before, after, goal in [
        (b" + {b.show", b" - {b.show", b"Meaning.add"),
        (b" ? {a} : {b}", b" ? {b} : {a}", b"(target Lang.cpp).choose"),
        (b"if {c} ", b"if !({c}) ", b"(target Lang.rust).choose"),
    ]:
        if original.count(before) != 1:
            raise ValueError(before)
        compile_module("Printed", original.replace(before, after))
        trial = subprocess.run(
            ["lean", "-DwarningAsError=true", directory / "Expressions.lean"],
            cwd=d,
            capture_output=True,
            check=False,
        )
        if (
            trial.returncode != 1
            or b"Expressions.lean:" not in trial.stdout
            or b"error:" not in trial.stdout
            or goal not in trial.stdout
            or b"'Expressions.prints' depends on axioms: [" not in trial.stdout
            or b"sorryAx" not in trial.stdout
        ):
            raise ValueError((before, trial.stdout[:500], trial.stderr[:500]))
        print("PASS rejected printer mutation", goal.decode(), flush=True)
    compile_module("Printed", original)


def division_controls(d):
    """Each change must invalidate the named theorem, not just fail to parse."""
    original = (ROOT / "check/printer/Division.lean").read_text()
    path = d / "ChangedDivision.lean"
    for before, after, theorem in [
        (
            "(hl : l ≤ 2^13) (short : f < l * e) :\n    0 < e",
            "(hl : l ≤ 8193) (short : f < l * e) :\n    0 < e",
            "generator",
        ),
        ("f - got * e < e", "f - got * e ≤ e", "exactShare"),
        ("dividend = f ∧ divisor = e", "dividend = f ∨ divisor = e", "substitute"),
        ("[p.firstFrac, fee]", "[p.firstFrac, value]", "trial"),
    ]:
        if original.count(before) != 1:
            raise ValueError(before)
        path.write_text(original.replace(before, after))
        trial = subprocess.run(
            ["lean", "-DwarningAsError=true", path],
            cwd=d,
            capture_output=True,
            text=True,
            check=False,
        )
        if (
            trial.returncode != 1
            or "ChangedDivision.lean:" not in trial.stdout
            or "error:" not in trial.stdout
            or not any(
                line.startswith(f"'Division.{theorem}' depends on axioms: [")
                and "sorryAx" in line
                for line in trial.stdout.splitlines()
            )
        ):
            raise ValueError((before, trial.stdout[:500], trial.stderr[:500]))
        print("PASS rejected division mutation", theorem, flush=True)


def layout_controls(d):
    """Each mutation must break its universal proof and a concrete evaluation."""
    original = (ROOT / "check/printer/Layouts.lean").read_text()
    path = d / "ChangedLayouts.lean"
    for before, after, theorem in [
        ("x.depth] = 1", "x.depth] = 0", "single"),
        ("sum.apply [x.bits, root]", "sum.apply [x.bits, 0]", "single"),
        ("| none => run i xs", "| none => none", "whole"),
        (
            "| none => run i xs",
            "| none => run {i with b := {i.b with fines := i.b.fines + 1}} xs",
            "whole",
        ),
        ("finished i.b i.ignore e", "finished i.b false e", "whole"),
    ]:
        if original.count(before) != 1:
            raise ValueError(before)
        path.write_text(original.replace(before, after))
        trial = subprocess.run(
            ["lean", "-DwarningAsError=true", path],
            cwd=d,
            capture_output=True,
            text=True,
            check=False,
        )
        if (
            trial.returncode != 1
            or "ChangedLayouts.lean:" not in trial.stdout
            or "error: Tactic `decide` proved that the proposition" not in trial.stdout
            or "is false" not in trial.stdout
            or not all(
                any(
                    line.startswith(f"'Layouts.{name}' depends on axioms: [")
                    and "sorryAx" in line
                    for line in trial.stdout.splitlines()
                )
                for name in (theorem, "witnesses")
            )
        ):
            raise ValueError((before, trial.stdout[:500], trial.stderr[:500]))
        print("PASS rejected layout mutation", after, flush=True)
