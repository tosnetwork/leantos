"""Check expression derivations against the actual settlement printer."""

import subprocess

from compare import ROOT, run, source

REVISION = "f7340282d42d2501d664015b536f65c92042161b"


def check_printed(d):
    repo = ROOT.parent / "tos"
    directory = ROOT / "check/printer"
    if (
        source(repo, REVISION, "formal/lean/Transfer/Rules.lean")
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

    compile_module("Settle", source(repo, REVISION, "formal/lean/Transfer/Settle.lean"))
    original = source(repo, REVISION, "formal/lean/Transfer/Printed.lean")
    compile_module("Printed", original)
    for language, suffix in [("cpp", "h"), ("rust", "rs")]:
        result = run(
            d,
            "lean",
            "-DwarningAsError=true",
            "--run",
            directory / "Emit.lean",
            language,
        )
        if result != source(repo, REVISION, "formal/rules/settlement." + suffix):
            raise ValueError(language)
    print("PASS printed settlement files", REVISION, flush=True)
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
