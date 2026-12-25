"""Reject only the designated postcondition failure for each source change."""

import re
import shutil
import subprocess
import tempfile
from pathlib import Path

MUTANTS = [
    ("arity", "return 3;", "return 4;", "size"),
    ("width", "k == 4 { 8 }", "k == 5 { 8 }", "outputs"),
    ("immediate", "(y - 1) * 16 + (x - 1)", "(x - 1) * 16 + (y - 1)", "packed"),
    ("price", "{ 25 }", "{ 24 }", "tariff"),
    ("price", "{ 100 }", "{ 99 }", "tariff"),
    ("phase", "{ 26 }", "{ 27 }", "charge"),
    ("advance", "if used > gas { return", "if used >= gas { return", "total_fee"),
    ("advance", "(used, old);", "(used, next);", "first_stop"),
    ("finish", "(0, 4)", "(0, 5)", "steps"),
]


def reject(fn, clause, status, log):
    match = re.search(
        r"^\s*goal (returns[-a-z0-9]*-clause-" + clause + "),", log, re.MULTILINE
    )
    if (
        status != 1
        or f"error: `{fn}` has goals" not in log
        or "found 1 error" not in log
        or not match
    ):
        raise RuntimeError((fn, clause, status, log[-2500:]))
    return match[1]


def main():
    base = Path(__file__).resolve().parents[2]
    subprocess.run(["bash", "check/toolchain.sh"], cwd=base, check=True)
    with tempfile.TemporaryDirectory(dir=base, prefix="leantos_mutant_") as folder:
        dest = Path(folder) / "relay"
        shutil.copytree(base / "relay", dest)
        target = dest / "src/lib.rt"
        initial = target.read_text()
        command = [
            "bazel",
            "build",
            "--jobs=1",
            "--define",
            "checked=off",
            "--color=no",
            f"//{dest.parent.name}/relay:relay",
        ]
        subprocess.run(command, cwd=base, check=True)
        for fn, original, bad, clause in MUTANTS:
            if initial.count(original) != 1:
                raise RuntimeError((fn, original))
            target.write_text(initial.replace(original, bad))
            p = subprocess.run(
                command, cwd=base, capture_output=True, text=True, check=False
            )
            print(
                "Relay mutant rejected",
                fn,
                bad,
                reject(fn, clause, p.returncode, p.stdout + p.stderr),
            )
        target.write_text(initial)
        subprocess.run(command, cwd=base, check=True)

    if len(MUTANTS) != 9:
        raise ValueError("extension pair mutation count")
    print("PASS extension pair mutations 9 rejected and restored")


if __name__ == "__main__":
    main()
