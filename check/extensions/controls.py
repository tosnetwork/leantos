"""Fail closed on inventory drift and on the specific wrong Lean assertions."""

import hashlib
import os
import re
import subprocess

import catalog
from fixtures import CHECK, HERE, need


def check_sources():
    main = (CHECK.parent / "tvm_replay/src/main.rt").read_text()
    lib = (CHECK.parent / "tvm/src/lib.rt").read_text()
    body = main[main.index("fn extension_call(") : main.index("fn checkpoint_call(")]
    functions = lib[
        lib.index("pub fn ext_ml(") : lib.index(
            "\n}", lib.index("pub fn ext_terminal(")
        )
    ]
    need(
        hashlib.sha256(body.encode()).hexdigest()
        == "1658e67afc1e27aa945957dfad51c0e85487e192e5107dbb090adb6f41fe593e",
        "Rattle fixture driver",
    )
    need(
        hashlib.sha256(functions.encode()).hexdigest()
        == "dabfdb20e48fe9f1461e74d816da053d0a8323c7bc3ced8ebf577d6f5dfd566a",
        "Rattle tariffs",
    )
    need(
        hashlib.sha256((HERE / "plans.tsv").read_bytes()).hexdigest()
        == "774acb883ee012d8d82636516ffbdb4a885d7fd0cf051748cc0948c7cf1cfbb3",
        "plan inventory",
    )


def coverage():
    raw = (catalog.VM / "coverage.tsv").read_text()
    registry = catalog.compound.verify_registry((catalog.VM / "ranges.tsv").read_text())
    extension = next(
        x for x in raw.splitlines(keepends=True) if x.startswith("f93100\t")
    )
    cases = [
        (raw.replace(extension, ""), registry, "assigned count"),
        (raw + extension, registry, "duplicate public interval"),
        (
            raw.replace(extension, extension.replace("\t16\t", "\t15\t")),
            registry,
            "extension registry",
        ),
        (raw, registry + [(0xF93100, 0xF93101, 24)], "compound overlap"),
    ]
    for bad, spans, reason in cases:
        try:
            catalog.classify(bad, spans)
        except ValueError as exc:
            need(str(exc) == reason, (reason, str(exc)))
        else:
            raise ValueError("accepted " + reason)
    print("Extension check rejected", len(cases), "inventory changes")


def negative(tmp):
    tests = [
        ("warm", "hits [-1,34] [-1,34]", "1", "2"),
        ("repeat", "cost [-1] [-1]", "224", "299"),
        ("distinct", "cost [-1] [-2]", "299", "224"),
        ("swap", "result [] [] 59", "(14,60,3)", "(14,60,4)"),
        ("second", "result [] [] 60", "(14,94,4)", "(14,94,3)"),
        ("terminal", "result [] [] 98", "(14,99,5)", "(0,99,4)"),
        ("success", "result [] [] 99", "(0,99,4)", "(14,99,5)"),
        ("saved", "relay ([1,2] : List Nat) [3] [4]", "[3,1,2,4]", "[1,2,3,4]"),
        ("shape", "Blocks.hi 0x37", "3", "7"),
    ]
    tests.extend(
        [
            ("last_id", "Bridge.token (-208)", "65744", "65745"),
            ("literal", "Bridge.token 20000", "20000", "85536"),
            (
                "repeat_cost",
                "(Bridge.trace Bridge.blank [65537,65537,65537]).costs",
                "[100,25,25]",
                "[100,100,100]",
            ),
            (
                "rollover",
                "(Bridge.trace Bridge.blank [65537,65744,65537]).count",
                "1",
                "2",
            ),
            ("threshold", "Bridge.phase 34 2 (0,0) [34,25,100]", "(59,2)", "(34,2)"),
            ("sticky", "Bridge.phase 33 4 (34,2) [25]", "(34,2)", "(59,4)"),
            ("bad_slot", "Bridge.pop ([2,3] : List Nat) [2,9,4]", "none", "some [4]"),
            ("short_slot", "Bridge.pop ([2,3] : List Nat) [2]", "none", "some []"),
            (
                "stack",
                "Bridge.executeStack 17 ([1] : List Nat) [2,3] [4,5] [6] [1,2,3,8,9]",
                "some [6,4,5,8,9]",
                "some [6,5,4,8,9]",
            ),
            (
                "arg",
                "Bridge.executeStack 1 ([1] : List Nat) [2,3] [4,5] [6] [1,2,3,8,9]",
                "none",
                "some [6,4,5,8,9]",
            ),
        ]
    )
    filename = "Controls.lean"
    for edit in (False, True, False):
        lines = ["import Bridge", "open Pair"] + [
            f"theorem check_{n} : {term} = {bad if edit else good} := by decide +kernel"
            for n, term, good, bad in tests
        ]
        (tmp / filename).write_text("\n".join(lines) + "\n")
        p = subprocess.run(
            ["lean", "-j1", "-M1536", "-DwarningAsError=true", filename],
            cwd=tmp,
            env={**os.environ, "LEAN_PATH": str(tmp)},
            check=False,
            capture_output=True,
            text=True,
            timeout=90,
        )
        if edit:
            errors = re.findall(
                r"^Controls\.lean:(\d+):\d+: error:", p.stdout, re.MULTILINE
            )
            need(
                p.returncode == 1
                and list(map(int, errors)) == list(range(3, 3 + len(tests)))
                and p.stdout.count("is false") == len(tests),
                p.stdout[:400],
            )
        else:
            need(p.returncode == 0 and not p.stderr, p.stdout[:400])
    print(
        "Extension check rejected",
        len(tests),
        "semantic controls at the expected lines",
    )
