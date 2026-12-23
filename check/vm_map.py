"""Independent dual-kernel mappings for the first TVM contract family."""

import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from bridge import ANTT, LIB
from compare import ROOT, run
from decision_map import render_maps

PIN = "65ea2f5a2ded537cbe88f2ecd98c69b1e022e1bc64011113cdfbb2715f4b0503"
SPEC = [
    "charge",
    "gate",
    "used",
    "status",
    "calc",
    "width",
    "swapSlot",
    "slot",
    "fault",
    "spend",
    "code",
    "operand",
    "enough",
    "tupleCost",
    "tupleWidth",
    "padding",
    "longFault",
    "limb",
    "arithmeticFault",
    "refine",
    "predicate",
    "fitsWidth",
    "sizeFault",
    "shiftFits",
    "distanceFault",
    "takeLeft",
    "sliceEdge",
    "sliceEmpty",
    "sliceCapacity",
    "sliceFault",
    "windowStart",
    "windowEnd",
    "windowFits",
]
PROOFS = {
    "decode": "decode",
    "finish": "finish",
    "calc": "calculate",
    "shape": "shape",
    "slot": "slot",
    "exchange": "exchange",
    "meter": "meter",
    "operand": "operand",
    "room": "room",
    "tuple_meter": "tupleMeter",
    "tuple_width": "tupleWidth",
    "padding": "padding",
    "long_fault": "longFault",
    "limb": "limb",
    "arithmetic_fault": "arithmeticFault",
    "refine": "refine",
    "predicate": "predicate",
    "fits_width": "fitsWidth",
    "size_fault": "sizeFault",
    "shift_fits": "shiftFits",
    "distance_fault": "distanceFault",
    "take_left": "takeLeft",
    "edge": "edge",
    "empty_slice": "emptySlice",
    "slice_capacity": "capacity",
    "slice_fault": "sliceFault",
    "window": "window",
    "window_fits": "windowFits",
}
AUXILIARY = ["magnitude", "widthRange", "shifted"]
EDITS = {
    "decode": ("charge", "10 + n", "11 + n"),
    "operand": ("operand", "1073741824", "1073741823"),
    "fits_width": ("fitsWidth", "cond negative false", "cond negative true"),
    "slice_capacity": ("sliceCapacity", "ltb bits need", "ltb need bits"),
}


def contracts():
    source = (ROOT / "tvm/src/lib.rt").read_text()
    # Other VM families can grow without enrolling unreviewed contracts here.
    prefix, sep, _ = source.partition("pub fn prefix_width(")
    checked = prefix.rsplit("#[total]", 1)[0]
    if not sep or hashlib.sha256(checked.encode()).hexdigest() != PIN:
        raise ValueError("review TVM widths, preconditions and result clauses")
    names = re.findall(r"^pub fn (\w+)\(", checked, re.MULTILINE)
    if names != list(PROOFS):
        raise ValueError("TVM decision inventory")
    return source


def inventory():
    source = contracts()
    entries = re.findall(r"^pub fn (\w+)(.*?)^\{$", source, re.MULTILINE | re.DOTALL)
    if len(entries) != source.count("pub fn ") or len(dict(entries)) != len(entries):
        raise ValueError("missing or duplicate TVM entry")
    for name, body in entries:
        target = "VMMap." + PROOFS[name] if name in PROOFS else "pending"
        print(f"tvm.{name}{' '.join(body.split())} | {target}")


def programs(edit=None):
    contracts()
    specs, sep, _ = (
        (ROOT / "tvm/specs/Lib.antt").read_text().partition("abbrev pub prefixWidth :")
    )
    if not sep:
        raise ValueError("missing TVM specification boundary")
    clean = re.sub(r"--[^\n]*", "", specs)
    if edit:
        _, old, new = EDITS[edit]
        if clean.count(old) != 1:
            raise ValueError("ambiguous TVM control")
        clean = clean.replace(old, new)
    return render_maps("tvm", specs, clean, SPEC)


def execute(d, *cmd):
    return subprocess.run(
        cmd,
        cwd=d,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
        text=True,
    )


def verify(d):
    project = d / "tvm"
    src = project / "src"
    src.mkdir(parents=True)
    (project / "antt-project.json").write_text(
        json.dumps(
            {
                "name": "tvm",
                "mounts": {"std": str(LIB), "native": str(LIB / "native")},
                "native-extensions": ["nat"],
            }
        )
    )
    proofs = (ROOT / "check/bridge/VMDecisions.lean").read_text()
    for edit in [None, *EDITS, None]:
        lean, antt = programs(edit)
        (src / "Lib.antt").write_text(antt)
        (d / "VMMaps.lean").write_text("import Machine\n" + lean + "\n" + proofs)
        a = execute(project, ANTT, "check", "--no-cache", "src")
        b = execute(d, "lean", "-DwarningAsError=true", "VMMaps.lean")
        if edit:
            target = EDITS[edit][0]
            if a.returncode != 1 or f"TypeMismatch: in `map_{target}`" not in a.stdout:
                raise ValueError(a.stdout)
            line = f"'VMMap.{PROOFS[edit]}' depends on axioms:"
            if (
                b.returncode != 1
                or "error: `grind` has failed" not in b.stdout
                or not any(
                    row.startswith(line) and "sorryAx" in row
                    for row in b.stdout.splitlines()
                )
            ):
                raise ValueError(b.stdout)
            print(f"Refuted shared VM {edit} edit in AnTT and Lean")
            continue
        if (
            a.returncode
            or f"{3 * len(SPEC)} declaration(s) admitted, 0 rejected, 0 with holes"
            not in a.stdout
        ):
            raise ValueError(a.stdout)
        audited = re.findall(
            r"^'VMMap\.(\w+)' (?:depends on axioms: \[propext(?:, Classical.choice)?(?:, Quot.sound)?\]|does not depend on any axioms)$",
            b.stdout,
            re.MULTILINE,
        )
        if (
            b.returncode
            or "sorryAx" in b.stdout
            or audited != [*PROOFS.values(), *AUXILIARY]
        ):
            raise ValueError(b.stdout)
        print(b.stdout)
    print("PASS 28 VM decision maps, four shared mutants rejected and restored")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--inventory", action="store_true")
    if parser.parse_args().inventory:
        inventory()
    else:
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            os.environ["LEAN_PATH"] = str(d)
            (d / "Machine.lean").write_bytes(
                (ROOT / "check/vm/Machine.lean").read_bytes()
            )
            log = run(
                d,
                "lean",
                "-DwarningAsError=true",
                "-o",
                "Machine.olean",
                "Machine.lean",
            )
            if b"sorryAx" in log:
                raise ValueError("unproved Machine dependency")
            verify(d)
