"""Check the external scalar fields used by the byte conversion loops."""

import hashlib
import re
import subprocess
import tempfile
from pathlib import Path

from compare import ROOT
from decision_map import check_driver, render_maps
from stack_contracts import kernel

HERE = ROOT / "check/cells"
PIN = "f004ed8ddbf90c0e0fdffd683bc20839198e4e4b255278fe6d848ec65d4101eb"
FIELDS = ["wordReady", "wordNext", "emitHigh", "emitLow"]
REPORTS = [
    "loadExact",
    "loadRange",
    "loadTail",
    "putExact",
    "appendExact",
    "roundTrip",
    "copyExact",
]
METHODS = {
    "cells_replay.word": (FIELDS[:2], REPORTS[:3]),
    "cells_replay.emit": (FIELDS[2:], REPORTS[3:5]),
}
MARKER = "PASS four byte conversion AnTT maps, seven Lean reports, four joint mutations"


def sources():
    spec = (HERE / "ByteConversion.antt").read_bytes()
    if hashlib.sha256(spec).hexdigest() != PIN:
        raise ValueError("review byte conversion contract")
    proof = (HERE / "ByteConversion.lean").read_text()
    printed = re.findall(r"^#print axioms ByteConversion\.(\w+)$", proof, re.MULTILINE)
    if (
        re.findall(r"^abbrev pub (\w+) :", spec.decode(), re.MULTILINE) != FIELDS
        or re.findall(r"^theorem (\w+) ", proof, re.MULTILINE) != REPORTS
        or printed != REPORTS
        or [x for fields, _ in METHODS.values() for x in fields] != FIELDS
        or [x for _, goals in METHODS.values() for x in goals] != REPORTS[:-2]
    ):
        raise ValueError("review byte conversion fields and reports")
    return spec.decode(), proof


def mapped(key, names):
    fields, goals = METHODS[key]
    # Both round trips depend on the read and write fields.
    read = key == "cells_replay.word"
    return (
        " ".join(fields),
        names + " " + " ".join("ByteConversion." + n for n in goals + REPORTS[-2:]),
        "byte list, natural offset, width 0 through 8"
        if read
        else "byte output, u64 value and width <= 8",
        "big-endian value and tail, missing span modeled as refusal"
        if read
        else "prefix retained, low bytes in big-endian order",
        "python3 check/ci-lean.py --byte-antt",
        "manual loop projection with external AnTT fields and shared round trips",
    )


def audit(temp, with_antt):
    spec, proof = sources()
    controls = [
        ("72057594037927936", "72057594037927937", "wordReady", "loadExact"),
        ("x * 256", "x * 255", "wordNext", "loadExact"),
        ("x / 256", "x / 255", "emitHigh", "putExact"),
        ("x % 256", "x % 255", "emitLow", "putExact"),
    ]
    for old, new, target, goal in [*controls, ("", "", "", "")]:
        if target and spec.count(old) != 1:
            raise ValueError("review byte conversion mutation " + target)
        body = spec.replace(old, new) if target else spec
        terms, antt = render_maps("records", spec, body, FIELDS)
        if with_antt:
            with tempfile.TemporaryDirectory(dir=temp) as path:
                kernel(
                    Path(path),
                    antt,
                    target,
                    declarations=3 * len(FIELDS),
                    project="bytes",
                )
        (temp / "ByteConversion.lean").write_text(
            "import CellWords\n" + terms + "\n" + proof
        )
        proc = subprocess.run(
            ["lean", "-j1", "-M1500", "-DwarningAsError=true", "ByteConversion.lean"],
            cwd=temp,
            capture_output=True,
            text=True,
            timeout=90,
            check=False,
        )
        out = proc.stdout
        if target:
            if (
                proc.returncode != 1
                or not re.search(
                    rf"^'ByteConversion\.{goal}' depends on axioms: .*sorryAx",
                    out,
                    re.MULTILINE,
                )
                or re.search(
                    "timeout|unknown identifier|unexpected token|memory consumption",
                    out,
                )
            ):
                raise ValueError(out + proc.stderr)
        else:
            if proc.returncode or proc.stderr or len(out.splitlines()) != len(REPORTS):
                raise ValueError(out + proc.stderr)
            check_driver(out, "ByteConversion", REPORTS)
            print(out, end="")
    if with_antt:
        print(MARKER)
