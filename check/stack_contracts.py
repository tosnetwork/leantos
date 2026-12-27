"""Link mutable helpers and selected Stack.run branches to fault, depth and output-slot contracts."""

import hashlib
import json
import re
import subprocess

from bridge import ANTT, LIB
from compare import ROOT
from decision_map import check_driver, render_maps

HERE = ROOT / "check/compound"
PIN = "cddfbc4dd70d6dfc23fd700383736844aea3fa5db4117e0c9c94679d660b962b"
METHODS = {
    "tvm_replay.Stack.swap": ("swap", ("swapPost", "narrowedPost")),
    "tvm_replay.Stack.copy": ("copy", ("copyPost",)),
    "tvm_replay.Stack.drop_at": ("drop", ("dropPost",)),
    "tvm_replay.Stack.run": (
        "run",
        ("actionPost", "growth", "sequencePost", "planLength", "dispatchPost"),
    ),
}
REPORTS = ["identity", *(n for _, names in METHODS.values() for n in names)]
MARKER = "PASS three Stack helpers and partial run, twelve AnTT maps, ten Lean reports, six joint mutations"


def fields(prefix):
    return [prefix + part for part in ("Fault", "Depth", "Source")]


def sources():
    spec = (HERE / "StackMethods.antt").read_bytes()
    if hashlib.sha256(spec).hexdigest() != PIN:
        raise ValueError("review Stack method contracts")
    if re.findall(r"^abbrev pub (\w+) :", spec.decode(), re.MULTILINE) != [
        n for prefix, _ in METHODS.values() for n in fields(prefix)
    ]:
        raise ValueError("review Stack method fields")
    if REPORTS != ["identity", *(n for _, names in METHODS.values() for n in names)]:
        raise ValueError("review Stack method assignment")
    proof = (HERE / "StackMethods.lean").read_text()
    reports = re.findall(r"^#print axioms StackMethods\.(\w+)$", proof, re.MULTILINE)
    declared = re.findall(r"^theorem (\w+) ", proof, re.MULTILINE)
    if sorted(reports) != sorted(REPORTS) or declared != reports:
        raise ValueError("review Stack method reports")
    return spec.decode(), proof


def mapped(key, original):
    prefix, names = METHODS[key]
    if prefix == "run":
        return (
            " ".join(fields(prefix)),
            original + " " + " ".join("StackMethods." + n for n in names),
            "prior fault and top-relative tags, depth <= 256, Stack.run except 0x55/57/5e",
            "folded fault, depth and original slot for each valid output before metering",
            "python3 -IB check/compound/run.py --antt",
            "manual dispatch projection with external AnTT postconditions per call",
        )
    limit = ", input depth at most 65536 for u16 exchange" if prefix == "swap" else ""
    return (
        " ".join(fields(prefix)),
        original + " " + " ".join("StackMethods." + n for n in names),
        "top-relative slots, prior fault and natural indices" + limit,
        "fault, depth and original slot at every valid output index",
        "python3 -IB check/compound/run.py --antt",
        "manual helper projection with external AnTT postconditions",
    )


def kernel(temp, antt, target):
    (temp / "src").mkdir(exist_ok=True)
    (temp / "antt-project.json").write_text(
        json.dumps(
            {
                "name": "stack",
                "mounts": {"std": str(LIB), "native": str(LIB / "native")},
                "native-extensions": ["nat"],
            }
        )
    )
    (temp / "src/Lib.antt").write_text(antt)
    proc = subprocess.run(
        [ANTT, "check", "--no-cache", "src"],
        cwd=temp,
        capture_output=True,
        text=True,
        check=False,
        timeout=90,
    )
    if target:
        ok = (
            proc.returncode == 1
            and f"TypeMismatch: in `map_{target}`" in proc.stdout + proc.stderr
        )
    else:
        ok = (
            proc.returncode == 0
            and "36 declaration(s) admitted, 0 rejected, 0 with holes"
            in proc.stdout + proc.stderr
        )
    if not ok:
        raise ValueError(proc.stdout + proc.stderr)


def audit(temp, lean, with_antt):
    spec, proof = sources()
    expected = [name for prefix, _ in METHODS.values() for name in fields(prefix)]
    edits = [
        ("(ltb j n) 0 2", "(ltb j n) 0 0", "swapFault", "swapPost"),
        ("(n + 1)", "(n + 2)", "copyDepth", "copyPost"),
        ("(k + 1)", "(k + 2)", "dropSource", "dropPost"),
        ("(dropFault f n i) 6", "(dropFault f n i) f", "runFault", "actionPost"),
        ("(copyDepth f n i)", "n", "runDepth", "actionPost"),
        ("(swapSource f n i j k)", "k", "runSource", "actionPost"),
    ]
    for old, new, target, goal in [*edits, ("", "", "", "")]:
        if target and spec.count(old) != 1:
            raise ValueError("review Stack method control " + target)
        # Mutate only the parsed side, holding the original AnTT definition fixed.
        body = spec.replace(old, new) if target else spec
        terms, antt = render_maps("records", spec, body, expected)
        if with_antt:
            kernel(temp, antt, target)
        (temp / "StackMethods.lean").write_text(
            "import Mutable\n" + terms + "\n" + proof
        )
        proc = lean(temp, "StackMethods.lean")
        out = proc.stdout.decode()
        if target:
            if (
                proc.returncode != 1
                or "error" not in out
                or not re.search(
                    rf"^'StackMethods\.{goal}' depends on axioms: .*sorryAx",
                    out,
                    re.MULTILINE,
                )
            ):
                raise ValueError(out + proc.stderr.decode())
        else:
            if (
                proc.returncode
                or proc.stderr
                or "sorryAx" in out
                or len(out.splitlines()) != len(REPORTS)
            ):
                raise ValueError(out + proc.stderr.decode())
            check_driver(out, "StackMethods", REPORTS)
            print(out, end="")
    if with_antt:
        print(MARKER)
