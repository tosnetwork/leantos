"""Link mutable helpers and Stack.run branches to fault, depth and output-slot contracts."""

import hashlib
import json
import re
import subprocess

from bridge import ANTT, LIB
from compare import ROOT
from decision_map import check_driver, render_maps

HERE = ROOT / "check/compound"
PIN = "9b21033a1e4b3a5e68d7335995e1679e7b1e29b166f9cc2a65ca152def9a882a"
METHODS = {
    "tvm_replay.Stack.swap": ("swap", ("swapPost", "narrowedPost")),
    "tvm_replay.Stack.copy": ("copy", ("copyPost",)),
    "tvm_replay.Stack.drop_at": ("drop", ("dropPost",)),
    "tvm_replay.Stack.run": (
        "run",
        (
            "rotatePost",
            "reversePost",
            "replacePost",
            "actionPost",
            "growth",
            "sequencePost",
            "planTotal",
            "planLength",
            "dispatchPost",
        ),
    ),
}
REPORTS = ["identity", *(n for _, names in METHODS.values() for n in names)]
MARKER = "PASS three Stack helpers and run, fifteen AnTT maps, fourteen Lean reports, nine joint mutations"


def fields(prefix):
    prefixes = ("direct", "run") if prefix == "run" else (prefix,)
    return [name + part for name in prefixes for part in ("Fault", "Depth", "Source")]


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
            "prior fault and top-relative tags, depth <= 256, all Stack.run plans",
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


def kernel(temp, antt, target, *, declarations=45, project="stack"):
    (temp / "src").mkdir(exist_ok=True)
    (temp / "antt-project.json").write_text(
        json.dumps(
            {
                "name": project,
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
            and f"{declarations} declaration(s) admitted, 0 rejected, 0 with holes"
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
        ("(eqb a 3) 6", "(eqb a 3) f", "runFault", "actionPost"),
        ("(copyDepth f n i)", "n", "runDepth", "actionPost"),
        ("(swapSource f n i j k)", "k", "runSource", "actionPost"),
        ("(ltb i n) f 2", "(ltb i n) f f", "directFault", "replacePost"),
        (
            "(eqb a 5) (dropDepth f n i) n",
            "(eqb a 5) n n",
            "directDepth",
            "replacePost",
        ),
        ("(k + (j + 1))", "(k + j)", "directSource", "rotatePost"),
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
