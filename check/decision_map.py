"""Check common conditional expressions against both decision models."""

import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from bridge import ANTT, LIB, witness
from compare import ROOT, run, source
from round2 import TOS

# Pin the reviewed widths, preconditions and result clauses, including order.
PINS = {
    "transfer": "dad3076edfdea69aa6236a540c7a1d92045c4ceeea35303715a9ff89699e8136",
    "cells": "62bcf2d64cad8a436fa3b22ca006817d9bf737e01deb2c2a676307e175252539",
    "pool": "34d6101c2e7fbf6a55126e5f20eb8041af7a7846bef357f2f9bf888af73ac8c2",
    "certificates": "7c71f489a7bfb6e8901d1c1eb72a9d156c73bee67e92905c43ed6f2ebf6baf43",
    "finality": "efcc6bce058e4175391e6fdaab1664e44670ab5943417169540eb160b830c63e",
    "handover": "8da869fe1d5c35a42db6d47baff28bafbab285099379f8f39df8a6a23c92f203",
    "elector": "c07ccdcc329f645adb79ff6e8f0ef33c405653a1a61c56db47236b34cc2ab752",
    "blocks": "90c8947e136655cc9b4e53ec559229c71e9f60a748f523501ac5f3dc6b368f2e",
    "validator": "3cf1a8822db94fb6124a0d3855195e14a0a4f729ff20229d91b7b488cf8ebead",
    "restart": "8d831cddb419c4f4250cf2a0936e3648090801232d249f9f514910941a15fcf8",
    "recovery": "c07fa23fa6ed1500ab205229fdb6fb9df3a878849d7681c7d2435fbbb4f6f0af",
}
FUNCTIONS = {
    "transfer": [
        "least",
        "rent",
        "fine",
        "needed",
        "action",
        "back",
        "protected",
        "admit",
        "effect",
        "penalty",
        "fees",
        "collected",
    ],
    "cells": [
        "flags",
        "link",
        "complete",
        "indexOk",
        "cached",
        "cacheMatches",
        "rootCount",
        "shape",
        "agrees",
        "rootTag",
        "reverseSlot",
        "chainCut",
        "depthStep",
        "payloadBits",
        "lengthByte",
        "appendByte",
        "metadataSlot",
        "branchKey",
    ],
    "pool": [
        "route",
        "delta",
        "leaves",
        "spend",
        "reserve",
        "fresh",
        "shape",
        "allowed",
        "movePayment",
    ],
    "certificates": ["admit", "enough", "q", "safe"],
    "finality": ["approve"],
    "handover": ["admit", "window"],
    "elector": ["first", "pick", "release", "share"],
    "blocks": ["chain", "commit", "charge"],
    "validator": ["pair", "parent", "recover", "normal", "step"],
    "restart": ["action"],
    "recovery": [
        "next",
        "emit",
        "ack",
        "durablePrefix",
        "repair",
        "sourceStage",
        "sourceRelease",
    ],
}


def term(text, args, previous):
    """Parse a closed subset. A single tree supplies both renderings."""
    tokens = re.findall(r"[A-Za-z0-9_]+|[^\s]", text)[::-1]
    arity = {"cond": 3, "eqb": 2, "ltb": 2, **previous}

    def parse():
        t = tokens.pop()
        if t == "(":
            expr = parse()

            def product(x):
                while tokens[-1] in ("*", "/", "%"):
                    x = (tokens.pop(), x, parse())
                return x

            expr = product(expr)
            while tokens[-1] in ("+", "-"):
                expr = (tokens.pop(), expr, product(parse()))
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
    if op in ("+", "-", "*", "/", "%"):
        return f"({parts[0]} {op} {parts[1]})"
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


def programs(module, mutant=None):
    impl = (ROOT / module / "src/lib.rt").read_bytes()
    if hashlib.sha256(impl).hexdigest() != PINS[module]:
        raise ValueError(f"review decision contracts for {module}")
    specs = (ROOT / module / "specs/Lib.antt").read_text()
    # Direct arithmetic clauses use no separate AnTT definition.
    direct = {
        "blocks": [("charge", "sum", "result", "total fee")],
        "elector": [("share", "ratio", "result", "value part total")],
        "cells": [
            ("lengthByte", "length", "result.1", "bits"),
            ("appendByte", "encoded", "result", "high byte"),
            ("metadataSlot", "slot", "result", "index"),
            ("branchKey", "packed", "result", "label first tail"),
        ],
    }
    direct["transfer"] = [
        ("fees", "fees", "result.0", "cost paid gas charge"),
        ("collected", "collected", "result.1", "pool arrived subtotal"),
    ]
    if module in direct and module not in ("transfer", "cells"):
        specs = specs.replace(
            "from Prim.Native.Nat use ℕ", "from Prim.Native.Nat use ℕ, ◌*◌, ◌/◌"
        )
    for name, clause, result, args in direct.get(module, []):
        (rhs,) = re.findall(
            rf"^    ensures {clause} \{{ {re.escape(result)} ≡ (.+) \}}$",
            impl.decode(),
            re.MULTILINE,
        )
        if name == "collected":
            rhs = rhs.replace("result.0", "subtotal")
        domain = "ℕ → " * len(args.split()) + "ℕ"
        specs += f"\nabbrev pub {name} : {domain}\n{name} {args} = ({rhs})\n"
    clean = re.sub(r"--[^\n]*", "", specs)
    if module == "certificates":
        # The two additional AnTT theorems are checked in their original
        # file. Only the preceding definitions feed the term parser.
        clean = clean.split("pub intersection :", 1)[0]
    if module == "pool":
        # Keep reconcile in the AnTT file, parse just the definitions.
        clean = re.sub(
            r"pub reconcile :.*?(?=abbrev pub shape )", "", clean, flags=re.DOTALL
        )
        specs = specs.replace("from std.Path use ◌≡◌\n", "")
    if module == "transfer":
        clean = re.sub(
            r"pub (compose|ledger) :.*?(?=abbrev pub )", "", clean, flags=re.DOTALL
        )
        specs = specs.replace("from std.Path use ◌≡◌\n", "")
    return render_maps(module, specs, clean, FUNCTIONS[module], mutant)


def render_maps(module, specs, clean, expected, mutant=None):
    """Render each parsed body for Lean and pair it with its original AnTT body."""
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
        boolean = (module == "transfer" and name == "protected") or (
            module == "tvm" and dom[-1] == "Bool"
        )
        if (
            fn != name
            or dom.pop() != ("Bool" if boolean else "ℕ")
            or len(dom) != len(args)
        ):
            raise ValueError(decl)
        tree = term(
            "(" + rhs + ")",
            [*args, "true", "false"] if module == "tvm" else args,
            previous,
        )
        previous[name] = len(args)
        if mutant == "payload" and name == "payloadBits":
            tree = term(rhs.replace("1024", "1023"), args, previous)
        if mutant == "cache" and name == "cacheMatches":
            tree = term(rhs.replace("eqb (cached", "ltb (cached"), args, previous)
        if mutant == "cells" and name == "link":
            tree = term(rhs.replace("ltb i j", "ltb j i"), args, previous)
        if mutant == "pool" and name == "reserve":
            tree = term(rhs.replace("r - 1", "r + 1"), args, previous)
        if mutant == "recovery" and name == "next":
            tree = term(rhs.replace("done + 1", "done + 2"), args, previous)
        params = " ".join(f"({a} : {t})" for a, t in zip(args, dom, strict=True))
        params_lean = params.replace("ℕ", "Nat")
        expr = render(tree, True)
        if boolean and module != "tvm":
            expr = f"decide {expr}"
        out = "Bool" if boolean else "Nat"
        lean.append(f"def common_{name} {params_lean} : {out} := {expr}")
        xs = " ".join(args)
        antt.extend(
            [
                f"abbrev pub shared_{name} : {types}\nshared_{name} {xs} = {render(tree, False)}",
                f"pub map_{name} : {params} → {name} {xs} ≡ shared_{name} {xs}\nmap_{name} {xs} = refl",
            ]
        )
    if list(previous) != expected:
        raise ValueError(module)
    if module == "tvm":
        lean = [re.sub(r"\b(given|have)\b", r"«\1»", line) for line in lean]
    if module == "certificates":
        # Handover already exports a distinct admit function.
        lean = [line.replace("common_admit ", "common_admitId ") for line in lean]
    if module == "transfer":
        lean = [
            re.sub(
                r"\bprotected\b", "«protected»", line.replace("common_", "transfer_")
            )
            for line in lean
        ]
    if module == "cells":
        lean = [
            re.sub(r"\bend\b", "«end»", line.replace("common_", "cell_"))
            for line in lean
        ]
    return re.sub(r"\bat\b", "«at»", "\n".join(lean)), "\n\n".join(antt) + "\n"


PAYMENT_REPORTS = (
    "splitPost",
    "edgeBound",
    "newSpent",
    "keepClean",
    "eligibleEq",
    "calcEq",
    "last",
    "phaseEq",
    "simulation",
    "sequence",
    "terminalReplay",
    "resume",
    "bothHalves",
    "bounds",
    "row",
    "one",
    "stream",
    "beginState",
    "complete",
    "reject",
    "short",
    "stop",
    "exactGuard",
)
PAYMENT_SOURCE = "6c920e435b35f78465843846dda29612f82a520ae754105b028623188f7a4c03"


def payment_projection():
    src = ROOT / "payments/src/main.rt"
    if hashlib.sha256(src.read_bytes()).hexdigest() != PAYMENT_SOURCE:
        raise ValueError("review payment driver projection")
    return (ROOT / "check/bridge/PaymentDriver.lean").read_text()


POOL_REPORTS = (
    "gateEq",
    "scan",
    "permit",
    "ledger",
    "one",
    "sameGuard",
    "budget",
    "printed",
    "readShort",
    "stream",
    "path",
    "cursor",
    "refused",
    "width",
    "indexedEq",
    "complete",
)
POOL_DRIVER_SOURCE = "21cd16a1153ccab899855dac65da9663434150c7bec4935224ea40acb3f92d43"


def pool_projection():
    src = ROOT / "pool_replay/src/main.rt"
    if hashlib.sha256(src.read_bytes()).hexdigest() != POOL_DRIVER_SOURCE:
        raise ValueError("review pool driver projection")
    return (ROOT / "check/bridge/PoolDriver.lean").read_text()


def check_payments(output):
    check_driver(output, "Pay", PAYMENT_REPORTS)


def check_driver(output, namespace, expected):
    reports = re.findall(
        rf"^'{namespace}\.(\w+)' (?:depends on axioms: \[propext(?:, Classical.choice)?(?:, Quot.sound)?\]|does not depend on any axioms)$",
        output,
        re.MULTILINE,
    )
    if sorted(reports) != sorted(expected):
        raise ValueError(f"unexpected {namespace} proof inventory: " + str(reports))


RECORDS = [
    "thresholdResult",
    "certResult",
    "reportBounds",
    "certifiedOld",
    "certifiedLive",
    "transfer",
    "progress",
    "roll",
    "highest",
    "faultFlags",
    "globalSlot",
]
COMMAND_PINS = {
    "restart_replay": "7b3ed50e3295b320e1bddd8101a14d1e0097eaec1c95581e09a04b89ed3b4001",
    "driver": "428f000bb9ae2c5f2ac13ee6604943f390e30e807bfc49b68756e44f35bf7a2b",
    "certificates_replay": "6cc205e22dfb5008c1e621663f17a9383eca2c443ac3a19a04d81729e372844b",
    "handover_replay": "a4bffcb6e39c244889a52c0f9a29353c197dd1fffb6016391446b7f2b1b8cae9",
    "replay": "9fed3b71b80dbad76a5375b69bacad103d80dd427efe249aa23de302a0939bdd",
    "recovery_replay": "7a44af660c5ad37ee7ef300b66884e43e7077f3e803cb1b60909e202027315a3",
}
COMMAND_MODULES = ("CommitteeDriver", "VoteDriver", "RestartDriver")
COMMANDS = {
    "restart_replay.main": (
        "RestartDriver",
        [
            "actualSource",
            "primitive",
            "fields",
            "repeated",
            "complete",
            "exactKeys",
            "stdout",
            "observed",
        ],
        "fixed phase and conflict loops, no inputs read",
        "18 ordered restart decisions",
    ),
    "driver.main": (
        "CommitteeDriver",
        ["quorum", "thresholdCommand", "anttThreshold"],
        "unsigned 64-bit decimal arguments",
        "total and threshold",
    ),
    "certificates_replay.main": (
        "CommitteeDriver",
        [
            "reached",
            "admitted",
            "bounded",
            "stream",
            "result",
            "representable",
            "certCommand",
            "anttBounds",
            "anttCheck",
            "lookupWeight",
            "reversePrior",
        ],
        "positive capped total, weights and indices or margins",
        "certificate code or fault and delay bits",
    ),
    "handover_replay.main": (
        "CommitteeDriver",
        ["handover", "fits", "epochCommand", "anttHandover"],
        "ten unsigned 32-bit fields, two fixed committees",
        "key and four status fields",
    ),
    "replay.votes": (
        "VoteDriver",
        [
            "classify",
            "scanAll",
            "scanMap",
            "bound",
            "enoughDigits",
            "fitDigits",
            "voteCommand",
        ],
        "unsigned 32-bit trace, vote digits 1 through 7",
        "ternary verdict accumulation",
    ),
    "replay.main": (
        "VoteDriver",
        [
            "interval",
            "coverBound",
            "parentCommand",
            "faults",
            "decision",
            "replayCommand",
        ],
        "opaque key, unsigned mode and arguments",
        "vote, parent, stage or fault result",
    ),
    "recovery_replay.main": (
        "VoteDriver",
        [
            "transition",
            "cursorBound",
            "archive",
            "stages",
            "stageBound",
            "start",
            "startBound",
            "acknowledged",
            "recoveryCommand",
        ],
        "cursor, archive, queue, delivery or startup arguments",
        "state transitions and printed prefix",
    ),
}


def command_projection():
    pinned = {}
    for name, digest in COMMAND_PINS.items():
        src = ROOT / name / "src/main.rt"
        data = src.read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError("review command projection: " + name)
        pinned[name] = data
    source_text = json.dumps(pinned["restart_replay"].decode("ascii"))
    return ["def RestartDriver.source : String := " + source_text] + [
        (ROOT / "check/bridge" / (n + ".lean")).read_text() for n in COMMAND_MODULES
    ]


def check_commands(output):
    for ns in COMMAND_MODULES:
        expected = [
            fact for n, names, _, _ in COMMANDS.values() if n == ns for fact in names
        ]
        if not expected:
            raise ValueError("empty command inventory")
        check_driver(output, ns, expected)


TRANSFER_PINS = {
    "transfer_replay/src/main.rt": "a178fedaba805911e0760e0f678ec2bf6525c18e1dd8f62068516f5748e20f6b",
    "fees/src/lib.rt": "a49bd84e8d42d8dee54b383cca51893f11a66e7bdf64c812b6dfe944917882ba",
}
TRANSFER_REPORTS = {
    "TransferPath": [
        "both",
        "network",
        "accepted",
        "path",
        "conserved",
        "retry",
        "slot",
        "forward",
        "back",
        "wiring",
        "status",
        "destination",
        "routing",
        "deliver",
        "settled",
        "forwardBound",
        "flags",
        "guard",
        "bookBound",
        "refused",
        "printed",
        "one",
        "reachable",
        "stream",
        "parse",
        "complete",
        "stop",
        "noSlot",
        "short",
        "settledPath",
        "resume",
        "bookGuard",
        "reject",
        "invariant",
        "start",
        "available",
        "transfer",
        "value",
    ],
    "TransferOutcome": [
        "lowerMin",
        "fine",
        "sendAll",
        "backAll",
        "book",
        "baseEq",
        "funding",
        "process",
        "zero",
        "refused",
        "accepted",
        "conserved",
    ],
    "TransferDriver": [
        "values",
        "before",
        "arguments",
        "encoding",
        "call",
        "storeEq",
        "step",
        "line",
        "path",
        "collected",
        "aligned",
        "initialPath",
        "words",
        "driver",
        "commandPath",
    ],
}


def transfer_projection():
    for name, digest in TRANSFER_PINS.items():
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError("review transfer projection: " + name)
    return [
        (ROOT / "check/bridge" / (name + ".lean")).read_text()
        for name in TRANSFER_REPORTS
    ]


def check_transfer(output):
    for ns, names in TRANSFER_REPORTS.items():
        check_driver(output, ns, names)


def check(d, mutant):
    defs = [
        "import Transfer.Conservation",
        "import Cells",
        "import Pool",
        "import Restart",
        "import Recovery",
        "import Elector",
        "import Block",
        "import Handover",
        "import Simplex.Trace",
        "namespace DecisionMap",
    ]
    modules = dict(FUNCTIONS)
    if not mutant:
        modules["records"] = RECORDS
    for module, functions in modules.items():
        if module == "records":
            terms = (ROOT / "check/bridge/ConsensusRecords.antt").read_text()
            le, ant = render_maps(module, terms, terms, RECORDS)
            defs.append("def algorithm (t : Nat) := " + witness())
        else:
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
        if mutant and module != ("cells" if mutant in ("cache", "payload") else mutant):
            continue
        proc = subprocess.run(
            [ANTT, "check", "--no-cache", "src"],
            cwd=src.parent,
            check=False,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        extra = {"pool": 1, "certificates": 2, "transfer": 2}.get(module, 0)
        if mutant:
            target = {
                "cache": "cacheMatches",
                "payload": "payloadBits",
                "cells": "link",
                "pool": "reserve",
                "recovery": "next",
            }[mutant]
            if (
                proc.returncode != 1
                or f"TypeMismatch: in `map_{target}`" not in proc.stdout
            ):
                raise ValueError(proc.stdout)
        elif (
            proc.returncode
            or f"{3 * len(functions) + extra} declaration(s) admitted, 0 rejected, 0 with holes"
            not in proc.stdout
        ):
            raise ValueError(proc.stdout)
    defs.append((ROOT / "check/bridge/Decisions.lean").read_text())
    if not mutant:
        defs.extend(transfer_projection())
        defs.append(payment_projection())
        defs.append(pool_projection())
        defs.extend(command_projection())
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
        expected = {
            "payload": "'DecisionMap.cellPayload' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]",
            "cache": "'DecisionMap.cellCacheMatches' depends on axioms: [propext, sorryAx]",
            "cells": "'DecisionMap.cellLink' depends on axioms: [propext, sorryAx]",
            "pool": "'DecisionMap.poolApply' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]",
            "recovery": "'DecisionMap.advance' depends on axioms: [sorryAx]",
        }[mutant]
        if (
            proc.returncode != 1
            or "error: `grind` has failed" not in proc.stdout
            or expected not in proc.stdout.splitlines()
        ):
            raise ValueError(proc.stdout)
        print(f"Refuted shared {mutant} edit in AnTT and Lean")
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
        != {
            "cellDescriptor",
            "cellLink",
            "cellComplete",
            "cellAppend",
            "cellCursor",
            "txLeast",
            "txFund",
            "txFine",
            "txPenalty",
            "txSend",
            "txBack",
            "txBook",
            "txSendStatus",
            "txBackStatus",
            "txBalance",
            "txProcess",
            "cellIndex",
            "cellCache",
            "cellCacheMatches",
            "cellMarkedEntry",
            "cellMetadataSlot",
            "cellBranchKey",
            "cellChainCut",
            "cellDepthStep",
            "cellPayload",
            "cellPayloadGuard",
            "cellPayloadHeader",
            "cellPayloadWire",
            "cellPayloadMove",
            "cellPayloadGraph",
            "cellReverseSlot",
            "cellRoots",
            "cellShape",
            "cellChild",
            "cellChildren",
            "cellTag",
            "poolFresh",
            "poolPayment",
            "poolCash",
            "poolApply",
            "poolRoute",
            "vote",
            "mapped",
            "recover",
            "step",
            "restart",
            "advance",
            "emitted",
            "ack",
            "durablePrefix",
            "repair",
            "sourceStage",
            "sourceRelease",
            "approval",
            "insertWeight",
            "newWeight",
            "appendId",
            "numeric",
            "bounds",
            "tallyStep",
            "handoff",
            "timing",
            "progress",
            "order",
            "pick",
            "share",
            "release",
            "link",
            "charge",
            "commit",
        }
    ):
        raise ValueError(proc.stdout)
    else:
        check_transfer(proc.stdout)
        check_payments(proc.stdout)
        check_driver(proc.stdout, "PoolDrive", POOL_REPORTS)
        check_commands(proc.stdout)
        print(proc.stdout)


def main(d):
    os.environ["LEAN_PATH"] = str(d)
    for mod in [
        "Transfer/Rules",
        "Transfer/Conservation",
        "Cells",
        "Pool",
        "Simplex/Quorum",
        "Simplex/Vote",
        "Simplex/Protocol",
        "Simplex/Journal",
        "Simplex/Release",
        "Simplex/Trace",
        "Simplex/Witness",
        "Cert",
        "Finality",
        "Handover",
        "Block",
        "Elector",
        "Guard",
        "Restart",
        "Recovery",
    ]:
        p = d / (mod + ".lean")
        p.parent.mkdir(exist_ok=True)
        if mod.startswith(("Simplex/", "Transfer/")):
            data = source(ROOT.parent / "tos", TOS, "formal/lean/" + mod + ".lean")
        else:
            rel = {
                "Cells": "cells/Cells",
                "Pool": "pool/Pool",
                "Guard": "validator/Rules",
                "Cert": "certificates/Rules",
                "Finality": "finality/Finality",
                "Handover": "handover/Handover",
                "Block": "block/Block",
                "Elector": "elector/Elector",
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
    for mutant in [None, "recovery", "pool", "cells", "cache", "payload", None]:
        check(d, mutant)
    print(
        "PASS fifty-three decision maps, advance, reserve, link, cache and payload mutants rejected and restored"
    )


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        main(Path(temp))
