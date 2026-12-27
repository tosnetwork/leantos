"""Index public decisions and the conditional evidence for executable drivers."""

import argparse
import csv
import hashlib
import re
import sys
from collections import Counter

import decision_map
import driver_links
import fee_map
import relay_map
import replay_reports
import vm_map
from compare import ROOT

# Every value names the relevant facts in Decisions.lean. A row can use
# several facts and a fact can be shared by more than one decision.
DECISIONS = {
    "validator.vote": "vote",
    "validator.parent": "mapped",
    "validator.recover": "recover",
    "validator.step": "step",
    "restart.action": "restart",
    "recovery.advance": "advance",
    "recovery.transition": "advance emitted",
    "recovery.acknowledge": "ack",
    "recovery.durable_prefix": "durablePrefix",
    "recovery.repair": "repair",
    "recovery.source_stage": "sourceStage",
    "recovery.source_release": "sourceRelease",
    "finality.approve": "approval",
    "handover.admit": "handoff",
    "handover.window": "timing progress",
    "certificates.add": "insertWeight newWeight appendId tallyStep",
    "certificates.enough": "numeric",
    "certificates.bounds": "bounds",
    "pool.fresh": "poolFresh",
    "pool.payment": "poolPayment",
    "pool.route": "poolRoute",
    "pool.cash": "poolCash",
    "pool.apply": "poolApply",
    "cells.descriptor": "cellDescriptor",
    "cells.link": "cellLink",
    "cells.complete": "cellComplete",
    "cells.append_byte": "cellAppend",
    "cells.index_ok": "cellCursor cellIndex",
    "cells.cache_entry": "cellCache",
    "cells.cache_matches": "cellCacheMatches cellMarkedEntry",
    "cells.root_count": "cellRoots",
    "cells.layout": "cellShape",
    "cells.child_byte": "cellChild cellChildren",
    "cells.metadata_slot": "cellMetadataSlot",
    "cells.reverse_slot": "cellReverseSlot",
    "cells.branch_key": "cellBranchKey",
    "cells.chain_cut": "cellChainCut",
    "cells.payload_bits": "cellPayload cellPayloadGuard cellPayloadHeader cellPayloadWire cellPayloadMove cellPayloadGraph",
    "cells.depth_step": "cellDepthStep",
    "cells.stored_tag": "cellTag",
    "transfer.fund": "txLeast txFund",
    "transfer.fine": "txFine txPenalty",
    "transfer.send": "txSend txSendStatus",
    "transfer.back": "txBack txBackStatus",
    "transfer.process": "txBalance txProcess",
    "transfer.book": "txBook",
    "blocks.chain": "link",
    "blocks.charge": "charge",
    "blocks.commit": "commit",
    "elector.first": "order",
    "elector.pick": "pick",
    "elector.share": "share",
    "elector.release": "release",
}
# The other twelve libraries are already pinned by decision_map and vm_map.
EXTRA_PINS = {
    "fees": "a49bd84e8d42d8dee54b383cca51893f11a66e7bdf64c812b6dfe944917882ba",
    "quorum": "3b8e593d981b504ae0eaa2984392a0b480f9485c72502ebae2421c0145ce0907",
}
COLUMNS = (
    "source",
    "function",
    "signature",
    "contract",
    "direct_specs",
    "mapped_antt",
    "lean",
    "domain_and_target",
    "result_or_refusal",
    "check",
    "scope",
)


def declarations(path, text):
    """Accept only the current declaration grammar. Reject ambiguous entries."""
    if (
        len(path.parts) != 3
        or path.parts[1] != "src"
        or path.name not in {"main.rt", "lib.rt"}
    ):
        raise ValueError(f"review Rattle source {path}")
    module = path.parts[0]
    library = path.name == "lib.rt"
    # Restrict source discovery to the declaration style in this tree.
    if (
        library
        and module in EXTRA_PINS
        and hashlib.sha256(text.encode()).hexdigest() != EXTRA_PINS[module]
    ):
        raise ValueError(f"review contract source {path}")
    text = re.sub(r"//[^\n]*", "", text)
    start = r"^([ \t]*)(pub )?fn (\w+)\("
    items = list(re.finditer(start, text, re.MULTILINE))
    if not items or len(items) != len(re.findall(r"\bfn\b", text)) or "/*" in text:
        raise ValueError(f"unrecognized function declaration in {path}")
    for match in items:
        indent, public, name = match.groups()
        if bool(public) != library:
            raise ValueError(f"unexpected visibility {module}.{name}")
        if indent:
            # No nested functions or overloaded methods in the current dialect.
            before = text[: match.start()]
            last = before.rsplit("\n}", 1)[-1]
            impl = re.findall(r"^impl (\w+) \{$", last, re.MULTILINE)
            if library or len(impl) != 1:
                raise ValueError(f"unresolved method {module}.{name}")
            name = impl[0] + "." + name
        rest = text[match.start() :]
        header, sep, _ = rest.partition("\n{" if library else "{")
        if not sep or len(re.findall(r"\bfn\b", header)) != 1:
            raise ValueError(f"unclosed declaration {module}.{name}")
        head, split, clauses = (
            re.split(r"(\b(?:requires|ensures)\b)", header, maxsplit=1)
            if library
            else (header, "", "")
        )
        if library and ("ensures" not in header or "->" not in head):
            raise ValueError(f"missing contract {module}.{name}")
        location = f"{path}:{text.count(chr(10), 0, match.start()) + 1}"
        yield (
            location,
            f"{module}.{name}",
            " ".join(head.split()),
            " ".join((split + clauses).split()),
        )


def inventory(files):
    result = {}
    for path, text in files:
        for row in declarations(path, text):
            _, key, signature, _ = row
            if key in result:
                raise ValueError(
                    f"duplicate or overloaded function {key}: {result[key][2]} / {signature}"
                )
            result[key] = row
    return result


def descriptions(bridge, fees):
    result = {}
    for line in bridge.splitlines():
        if re.match(r"^\| \w+\.\w+ \| ", line):
            key, antt, target, output = line[2:-2].split(" | ")
            if (
                key in result
                or not all((antt, target, output))
                or not line.endswith(" |")
            ):
                raise ValueError(f"duplicate or incomplete mapping {key}")
            result[key] = antt, target, output
    for name in fee_map.TERMS:
        (row,) = [line for line in fees.splitlines() if line.startswith(f"| {name} | ")]
        _, target, antt, output = row[2:-2].split(" | ")
        if not all((target, antt, output)) or not row.endswith(" |"):
            raise ValueError(f"incomplete fee description {name}")
        result[f"fees.{name}"] = antt, target, output
    result["quorum.quorum_threshold"] = (
        "threshold",
        "Simplex.threshold on the unsigned total",
        "least q satisfying 3q ≥ 2t",
    )
    return result


def proof_names(names, paths, namespace):
    expected = Counter(names)
    actual = Counter(
        name
        for path in paths
        for name in re.findall(
            rf"^#print axioms {namespace}\.(\w+)$", path.read_text(), re.MULTILINE
        )
    )
    if expected != actual:
        raise ValueError(
            f"{namespace} proof inventory {expected - actual} / {actual - expected}"
        )


def catalog():
    sources = inventory(
        (p.relative_to(ROOT), p.read_text()) for p in sorted(ROOT.rglob("*.rt"))
    )
    docs = descriptions(
        (ROOT / "BRIDGE.md").read_text(), (ROOT / "FEES.md").read_text()
    )
    bridge = ROOT / "check/bridge"
    proof_names(
        {n for ns in DECISIONS.values() for n in ns.split()},
        [bridge / "Decisions.lean"],
        "DecisionMap",
    )
    proof_names(
        [*vm_map.PROOFS.values(), *vm_map.AUXILIARY], bridge.glob("VM*.lean"), "VMMap"
    )
    proof_names(
        ["source", "least", "exact", "representable", "transport"],
        [bridge / "Threshold.lean"],
        "Bridge",
    )
    proof_names(relay_map.FACTS, [ROOT / "check/extensions/Maps.lean"], "RelayMap")
    relay_map.programs()
    vm_map.programs()
    fee_map.programs(False)
    if set(decision_map.FUNCTIONS) != {k.split(".")[0] for k in DECISIONS}:
        raise ValueError("review decision modules")
    for module in decision_map.FUNCTIONS:
        decision_map.programs(module)
    targets = {
        k: (" ".join("DecisionMap." + name for name in ns.split()), "decision_map.py")
        for k, ns in DECISIONS.items()
    }
    targets.update(
        {f"tvm.{k}": (f"VMMap.{v}", "vm_map.py") for k, v in vm_map.PROOFS.items()}
    )
    targets.update(
        {f"fees.{k}": (f"FeeMap.map_{k}", "round3.py --main") for k in fee_map.TERMS}
    )
    targets["quorum.quorum_threshold"] = (
        "Bridge.source Bridge.least Bridge.exact Bridge.representable Bridge.transport",
        "bridge.py --main",
    )
    targets.update(
        {
            f"relay.{name}": (f"RelayMap.{name}", "extensions/run.py --antt")
            for name in relay_map.FACTS
        }
    )
    public = {k for k, row in sources.items() if row[3]}
    for kind, entries in (("descriptions", docs), ("targets", targets)):
        missing = sorted(public ^ entries.keys())
        if missing:
            raise ValueError(f"review {len(missing)} {kind} including {missing[0]}")
    if len(public) != 359 or len(sources) != 443:
        raise ValueError("review decision and driver counts")
    decision_map.payment_projection()
    proof_names(decision_map.PAYMENT_REPORTS, [bridge / "PaymentDriver.lean"], "Pay")
    decision_map.pool_projection()
    proof_names(decision_map.POOL_REPORTS, [bridge / "PoolDriver.lean"], "PoolDrive")
    if "pool_replay.main" not in sources or "pool_replay.main" in public:
        raise ValueError("review pool driver entry")
    if "payments.main" not in sources or "payments.main" in public:
        raise ValueError("review payment driver entry")
    decision_map.transfer_projection()
    if "transfer_replay.main" not in sources or "transfer_replay.main" in public:
        raise ValueError("review transfer driver entry")
    for ns, names in decision_map.TRANSFER_REPORTS.items():
        proof_names(names, [bridge / (ns + ".lean")], ns)
    decision_map.command_projection()
    commands = decision_map.COMMANDS
    if not commands.keys() <= sources.keys() - public or {
        k.split(".")[0] for k in commands
    } != set(decision_map.COMMAND_PINS):
        raise ValueError("review command sources")
    if {c[0] for c in commands.values()} != set(decision_map.COMMAND_MODULES):
        raise ValueError("review command modules")
    for ns in decision_map.COMMAND_MODULES:
        names = [
            fact for n, facts, _, _ in commands.values() if n == ns for fact in facts
        ]
        proof_names(names, [bridge / (ns + ".lean")], ns)
    for key, (module, digest, _, _) in replay_reports.COMMANDS.items():
        path = ROOT / key.split(".")[0] / "src/main.rt"
        if (
            key not in sources
            or key in public
            or hashlib.sha256(path.read_bytes()).hexdigest() != digest
        ):
            raise ValueError(f"review {key} driver")
        proof_names(
            replay_reports.REPORTS[module], [bridge / (module + ".lean")], module
        )
    linked = (
        {"transfer_replay.main", "pool_replay.main", "payments.main"}
        | commands.keys()
        | replay_reports.COMMANDS.keys()
    )
    projections = driver_links.projections(sources, sources.keys() - public - linked)
    for k, row in sources.items():
        if k == "transfer_replay.main":
            yield (
                *row,
                "",
                "",
                " ".join(
                    ns + "." + name
                    for ns, names in decision_map.TRANSFER_REPORTS.items()
                    for name in names
                ),
                "two accounts, one slot, numeric tariffs and declared steps",
                "register trace, output prefix and network path for checked transfers",
                "python3 check/decision_map.py",
                "conditional driver projection, not a public decision",
            )
            continue
        if k in replay_reports.COMMANDS:
            module, _, domain, output = replay_reports.COMMANDS[k]
            yield (
                *row,
                "",
                "",
                " ".join(module + "." + n for n in replay_reports.REPORTS[module]),
                domain,
                output,
                "python3 check/ci-lean.py",
                "conditional driver projection, not a public decision",
            )
            continue
        if k in commands:
            ns, facts, domain, output = commands[k]
            yield (
                *row,
                "",
                "",
                " ".join(ns + "." + f for f in facts),
                domain,
                output,
                "python3 check/decision_map.py",
                "conditional driver projection, not a public decision",
            )
            continue
        if k == "pool_replay.main":
            yield (
                *row,
                "",
                "",
                " ".join("PoolDrive." + n for n in decision_map.POOL_REPORTS),
                "numeric pool header, event words and supplied validity flags",
                "ordered observations and rejection prefix under spent-list permutation",
                "python3 check/decision_map.py",
                "conditional driver projection, not a public decision",
            )
            continue
        if k == "payments.main":
            yield (
                *row,
                "",
                "",
                " ".join("Pay." + n for n in decision_map.PAYMENT_REPORTS),
                "parsed u128 arguments, empty initial history, per-step bounds",
                "committed phases, account counters, balance and printed prefix",
                "python3 check/decision_map.py",
                "conditional driver projection, not a public decision",
            )
            continue
        if k not in public:
            yield (*row, "", "", *projections[k])
            continue
        antt, domain, output = docs[k]
        direct = set(re.findall(r"specs\.(\w+)", row[3]))
        if direct and not direct.intersection(re.findall(r"\w+", antt)):
            raise ValueError(f"documented expression absent from {k}")
        facts, command = targets[k]
        yield (
            *row,
            " ".join(sorted(direct)),
            antt,
            facts,
            domain,
            output,
            "python3 check/" + command,
            "decision under the documented projection",
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tsv", action="store_true")
    opts = parser.parse_args()
    rows = list(catalog())
    if opts.tsv:
        out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
        out.writerow(COLUMNS)
        out.writerows(rows)
    else:
        print(
            "PASS mapping inventory 359 public decisions 84 driver functions and methods"
        )


if __name__ == "__main__":
    main()
