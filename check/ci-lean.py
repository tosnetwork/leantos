"""Recheck Lean modules without needing the private native replay corpus."""

import argparse
import os
import re
import tempfile
from pathlib import Path

import block_intake
import byte_contracts
import page_rows
import recovery_partial
import replay_reports
import vm_catalog
from compare import ROOT, run, source
from printed import ATTEMPT, check_printed, division_controls, layout_controls
from round2 import TOS

EXPECTED = {
    "bounce/Bounce": 6,
    "bounce/Steps": 7,
    "bounce/Accumulate": 12,
    "bounce/Read": 5,
    "bounce/Shared": 9,
    "bounce/Chain": 8,
    "bounce/Owner": 5,
    "bounce/Reshare": 3,
    "Contract": 3,
    "bridge/RecordSpan": 12,
    "validator/Rules": 6,
    "Fees": 8,
    "bridge/UnsignedWord": 7,
    "bridge/FeeCommand": 18,
    "transfer/Accounting": 6,
    "pool/Pool": 15,
    "certificates/Rules": 7,
    "finality/Finality": 6,
    "finality/Ballot": 31,
    "block/Block": 5,
    "block/BlockCommand": 34,
    "block/Intake": 33,
    "block/BurnFlow": 16,
    "block/Blackhole": 9,
    "block/BurnSource": 9,
    "block/BurnSettlement": 6,
    "block/BurnAccounts": 9,
    "block/BurnLinks": 7,
    "block/BurnTransactions": 7,
    "block/Transit": 10,
    "block/ReturnPhase": 15,
    "block/SelfRoute": 8,
    "block/Retry": 4,
    "block/RetryTrace": 3,
    "block/LaneQueue": 14,
    "block/QueueAcceptance": 17,
    "block/HalfReply": 14,
    "handover/Handover": 12,
    "restart/Restart": 5,
    "elector/Elector": 13,
    "bridge/ElectionCommand": 11,
    "vm/Machine": 2094,
    "vm/ParentLevel": 5,
    "vm/IntegerPriority": 12,
    "vm/IntegerDispatch": 4,
    "vm/IntegerEntry": 5,
    "vm/IntegerStack": 29,
    "vm/IntegerReopen": 51,
    "vm/QuietProjection": 17,
    "vm/SpecialMeter": 4,
    "vm/AddressStore": 54,
    "vm/BounceDecision": 39,
    "vm/BounceDescription": 27,
    "vm/BounceAccount": 109,
    "vm/AddressBudget": 5,
    "vm/AddressMarker": 7,
    "vm/AddressReceipt": 7,
    "vm/AddressFollow": 5,
    "vm/AddressHistory": 5,
    "vm/PageChain": 19,
    "vm/PageFetch": 13,
    "vm/PageReload": 12,
    "vm/ShuffleProgram": 14,
    "vm/ShuffleBits": 19,
    "vm/ShuffleStream": 12,
    "vm/ShuffleBudget": 6,
    "vm/ShuffleReached": 6,
    "vm/ShuffleBatch": 8,
    "vm/ShuffleDecode": 17,
    "vm/ShuffleFault": 9,
    "vm/ShuffleRaw": 15,
    "vm/ShuffleWhole": 20,
    "vm/ShuffleFirst": 6,
    "vm/ShuffleReach": 9,
    "vm/RejectedDispatch": 6,
    "vm/PaidEffects": 6,
    "vm/GeneralWire": 36,
    "vm/SeedContext": 34,
    "vm/DigestInput": 66,
    "vm/DigestHeaders": 21,
    "vm/SeedSequence": 20,
    "vm/CellCharges": 24,
    "vm/DigestStack": 20,
    "vm/SlicePredicates": 20,
    "vm/SliceCalls": 19,
    "vm/SliceWords": 19,
    "vm/SliceAggregate": 17,
    "vm/SliceChecks": 20,
    "vm/SlicePairs": 21,
    "vm/WordLiterals": 16,
    "vm/WordCalls": 18,
    "vm/RegisteredCalls": 15,
    "vm/OptionalCalls": 19,
    "vm/ExtensionCalls": 21,
    "vm/StoreOrder": 30,
    "cells/Cells": 1098,
    "cells/RootScan": 5,
    "cells/CellWords": 27,
    "cells/CellLayouts": 40,
    "cells/CellCommand": 31,
    "cells/Overlay": 43,
    "cells/Prefixes": 307,
    "cells/IndexPartition": 5,
    "cells/ReferenceSuffix": 5,
    "cells/PrunedChain": 23,
    "cells/SharedGraph": 9,
    "cells/GraphInverse": 10,
    "cells/GraphModes": 9,
    "cells/Canonical": 5,
    "cells/Supplied": 7,
    "cells/Routes": 14,
    "cells/ObservedOrder": 7,
    "cells/VisitOrder": 8,
    "cells/EntryTrace": 8,
    "cells/Multiple": 21,
    "cells/R13Readback": 7,
    "cells/Idempotence": 10,
    "cells/CanonicalOrder": 7,
    "cells/Retained": 12,
    "cells/R13Admission": 7,
    "cells/Relabel": 8,
    "cells/RootLimit": 7,
    "cells/R13Transfer": 6,
    "cells/Placement": 9,
    "cells/Domain": 14,
    "cells/Structural": 10,
    "cells/NativeOutput": 8,
    "cells/ReplayRows": 6,
    "cells/Interruption": 5,
    "cells/Continuation": 3,
    "cells/Resident": 7,
    "cells/Exact": 7,
    "cells/Counter": 7,
    "cells/VectorCount": 19,
    "cells/Descriptor": 9,
    "cells/Preflight": 3,
    "cells/IndexedBody": 5,
    "cells/IndexedFrame": 9,
    "cells/Consumed": 11,
    "cells/PlainFrame": 14,
    "cells/Reachable": 11,
    "cells/StreamCut": 11,
    "cells/PacketList": 11,
    "cells/Reencode": 12,
    "cells/SharedView": 6,
    "cells/CheckedFrame": 15,
    "cells/CheckedStream": 10,
    "cells/ResumeStream": 13,
    "cells/Handoff": 7,
    "cells/StreamBuffer": 11,
    "recovery/Recovery": 149,
    "recovery/AppliedPath": 10,
    "recovery/SessionWrite": 7,
    "recovery/ArchiveQueue": 9,
    "recovery/NeighborQueue": 37,
    "recovery/QueueKinds": 18,
    "recovery/QueueReadback": 8,
    "recovery/QueueBoundary": 7,
    "recovery/PairedHistory": 9,
    "recovery/PairedEffects": 7,
    "recovery/Once": 6,
    "recovery/Frontier": 6,
    "recovery/Schedule": 8,
    "recovery/Coverage": 6,
    "recovery/ObservedLabels": 9,
    "recovery/Receipts": 6,
    "recovery/Prefix": 3,
    "recovery/Reopen": 7,
    "recovery/RepeatRead": 1,
    "recovery/Project": 4,
    "recovery/InclusionMeta": 4,
    "recovery/Carry": 10,
    "recovery/Inclusion": 7,
    "recovery/ValueFlow": 9,
    "recovery/FeePool": 4,
    "recovery/ImportBatches": 6,
    "recovery/Amounts": 7,
    "recovery/QueueValue": 9,
    "recovery/TransitBalance": 7,
    "recovery/QueueCleanup": 5,
    "recovery/DeliveryOrder": 5,
    "recovery/DeliveryWindow": 3,
    "recovery/WindowLedger": 3,
    "recovery/ImportCut": 4,
    "recovery/ArchiveTips": 4,
    "recovery/PairedCuts": 5,
    "recovery/CausalCuts": 4,
    "recovery/BatchEndpoints": 5,
    "recovery/ResumePosition": 5,
    "recovery/AppliedPrefix": 5,
    "recovery/SnapshotCheck": 4,
    "recovery/ReplayProgress": 4,
    "recovery/ObservationLog": 3,
    "recovery/ParcelHistory": 8,
    "recovery/Restore": 6,
    "recovery/QueueFrontier": 14,
    "recovery/QueueLabels": 21,
    "recovery/Pending": 5,
    "recovery/StatePosition": 8,
    "recovery/QueueSelection": 18,
    "recovery/QueueHistory": 11,
    "recovery/Catchup": 18,
    "recovery/Envelope": 52,
    "recovery/Admission": 26,
    "recovery/PartialCleanup": 16,
    "recovery/Successor": 478,
    "printer/Expressions": 20,
    "printer/Attempt": 8,
    "printer/Division": 11,
    "printer/Layouts": 11,
}


def audit(d, module):
    source_file = ROOT / "check" / (module + ".lean")
    args = [source_file]
    if module == "vm/PageChain":
        data = (ROOT / "check/vm/ranges.tsv").read_text()
        (d / "PageRows.lean").write_text(page_rows.render(data))
        run(d, "lean", "-DwarningAsError=true", "-o", "PageRows.olean", "PageRows.lean")
    if module == "bridge/ElectionCommand":
        oracle = (ROOT / "check/elector/Oracle.lean").read_text()
        body, sep, _ = oracle.partition("\ndef main : IO Unit")
        if not sep:
            raise ValueError("review election oracle entry")
        (d / "ElectionReference.lean").write_text(body)
        run(
            d,
            "lean",
            "-DwarningAsError=true",
            "-o",
            "ElectionReference.olean",
            "ElectionReference.lean",
        )
    if module in (
        "bridge/UnsignedWord",
        "Fees",
        "elector/Elector",
        "bounce/Bounce",
        "bounce/Steps",
        "bounce/Accumulate",
        "bounce/Read",
        "bounce/Shared",
        "bounce/Chain",
        "bounce/Owner",
        "vm/Machine",
        "vm/IntegerPriority",
        "vm/IntegerDispatch",
        "vm/IntegerEntry",
        "vm/IntegerStack",
        "vm/AddressStore",
        "vm/BounceDecision",
        "vm/BounceDescription",
        "vm/AddressMarker",
        "vm/AddressReceipt",
        "vm/AddressFollow",
        "vm/PageChain",
        "vm/PageFetch",
        "vm/ShuffleProgram",
        "vm/ShuffleBits",
        "vm/ShuffleStream",
        "vm/ShuffleBudget",
        "vm/ShuffleBatch",
        "vm/ShuffleDecode",
        "vm/ShuffleFault",
        "vm/ShuffleRaw",
        "vm/ShuffleWhole",
        "vm/ShuffleFirst",
        "vm/SeedContext",
        "vm/DigestInput",
        "block/Block",
        "block/BurnFlow",
        "block/Blackhole",
        "block/BurnSource",
        "block/BurnSettlement",
        "block/BurnAccounts",
        "block/BurnLinks",
        "block/BurnTransactions",
        "block/Transit",
        "block/ReturnPhase",
        "block/SelfRoute",
        "block/Retry",
        "block/LaneQueue",
        "block/QueueAcceptance",
        "cells/Cells",
        "cells/CellWords",
        "cells/CellLayouts",
        "cells/Overlay",
        "cells/PrunedChain",
        "cells/SharedGraph",
        "cells/GraphInverse",
        "cells/Prefixes",
        "cells/GraphModes",
        "cells/Canonical",
        "cells/Supplied",
        "cells/Routes",
        "cells/ObservedOrder",
        "cells/VisitOrder",
        "cells/EntryTrace",
        "cells/Multiple",
        "cells/R13Readback",
        "cells/Idempotence",
        "cells/CanonicalOrder",
        "cells/Retained",
        "cells/R13Admission",
        "cells/Relabel",
        "cells/RootLimit",
        "cells/R13Transfer",
        "cells/Placement",
        "cells/Domain",
        "cells/Structural",
        "cells/NativeOutput",
        "cells/ReplayRows",
        "cells/Interruption",
        "cells/Continuation",
        "cells/Resident",
        "cells/Exact",
        "cells/Counter",
        "cells/VectorCount",
        "cells/Descriptor",
        "cells/Preflight",
        "cells/IndexedBody",
        "cells/IndexedFrame",
        "cells/Consumed",
        "cells/PlainFrame",
        "cells/StreamCut",
        "cells/Reachable",
        "cells/PacketList",
        "cells/Reencode",
        "cells/SharedView",
        "cells/CheckedFrame",
        "cells/CheckedStream",
        "cells/ResumeStream",
        "recovery/Recovery",
        "recovery/AppliedPath",
        "recovery/PairedHistory",
        "recovery/PairedEffects",
        "recovery/Once",
        "recovery/Carry",
        "recovery/Inclusion",
        "recovery/ValueFlow",
        "recovery/FeePool",
        "recovery/ImportBatches",
        "recovery/Amounts",
        "recovery/QueueValue",
        "recovery/TransitBalance",
        "recovery/QueueCleanup",
        "recovery/DeliveryOrder",
        "recovery/DeliveryWindow",
        "recovery/WindowLedger",
        "recovery/ImportCut",
        "recovery/ArchiveTips",
        "recovery/PairedCuts",
        "recovery/CausalCuts",
        "recovery/BatchEndpoints",
        "recovery/ResumePosition",
        "recovery/AppliedPrefix",
        "recovery/SnapshotCheck",
        "recovery/ReplayProgress",
        "recovery/ParcelHistory",
        "recovery/Reopen",
        "recovery/RepeatRead",
        "recovery/Project",
        "recovery/InclusionMeta",
        "recovery/Pending",
        "recovery/Frontier",
        "recovery/Schedule",
        "recovery/Coverage",
        "recovery/ObservedLabels",
        "recovery/Receipts",
        "recovery/Prefix",
        "recovery/ArchiveQueue",
        "recovery/NeighborQueue",
        "recovery/QueueKinds",
        "recovery/QueueReadback",
        "recovery/QueueFrontier",
        "recovery/QueueLabels",
    ):
        # Later modules import these checked definitions.
        (d / source_file.name).write_bytes(source_file.read_bytes())
        args = ["-o", source_file.stem + ".olean", source_file.name]
    out = run(d, "lean", "-DwarningAsError=true", *args).decode()
    proofs = re.findall(
        r"^'([^']+)' (?:depends on axioms: \[propext(?:, Classical.choice)?(?:, Quot.sound)?\]|does not depend on any axioms)$",
        out,
        re.MULTILINE,
    )
    if len(set(proofs)) != EXPECTED[module] or "sorryAx" in out:
        raise ValueError(f"{module}: unexpected proof inventory\n{out}")
    if module == "vm/PageChain":
        names = (
            "PrefixTable.bucket",
            "PrefixTable.ffLookup",
            "SelectPage.choose",
            "SelectPage.cost",
            "SelectPage.stack",
            "PageChain.pageStep",
            "PageChain.db",
            "PageChain.stopStep",
            "PageChain.direct",
            "PageChain.dynamic",
            "PageChain.advance",
            "PageChain.badPage",
            "PageChain.firstRefusal",
            "PageChain.noRescue",
            "PageChain.stop",
            "PageChain.fallthrough",
            "PageChain.zero",
            "PageChain.partition",
            "PageChain.ignored",
        )
        if tuple(proofs) != names:
            raise ValueError("review page chain reports")
    if module == "vm/PageFetch":
        names = (
            "CellFetch.single",
            "CellFetch.within",
            "CellFetch.truncated",
            "CellFetch.splitFF",
            "CellFetch.cross",
            "CellFetch.resume",
            "CellFetch.depleted",
            "CellFetch.threshold",
            "CellFetch.noJoin",
            "CellFetch.scanned",
            "CellFetch.measured",
            "CellFetch.budget",
            "CellFetch.lastCut",
        )
        if tuple(proofs) != names:
            raise ValueError("review fetch reports")
    if module == "vm/PageReload":
        names = (
            "Warm.fetch18",
            "Warm.read",
            "Warm.registered",
            "Warm.warm",
            "Warm.enough",
            "Warm.short",
            "Warm.loaded",
            "Warm.arrive",
            "Warm.early",
            "Warm.emptyChild",
            "Warm.cold",
            "Warm.saved",
        )
        if tuple(proofs) != names:
            raise ValueError("review reload reports")
    if module == "vm/ShuffleBudget":
        names = ("bounds", "budget", "threshold", "stable", "firstBudget", "decoded")
        if proofs != ["Machine.ShuffleBudget." + name for name in names]:
            raise ValueError("review shuffle budget reports")
    if module == "vm/ShuffleReached":
        names = ("interpret", "replay", "attained", "repriced", "boundary", "modeled")
        if proofs != ["Machine.ShuffleReached." + name for name in names]:
            raise ValueError("review reached shuffle reports")
    if module == "vm/ShuffleBatch":
        names = (
            "single",
            "sameDepth",
            "available",
            "paidPrefix",
            "success",
            "result",
            "firstShort",
            "labels",
        )
        if proofs != ["Machine.ShuffleBatch." + name for name in names]:
            raise ValueError("review shuffle batch reports")
    if module == "vm/ShuffleDecode":
        names = (
            "consume",
            "complete",
            "reconstruct",
            "exactDecode",
            "unitFee",
            "fees",
            "execute",
            "success",
            "bitWire",
            "ordinary",
            "materialize",
            "bridge",
            "legacy",
            "outside",
            "truncated",
            "invalid",
            "suffix",
        )
        if proofs != ["Machine.ShuffleDecode." + name for name in names]:
            raise ValueError("review shuffle decode reports")
    if module == "vm/ShuffleFault":
        names = (
            "clean",
            "consumed",
            "reached",
            "precedence",
            "cutoff",
            "fees",
            "wide",
            "reserved",
            "boundary",
        )
        if proofs != ["Machine.ShuffleFault." + name for name in names]:
            raise ValueError("review shuffle fault reports")
    if module == "vm/ShuffleRaw":
        names = (
            "length",
            "readArgs",
            "pull",
            "front",
            "empty",
            "clean",
            "short",
            "faulted",
            "normal",
            "cutoff",
            "hole54",
            "hole6c",
            "failed",
            "exactExit",
            "charged",
        )
        if proofs != ["Machine.ShuffleRaw." + name for name in names]:
            raise ValueError("review shuffle raw reports")
    if module == "vm/ShuffleWhole":
        names = (
            "Machine.ShuffleOperand.valid",
            "Machine.ShuffleOperand.bad",
            "Machine.ShuffleOperand.read",
            "Machine.ShuffleOperand.classified",
            "Machine.ShuffleOperand.accepted",
            "Machine.ShuffleOperand.charged",
            "Machine.ShuffleOperand.cutoff",
            "Machine.ShuffleOperand.priority",
            "Machine.ShuffleOperand.stream",
            "Machine.ShuffleOperand.reject",
            "Machine.ShuffleWhole.agree",
            "Machine.ShuffleWhole.pull",
            "Machine.ShuffleWhole.front",
            "Machine.ShuffleWhole.empty",
            "Machine.ShuffleWhole.invalid",
            "Machine.ShuffleWhole.valid",
            "Machine.ShuffleWhole.preserve",
            "Machine.ShuffleWhole.cutoff",
            "Machine.ShuffleWhole.unaffected",
            "Machine.ShuffleWhole.exchange",
        )
        if tuple(proofs) != names:
            raise ValueError("review shuffle whole reports")
    if module == "vm/ShuffleFirst":
        names = ("agree", "pull", "resume", "underflow", "exhausted", "complete")
        if proofs != ["Machine.ShuffleFirst." + name for name in names]:
            raise ValueError("review shuffle first reports")
    if module == "vm/ShuffleReach":
        names = (
            "shorter",
            "cons",
            "advance",
            "missing",
            "exact",
            "stable",
            "region",
            "frontier",
            "values",
        )
        if proofs != ["Machine.ShuffleReach." + name for name in names]:
            raise ValueError("review shuffle reach reports")
    if module == "block/Retry":
        names = ("refused", "refusal_iff", "charged", "retry_credit")
        prefix = "BurnFlow.Flow.Blackhole.SelfRoute."
        if proofs != [prefix + name for name in names]:
            raise ValueError("review self-send retry reports")
    if module == "block/RetryTrace":
        names = ("exactTrace", "conservation", "splice")
        prefix = "BurnFlow.Flow.Blackhole.SelfRoute.RetryTrace."
        if proofs != [prefix + name for name in names]:
            raise ValueError("review self-send trace reports")
    if module == "cells/SharedView":
        names = ("fixed", "forward", "route", "sharedPaths", "contents", "identical")
        prefix = "Cells.SharedGraph.Multiple.SharedView."
        if proofs != [prefix + name for name in names]:
            raise ValueError("review shared view reports")
    if module == "recovery/RepeatRead":
        name = "PairedHistory.Readback.Receipts.Reopen.replay"
        if proofs != [name]:
            raise ValueError("review repeated read reports")
    if module == "recovery/Project":
        names = ("rowEq", "entries", "snapshotEq", "repeatRead")
        if proofs != ["Materialize." + name for name in names]:
            raise ValueError("review projection reports")
    if module == "recovery/InclusionMeta":
        names = ("earliest", "stable", "ticketEq", "linked")
        if proofs != ["Materialize.Inclusion." + name for name in names]:
            raise ValueError("review inclusion metadata reports")
    if module == "recovery/Pending":
        names = ("ordered", "pair", "together", "replay", "status")
        if proofs != ["Materialize.Pending." + name for name in names]:
            raise ValueError("review pending queue reports")
    if module == "recovery/AppliedPath":
        names = (
            "unlinked",
            "unapplied",
            "exactWalk",
            "stop",
            "unique",
            "onePass",
            "repeated",
            "noMoreEffects",
            "witness",
            "recovery",
        )
        if proofs != ["Recovery.AppliedPath." + name for name in names]:
            raise ValueError("review applied path reports")
    if module == "recovery/SessionWrite":
        names = (
            "retained",
            "recorded",
            "effect",
            "unchangedIff",
            "split",
            "comparable",
            "restart",
        )
        if proofs != ["Recovery.SessionWrite." + name for name in names]:
            raise ValueError("review session write reports")
    if module == "recovery/StatePosition":
        names = (
            "strict",
            "mask",
            "normalize",
            "extendsStrict",
            "stable",
            "boundary",
            "common",
            "readback",
        )
        if proofs != ["Materialize.StatePosition." + name for name in names]:
            raise ValueError("review state position reports")
    if module == "cells/CheckedStream":
        names = (
            "tailBytes",
            "step",
            "sound",
            "complete",
            "exact",
            "extend",
            "encoded",
            "preserve",
            "stable",
            "splitAt",
        )
        if proofs != [
            "Cells.SharedGraph.Multiple.CheckedStream." + name for name in names
        ]:
            raise ValueError("review checked stream reports")
    if module == "cells/ResumeStream":
        names = (
            "stopped",
            "tooMany",
            "success",
            "bounded",
            "continueAt",
            "joinChunks",
            "fromBoundary",
            "fragments",
            "accounting",
            "limits",
            "fresh",
            "exhausted",
            "idle",
        )
        if proofs != [
            "Cells.SharedGraph.Multiple.CheckedStream." + name for name in names
        ]:
            raise ValueError("review resumed stream reports")
    if module == "cells/Handoff":
        names = ("unique", "identity", "consume", "split", "once", "pair", "closed")
        if proofs != ["Cells.SharedGraph.Multiple.Handoff." + name for name in names]:
            raise ValueError("review handoff reports")
    if module == "cells/StreamBuffer":
        names = (
            "bytes",
            "partialTail",
            "prefixBytes",
            "liveBound",
            "handoff",
            "inputBound",
            "noBound",
            "atLimit",
            "surplus",
            "sharp",
            "passOn",
        )
        if proofs != [
            "Cells.SharedGraph.Multiple.CheckedStream.Buffer." + name for name in names
        ]:
            raise ValueError("review stream buffer reports")
    if module == "block/HalfReply":
        names = (
            "response",
            "exactFlow",
            "accepts",
            "accounting",
            "failed",
            "exactOrMore",
            "oddValue",
            "shortOne",
            "noReply",
            "retryThreshold",
            "retryPost",
            "retryBoth",
            "pricedDecline",
            "pricedReply",
        )
        prefix = "BurnFlow.Flow.Blackhole.LaneQueue.Bridge."
        if proofs != [prefix + name for name in names]:
            raise ValueError("review half reply reports")
    if module == "block/QueueAcceptance":
        names = (
            "projected",
            "ordered",
            "accounted",
            "remaining",
            "sufficient",
            "exactly",
            "sameIndex",
            "receiptAt",
            "identify",
            "outstanding",
            "disjoint",
            "Bridge.sendEffect",
            "Bridge.writeOne",
            "Bridge.noEarlyCredit",
            "Bridge.action",
            "Bridge.trace",
            "Bridge.receiptOrigin",
        )
        if proofs != ["BurnFlow.Flow.Blackhole.LaneQueue." + name for name in names]:
            raise ValueError("review queue acceptance reports")
    if module == "block/LaneQueue":
        names = (
            "replace",
            "balance",
            "appendLocked",
            "frontLocked",
            "delivered",
            "conserved",
            "path",
            "rejectWrong",
            "closes",
            "cut",
            "settleFields",
            "one",
            "fifo",
            "fullyDelivered",
        )
        if proofs != ["BurnFlow.Flow.Blackhole.LaneQueue." + name for name in names]:
            raise ValueError("review lane queue reports")
    if module == "recovery/ParcelHistory":
        names = (
            "history",
            "regroup",
            "combined",
            "matching",
            "freshIff",
            "twoFresh",
            "receipts",
            "settlement",
        )
        prefix = "PairedHistory.Readback.Inclusion.QueueValue."
        if proofs != [prefix + name for name in names]:
            raise ValueError("review queue history reports")
    if module == "recovery/Restore":
        names = ("checkpoint", "advancing", "reconcile", "retained", "drain", "resumed")
        prefix = "PairedHistory.Readback.Receipts.Reopen."
        if proofs != [prefix + name for name in names]:
            raise ValueError("review restore reports")
    if source_file.stem in replay_reports.REPORTS:
        replay_reports.check(source_file.stem, proofs)
    if module == "block/Intake":
        block_intake.check(out)
    if module == "recovery/PartialCleanup":
        recovery_partial.check(out)
    if module == "vm/Machine":
        vm_catalog.proofs((vm_catalog.HERE / "Machine.lean").read_text(), proofs)
    print(module, len(proofs), "PASS", flush=True)


def main(d, byte_antt=False):
    os.environ["LEAN_PATH"] = str(d)
    for mod in [
        "Simplex/Quorum",
        "Simplex/Vote",
        "Simplex/Protocol",
        "Simplex/Trace",
        "Simplex/Witness",
        "Simplex/Journal",
        "Simplex/Release",
        "Transfer/Rules",
        "Transfer/Conservation",
        "Transfer/Transfers",
        "Transfer/Witness",
        "Transfer",
    ]:
        p = d / (mod + ".lean")
        p.parent.mkdir(exist_ok=True)
        p.write_bytes(source(ROOT.parent / "tos", TOS, "formal/lean/" + mod + ".lean"))
        log = run(
            d, "lean", "-DwarningAsError=true", "-o", mod + ".olean", mod + ".lean"
        )
        if b"sorryAx" in log:
            raise ValueError(mod)
    (d / "Cert.lean").write_bytes((ROOT / "check/certificates/Rules.lean").read_bytes())
    run(d, "lean", "-DwarningAsError=true", "-o", "Cert.olean", "Cert.lean")
    (d / "Finality.lean").write_bytes(
        (ROOT / "check/finality/Finality.lean").read_bytes()
    )
    run(d, "lean", "-DwarningAsError=true", "-o", "Finality.olean", "Finality.lean")
    (d / "Guard.lean").write_bytes((ROOT / "check/validator/Rules.lean").read_bytes())
    run(d, "lean", "-DwarningAsError=true", "-o", "Guard.olean", "Guard.lean")
    check_printed(d)
    for module in EXPECTED:
        if module == "printer/Attempt":
            check_printed(d, ATTEMPT)
            # Recheck all twenty shared results against the larger inventory.
            audit(d, "printer/Expressions")
            (d / "Expressions.lean").write_bytes(
                (ROOT / "check/printer/Expressions.lean").read_bytes()
            )
            run(
                d,
                "lean",
                "-DwarningAsError=true",
                "-o",
                "Expressions.olean",
                "Expressions.lean",
            )
        if module == "printer/Division":
            division_controls(d)
        if module == "printer/Layouts":
            (d / "Division.lean").write_bytes(
                (ROOT / "check/printer/Division.lean").read_bytes()
            )
            run(
                d,
                "lean",
                "-DwarningAsError=true",
                "-o",
                "Division.olean",
                "Division.lean",
            )
            layout_controls(d)
        audit(d, module)
        if module == "cells/CellWords":
            byte_contracts.audit(d, byte_antt)
    print("Lean summary", len(EXPECTED), "modules", sum(EXPECTED.values()), "theorems")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--byte-antt",
        action="store_true",
        help="also check the four byte conversion fields with AnTT",
    )
    opts = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp), opts.byte_antt)
