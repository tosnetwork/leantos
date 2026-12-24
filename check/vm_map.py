"""Independent dual-kernel mappings for the TVM contract families."""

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

PIN = "eadfc1dfa4b380a78f34763d9683b93eff51899c67553ef97ac04b7d3144c209"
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
    "prefixWidth",
    "prefixCut",
    "refFault",
    "runStep",
    "loadWidth",
    "loadSlices",
    "integerLimit",
    "paddedWidth",
    "littleSource",
    "cellLevel",
    "depthStep",
    "slotStep",
    "coldCost",
    "endFault",
    "quietItems",
    "builderFits",
    "builderFault",
    "builderFree",
    "allocate",
    "storeBits",
    "storeRefs",
    "storeAlloc",
    "restoreIndex",
    "storeFailure",
    "writeFault",
    "writeIndex",
    "littleIndex",
    "inlineWidth",
    "markStep",
    "repeatFault",
    "repeatBit",
    "inlineFault",
    "endOperand",
    "prunedWidth",
    "merkleWidth",
    "depthOk",
    "specialFault",
    "dataHeader",
    "dataRefs",
    "dataOctets",
    "dataFault",
    "dataCold",
    "flowConts",
    "flowArgs",
    "flowPrice",
    "flowFault",
    "flowPath",
    "targetRefs",
    "targetStack",
    "targetFault",
    "targetPath",
    "targetCold",
    "targetView",
    "targetCursor",
    "argCount",
    "argBad",
    "argLiteral",
    "argPriority",
    "argCont",
    "argEntry",
    "argRestore",
    "argTail",
    "argMarker",
    "throwPrice",
    "throwArg",
    "throwFault",
    "throwTaken",
    "throwGas",
    "throwExit",
    "loopFault",
    "loopCount",
    "loopPrice",
    "loopSkip",
    "loopAlt",
    "loopTail",
    "loopStep",
    "regWeight",
    "regSaved",
    "regValid",
    "regFault",
    "regMarker",
    "regDestination",
    "regLiteral",
    "exitSlot",
    "exitSaved",
    "exitHook",
    "exitThen",
    "exitSame",
    "exitResume",
    "exitPrice",
    "exitFault",
    "varPrefix",
    "varBytes",
    "varSpan",
    "varLimit",
    "varRead",
    "varWrite",
    "pageIndex",
    "pageDebug",
    "pageBody",
    "pageSelect",
    "pageStack",
    "pageCost",
    "pageCode",
    "catchInputs",
    "catchCount",
    "catchSetup",
    "catchEntry",
    "catchSaved",
    "catchReason",
    "catchExit",
    "closureLiteral",
    "closureOperand",
    "closurePair",
    "closureBind",
    "closureNeed",
    "closureSpill",
    "closureJump",
    "closureReturn",
    "sizeType",
    "sizeEntry",
    "sizeBranches",
    "sizeCells",
    "sizeBits",
    "sizeLinks",
    "sizeRefs",
    "sizeVisits",
    "gasPrefix",
    "gasOperand",
    "gasBound",
    "gasBudget",
    "gasEarlyCommit",
    "gasSuffix",
    "gasFinish",
    "gasFault",
    "paramSlot",
    "paramCost",
    "paramOuter",
    "paramError",
    "paramValue",
    "paramCharge",
    "paramStatus",
    "paramWidth",
    "globalFault",
    "globalFee",
    "globalSize",
    "globalRead",
    "globalValue",
    "globalSuffix",
    "globalCost",
    "globalStatus",
    "addressSpan",
    "addressKind",
    "addressShape",
    "addressEntry",
    "addressSpace",
    "addressFault",
    "addressFlag",
    "addressWorkchain",
    "wireEntry",
    "wireValid",
    "wireFault",
    "wireForm",
    "wireFlag",
    "wireBits",
    "wireRefs",
    "wireCost",
    "divisionEntry",
    "divisionWidth",
    "divisionProduct",
    "divisionPower",
    "divisionSelect",
    "divisionDiff",
    "divisionRound",
    "divisionStatus",
    "queryError",
    "queryLoad",
    "queryWidth",
    "queryForm",
    "queryGas",
    "queryStorage",
    "queryForward",
    "queryOriginal",
    "readMode",
    "readRank",
    "readAllowed",
    "readOrder",
    "readChoose",
    "readMask",
    "readNeighbor",
    "readRoute",
    "updateHit",
    "updateApply",
    "updateMask",
    "updateNodes",
    "updateOld",
    "updateFlag",
    "updateBuilder",
    "updateError",
    "trieMatch",
    "trieEdit",
    "trieCells",
    "trieBase",
    "trieFault",
    "trieRoute",
    "trieCut",
    "trieUsed",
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
    "prefix_width": "prefixWidth",
    "prefix_cut": "prefixCut",
    "ref_fault": "refFault",
    "run_step": "runStep",
    "load_width": "loadWidth",
    "load_slices": "loadSlices",
    "integer_limit": "integerLimit",
    "padded_width": "paddedWidth",
    "little_source": "littleSource",
    "cell_level": "cellLevel",
    "depth_step": "depthStep",
    "slot_step": "slotStep",
    "cold_cost": "coldCost",
    "end_fault": "endFault",
    "quiet_items": "quietItems",
    "builder_fits": "builderFits",
    "builder_fault": "builderFault",
    "builder_free": "builderFree",
    "builder_charge": "builderCharge",
    "store_bits": "storeBits",
    "store_refs": "storeRefs",
    "store_alloc": "storeAlloc",
    "restore_index": "restoreIndex",
    "store_failure": "storeFailure",
    "write_fault": "writeFault",
    "write_index": "writeIndex",
    "little_index": "littleIndex",
    "inline_width": "inlineWidth",
    "mark_step": "markStep",
    "repeat_fault": "repeatFault",
    "repeat_bit": "repeatBit",
    "inline_fault": "inlineFault",
    "end_operand": "endOperand",
    "pruned_width": "prunedWidth",
    "merkle_width": "merkleWidth",
    "depth_ok": "depthOk",
    "special_fault": "specialFault",
    "data_header": "dataHeader",
    "data_refs": "dataRefs",
    "data_octets": "dataOctets",
    "data_fault": "dataFault",
    "data_cold": "dataCold",
    "flow_conts": "flowConts",
    "flow_args": "flowArgs",
    "flow_price": "flowPrice",
    "flow_fault": "flowFault",
    "flow_path": "flowPath",
    "target_refs": "targetRefs",
    "target_stack": "targetStack",
    "target_fault": "targetFault",
    "target_path": "targetPath",
    "target_cold": "targetCold",
    "target_view": "targetView",
    "arg_count": "argCount",
    "arg_bad": "argBad",
    "arg_literal": "argLiteral",
    "arg_priority": "argPriority",
    "arg_cont": "argCont",
    "arg_entry": "argEntry",
    "arg_restore": "argRestore",
    "arg_tail": "argTail",
    "throw_form": "throwForm",
    "throw_fault": "throwFault",
    "throw_taken": "throwTaken",
    "throw_finish": "throwFinish",
    "loop_count": "loopCount",
    "loop_price": "loopPrice",
    "loop_skip": "loopSkip",
    "loop_return": "loopReturn",
    "loop_step": "loopStep",
    "register_valid": "registerValid",
    "register_saved": "registerSaved",
    "register_fault": "registerFault",
    "register_marker": "registerMarker",
    "register_destination": "registerDestination",
    "register_literal": "registerLiteral",
    "exit_slot": "exitSlot",
    "exit_saved": "exitSaved",
    "exit_hook": "exitHook",
    "exit_then": "exitThen",
    "exit_same": "exitSame",
    "exit_resume": "exitResume",
    "exit_price": "exitPrice",
    "exit_fault": "exitFault",
    "var_prefix": "varPrefix",
    "var_bytes": "varBytes",
    "var_span": "varSpan",
    "var_limit": "varLimit",
    "var_read": "varRead",
    "var_write": "varWrite",
    "page_index": "pageIndex",
    "page_debug": "pageDebug",
    "page_body": "pageBody",
    "page_select": "pageSelect",
    "page_stack": "pageStack",
    "page_finish": "pageFinish",
    "catch_inputs": "catchInputs",
    "catch_count": "catchCount",
    "catch_setup": "catchSetup",
    "catch_entry": "catchEntry",
    "catch_saved": "catchSaved",
    "catch_reason": "catchReason",
    "catch_exit": "catchExit",
    "closure_literal": "closureLiteral",
    "closure_operand": "closureOperand",
    "closure_pair": "closurePair",
    "closure_bind": "closureBind",
    "closure_need": "closureNeed",
    "closure_spill": "closureSpill",
    "closure_jump": "closureJump",
    "closure_return": "closureReturn",
    "size_type": "sizeType",
    "size_entry": "sizeEntry",
    "size_branches": "sizeBranches",
    "size_cells": "sizeCells",
    "size_bits": "sizeBits",
    "size_links": "sizeLinks",
    "size_refs": "sizeRefs",
    "size_visits": "sizeVisits",
    "gas_prefix": "gasPrefix",
    "gas_operand": "gasOperand",
    "gas_bound": "gasBound",
    "gas_budget": "gasBudget",
    "gas_early_commit": "gasEarlyCommit",
    "gas_suffix": "gasSuffix",
    "gas_finish": "gasFinish",
    "gas_fault": "gasFault",
    "param_slot": "paramSlot",
    "param_cost": "paramCost",
    "param_outer": "paramOuter",
    "param_error": "paramError",
    "param_value": "paramValue",
    "param_charge": "paramCharge",
    "param_status": "paramStatus",
    "param_width": "paramWidth",
    "global_fault": "globalFault",
    "global_fee": "globalFee",
    "global_size": "globalSize",
    "global_read": "globalRead",
    "global_value": "globalValue",
    "global_suffix": "globalSuffix",
    "global_cost": "globalCost",
    "global_status": "globalStatus",
    "address_span": "addressSpan",
    "address_kind": "addressKind",
    "address_shape": "addressShape",
    "address_entry": "addressEntry",
    "address_space": "addressSpace",
    "address_fault": "addressFault",
    "address_flag": "addressFlag",
    "address_workchain": "addressWorkchain",
    "wire_entry": "wireEntry",
    "wire_valid": "wireValid",
    "wire_fault": "wireFault",
    "wire_form": "wireForm",
    "wire_flag": "wireFlag",
    "wire_bits": "wireBits",
    "wire_refs": "wireRefs",
    "wire_cost": "wireCost",
    "div_entry": "divisionEntry",
    "div_width": "divisionWidth",
    "div_product": "divisionProduct",
    "div_power": "divisionPower",
    "div_select": "divisionSelect",
    "div_diff": "divisionDiff",
    "div_round": "divisionRound",
    "div_status": "divisionStatus",
    "query_error": "queryError",
    "query_load": "queryLoad",
    "query_width": "queryWidth",
    "query_form": "queryForm",
    "query_gas": "queryGas",
    "query_storage": "queryStorage",
    "query_forward": "queryForward",
    "query_original": "queryOriginal",
    "read_mode": "readMode",
    "read_rank": "readRank",
    "read_allowed": "readAllowed",
    "read_order": "readOrder",
    "read_choose": "readChoose",
    "read_mask": "readMask",
    "read_neighbor": "readNeighbor",
    "read_route": "readRoute",
    "update_hit": "updateHit",
    "update_apply": "updateApply",
    "update_mask": "updateMask",
    "update_nodes": "updateNodes",
    "update_old": "updateOld",
    "update_flag": "updateFlag",
    "update_builder": "updateBuilder",
    "update_error": "updateError",
    "trie_match": "trieMatch",
    "trie_edit": "trieEdit",
    "trie_cells": "trieCells",
    "trie_base": "trieBase",
    "trie_fault": "trieFault",
    "trie_route": "trieRoute",
    "trie_cut": "trieCut",
    "trie_used": "trieUsed",
}
AUXILIARY = ["magnitude", "widthRange", "shifted", "wireResult"]
EDITS = {
    "decode": ("charge", "10 + n", "11 + n"),
    "operand": ("operand", "1073741824", "1073741823"),
    "fits_width": ("fitsWidth", "cond negative false", "cond negative true"),
    "slice_capacity": ("sliceCapacity", "ltb bits need", "ltb need bits"),
    "ref_fault": ("refFault", "ltb i refs", "ltb refs i"),
    "builder_fits": ("builderFits", "ltb 1023 (n + x)", "ltb 1024 (n + x)"),
    "data_header": ("dataHeader", "139) 12", "139) 13"),
    "flow_price": ("flowPrice", "ltb k 5) 26", "ltb k 4) 26"),
    "throw_fault": ("throwFault", "ltb 65535 x", "ltb 65534 x"),
    "register_valid": ("regValid", "ltb i 6", "ltb i 7"),
    "var_prefix": ("varPrefix", "ltb op 4) 4 5", "ltb op 4) 3 5"),
    "closure_spill": ("closureSpill", "ltb n 33) 0 (n - 32)", "ltb n 34) 0 (n - 32)"),
    "gas_fault": (
        "gasFault",
        "gasFault n b = cond (ltb b (n + 26)) (n + 26) (n + 76)",
        "gasFault n b = cond (ltb b (n + 26)) (n + 26) (n + 75)",
    ),
    "param_cost": ("paramCost", "ltb k 18) 26", "ltb k 19) 26"),
    "address_entry": ("addressEntry", "ltb 1024 b) 2", "ltb 1023 b) 2"),
    "wire_valid": ("wireValid", "ltb (r + a) 5", "ltb (r + a) 4"),
    "div_round": (
        "divisionRound",
        "eqb cmp 1) (cond neg false true)",
        "eqb cmp 1) (cond neg true true)",
    ),
    "query_error": ("queryError", "eqb k 9) 0 5", "eqb k 8) 0 5"),
    "read_mode": ("readMode", "eqb k 4) (i / 4)", "eqb k 4) (i / 2)"),
    "update_nodes": (
        "updateNodes",
        "eqb n 1) (cond hit 1 3)",
        "eqb n 1) (cond hit 1 2)",
    ),
    "trie_fault": (
        "trieFault",
        "eqb k 5) 9 (cond (eqb k 7) 9 0)",
        "eqb k 5) 9 (cond (eqb k 7) 0 0)",
    ),
}


def contracts():
    source = (ROOT / "tvm/src/lib.rt").read_text()
    # Other VM families can grow without enrolling unreviewed contracts here.
    prefix, sep, _ = source.partition("pub fn action_legal(")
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
        (ROOT / "tvm/specs/Lib.antt").read_text().partition("abbrev pub actionLegal :")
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
    proofs = "\n".join(
        (ROOT / "check/bridge" / file).read_text()
        for file in (
            "VMDecisions.lean",
            "VMCells.lean",
            "VMFlow.lean",
            "VMRuntime.lean",
            "VMState.lean",
            "VMDicts.lean",
        )
    )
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
            or sorted(audited) != sorted([*PROOFS.values(), *AUXILIARY])
        ):
            raise ValueError(b.stdout)
        print(b.stdout)
    print("PASS 227 VM decision maps, twenty-one shared mutants rejected and restored")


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
