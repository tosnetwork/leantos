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

PIN = "301c8bb6712bfd2197d2d2b0b7c6a16019c34a096f14bcf73f91bcad666c7966"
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
    "actionLegal",
    "actionAppend",
    "actionMode",
    "actionFee",
    "actionFault",
    "actionTag",
    "actionBytes",
    "actionDepth",
    "childBase",
    "childReject",
    "childLimit",
    "childSpent",
    "childCharge",
    "childExtra",
    "childStatus",
    "childSlots",
    "digestRoute",
    "digestError",
    "digestSetup",
    "digestWidth",
    "digestReverse",
    "digestAppend",
    "digestSnake",
    "digestBase",
    "publicOp",
    "publicBase",
    "publicOperand",
    "publicGas",
    "publicBad",
    "publicPoint",
    "publicKey",
    "publicFlag",
    "blsError",
    "blsEarly",
    "blsBatch",
    "blsVerify",
    "blsGroup",
    "blsFlag",
    "blsPoint",
    "blsMap",
    "extML",
    "extFalcon",
    "extLMS",
    "extPoseidon",
    "extWidth",
    "extOutput",
    "extBudget",
    "extTerminal",
    "checkpointSave",
    "checkpointPublish",
    "checkpointResume",
    "checkpointStatus",
    "nestedWidth",
    "nestedDispatch",
    "nestedExit",
    "nestedFinish",
    "creditLimit",
    "creditPay",
    "creditLeft",
    "creditSnapshot",
    "repeatRoute",
    "repeatDelta",
    "repeatVisits",
    "repeatStatus",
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
    "action_legal": "actionLegal",
    "action_append": "actionAppend",
    "action_mode": "actionMode",
    "action_fee": "actionFee",
    "action_fault": "actionFault",
    "action_tag": "actionTag",
    "action_bytes": "actionBytes",
    "action_depth": "actionDepth",
    "child_base": "childBase",
    "child_reject": "childReject",
    "child_limit": "childLimit",
    "child_spent": "childSpent",
    "child_charge": "childCharge",
    "child_extra": "childExtra",
    "child_status": "childStatus",
    "child_slots": "childSlots",
    "digest_route": "digestRoute",
    "digest_error": "digestError",
    "digest_setup": "digestSetup",
    "digest_width": "digestWidth",
    "digest_reverse": "digestReverse",
    "digest_append": "digestAppend",
    "digest_snake": "digestSnake",
    "digest_base": "digestBase",
    "public_op": "publicOp",
    "public_base": "publicBase",
    "public_operand": "publicOperand",
    "public_gas": "publicGas",
    "public_bad": "publicBad",
    "public_point": "publicPoint",
    "public_key": "publicKey",
    "public_flag": "publicFlag",
    "bls_error": "blsError",
    "bls_early": "blsEarly",
    "bls_batch": "blsBatch",
    "bls_verify": "blsVerify",
    "bls_group": "blsGroup",
    "bls_flag": "blsFlag",
    "bls_point": "blsPoint",
    "bls_map": "blsMap",
    "ext_ml": "extML",
    "ext_falcon": "extFalcon",
    "ext_lms": "extLMS",
    "ext_poseidon": "extPoseidon",
    "ext_width": "extWidth",
    "ext_output": "extOutput",
    "ext_budget": "extBudget",
    "ext_terminal": "extTerminal",
    "checkpoint_save": "checkpointSave",
    "checkpoint_publish": "checkpointPublish",
    "checkpoint_resume": "checkpointResume",
    "checkpoint_status": "checkpointStatus",
    "nested_width": "nestedWidth",
    "nested_dispatch": "nestedDispatch",
    "nested_exit": "nestedExit",
    "nested_finish": "nestedFinish",
    "credit_limit": "creditLimit",
    "credit_pay": "creditPay",
    "credit_left": "creditLeft",
    "credit_snapshot": "creditSnapshot",
    "repeat_route": "repeatRoute",
    "repeat_delta": "repeatDelta",
    "repeat_visits": "repeatVisits",
    "repeat_status": "repeatStatus",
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
    "action_legal": ("actionLegal", "ltb m 1280)", "ltb m 1279)"),
    "child_reject": ("childReject", "ltb m 512) 0 5", "ltb m 513) 0 5"),
    "digest_route": ("digestRoute", "ltb k 8) 5 6", "ltb k 8) 4 6"),
    "public_operand": (
        "publicOperand",
        "eqb t 2) (cond (eqb k 2) 0 9)",
        "eqb t 2) (cond (eqb k 3) 0 9)",
    ),
    "bls_early": (
        "blsEarly",
        "eqb k 17) true (eqb k 22)",
        "eqb k 17) false (eqb k 22)",
    ),
    "repeat_delta": (
        "repeatDelta",
        "eqb mode 3) (cond (eqb inner 0) 0 1) 0",
        "eqb mode 3) (cond (eqb inner 0) 0 2) 0",
    ),
    "credit_left": ("creditLeft", "eqb op 1) credit 0", "eqb op 0) credit 0"),
    "nested_width": ("nestedWidth", "ltb level 3) 18 26", "ltb level 2) 18 26"),
    "checkpoint_save": (
        "checkpointSave",
        "eqb tag 5) live saved",
        "eqb tag 6) live saved",
    ),
    "ext_output": ("extOutput", "eqb k 5) (cond alt 5 4)", "eqb k 5) (cond alt 4 5)"),
}


def contracts():
    source = (ROOT / "tvm/src/lib.rt").read_text()
    if hashlib.sha256(source.encode()).hexdigest() != PIN:
        raise ValueError("review TVM widths, preconditions and result clauses")
    names = re.findall(r"^pub fn (\w+)\(", source, re.MULTILINE)
    if names != list(PROOFS):
        raise ValueError("TVM decision inventory")
    return source


def inventory():
    source = contracts()
    entries = re.findall(r"^pub fn (\w+)(.*?)^\{$", source, re.MULTILINE | re.DOTALL)
    if len(entries) != source.count("pub fn ") or len(dict(entries)) != len(entries):
        raise ValueError("missing or duplicate TVM entry")
    for name, body in entries:
        target = "VMMap." + PROOFS[name]
        print(f"tvm.{name}{' '.join(body.split())} | {target}")


def programs(edit=None):
    contracts()
    specs = (ROOT / "tvm/specs/Lib.antt").read_text()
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


DRIVER_PIN = "43b413f993aa8727095bc38f294db370d249f85499d6b92d4b7a71e78b1e7631"
BYTE_PIN = "79497a35c7a9821e36bb0a118c256eae3dfe56a508d8096cf4e8e420f418aea6"
REPLAY = {
    "ReplayBytes": [
        "valid",
        "compareLoop",
        "compareExact",
        "diffDigit",
        "diffLoop",
        "subtractExact",
        "shiftLoop",
        "stepExact",
        "carry",
        "invertLoop",
        "negateExact",
        "uniformTail",
        "fitsExact",
        "fitsRange",
        "outputExact",
        "markerValue",
        "readback",
        "chooseExact",
        "scanWords",
        "quotientWords",
    ],
    "ReplayDivision": [
        "writeShape",
        "writeBit",
        "place",
        "blankPlaced",
        "correspondence",
        "readPlaced",
        "divisionLoop",
        "serialize",
        "packed",
        "increment",
        "roundTrip",
        "rawExact",
        "signedLoop",
        "payload",
        "costed",
        "entryFailure",
        "whole",
        "available",
        "emitted",
        "commandExact",
    ],
    "ReplayState": [
        "paramFull",
        "globalFull",
        "dictFull",
        "gid",
        "queryValues",
        "queryCharge",
        "queryFull",
        "addrValid",
        "formExact",
        "addrPayload",
        "addressFull",
        "routeExact",
    ],
    "ReplayDict": [
        "rankPair",
        "pickExact",
        "layoutExact",
        "freeStep",
        "pathExact",
        "continuationExact",
        "chargesEq",
        "readExact",
        "writeExact",
        "table",
        "changes",
        "prefixCosts",
        "valuesExact",
        "prefixExact",
        "routeExact",
    ],
    "ReplayEffects": [
        "actionExact",
        "payload",
        "sliceBound",
        "twoBills",
        "resumeExact",
        "charges",
        "childExact",
        "widthBound",
        "actionAdmission",
        "childAdmission",
        "childWidth",
        "actionWidth",
        "routeExact",
    ],
    "ReplayRuntime": [
        "visitBound",
        "sizeExact",
        "tailGasExact",
        "width",
        "startCost",
        "gasExact",
        "sizeAdmission",
        "gasAdmission",
        "routeExact",
    ],
    "ReplayBinding": [
        "markersEq",
        "prefixEq",
        "catchSafety",
        "catchStepsExact",
        "catchExact",
        "chargeFilter",
        "lit",
        "parts",
        "argsEq",
        "beforeEq",
        "checkEq",
        "closureSafety",
        "jumpEq",
        "normalized",
        "costReturn",
        "costJump",
        "closureExact",
        "catchAdmission",
        "closureAdmission",
        "routeExact",
    ],
    "ReplayCheckpoint": [
        "eventEq",
        "price",
        "checkpointExact",
        "creditLoopEq",
        "usedEq",
        "creditExact",
        "unfoldEq",
        "digits",
        "handlerBit",
        "tailBit",
        "unwindExact",
        "nestedExact",
        "checkpointAdmission",
        "nestedAdmission",
        "creditAdmission",
        "routeExact",
    ],
    "ReplayControl": [
        "markerExact",
        "exitFinite",
        "exitPlanExact",
        "exitExact",
        "valueExact",
        "setupFinite",
        "readFinite",
        "instrExact",
        "faultExact",
        "successBound",
        "loopExact",
        "prefixExact",
        "registersExact",
        "routeExact",
    ],
    "ReplayFlow": [
        "throwExact",
        "boundary32",
        "bitExact",
        "referenceCases",
        "referenceExact",
        "argHeadExact",
        "argErrorExact",
        "passedBound",
        "restoreBounds",
        "invokeExact",
        "argumentExact",
        "refAdmission",
        "routeExact",
    ],
    "ReplayStream": [
        "boundary",
        "mixed",
        "allTokens",
        "short",
        "enoughFuel",
        "retained",
    ],
}


def replay_terms(d, project, lean):
    """Refute a moved invalid-word marker before checking the original terms."""
    bridge = ROOT / "check/bridge"
    raw = (bridge / "Driver.antt").read_bytes()
    if (
        hashlib.sha256(raw).hexdigest() != BYTE_PIN
        or hashlib.sha256((ROOT / "tvm_replay/src/main.rt").read_bytes()).hexdigest()
        != DRIVER_PIN
    ):
        raise ValueError("review the pinned replay driver and byte projections")
    specs = raw.decode()
    byte_proofs = (bridge / "ReplayBytes.lean").read_text()
    for mutant in (True, False):
        body = specs.replace("eqb k 32", "eqb k 31") if mutant else specs
        terms, antt = render_maps(
            "records", specs, body, ["complementByte", "signByte", "outputByte"]
        )
        (project / "src/Lib.antt").write_text(antt)
        a = execute(project, ANTT, "check", "--no-cache", "src")
        if mutant:
            if a.returncode != 1 or "TypeMismatch: in `map_outputByte`" not in a.stdout:
                raise ValueError(a.stdout)
            (d / "Marker.lean").write_text(
                "import Machine\n" + lean + "\n" + terms + "\n" + byte_proofs
            )
            b = execute(d, "lean", "-DwarningAsError=true", "Marker.lean")
            if b.returncode != 1 or not re.search(
                r"^'ReplayBytes\.outputExact' depends on axioms: .*sorryAx",
                b.stdout,
                re.MULTILINE,
            ):
                raise ValueError(b.stdout)
            print("Refuted invalid-word marker edit in AnTT and Lean")
        elif (
            a.returncode
            or "9 declaration(s) admitted, 0 rejected, 0 with holes" not in a.stdout
        ):
            raise ValueError(a.stdout)
    # Later routes delegate to earlier ones, so use inventory order.
    return "\n".join([terms, *((bridge / f"{ns}.lean").read_text() for ns in REPLAY)])


def audit_replay(log):
    expected = sorted(f"{ns}.{name}" for ns, names in REPLAY.items() for name in names)
    actual = re.findall(
        r"^'(Replay\w+\.\w+)' (?:depends on axioms: \[propext(?:, Classical.choice)?(?:, Quot.sound)?\]|does not depend on any axioms)$",
        log,
        re.MULTILINE,
    )
    if sorted(actual) != expected:
        raise ValueError("incomplete or duplicate replay proofs")
    print(f"PASS {len(expected)} replay proofs")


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
            "VMEffects.lean",
            "VMCheckpoint.lean",
            "VMNested.lean",
            "VMCredit.lean",
            "VMRepeatPair.lean",
        )
    )
    edits = [None, *EDITS, None]
    for index, edit in enumerate(edits):
        lean, antt = programs(edit)
        final = index == len(edits) - 1
        if final:
            proofs += "\n" + replay_terms(d, project, lean)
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
        if final:
            audit_replay(b.stdout)
        print(b.stdout)
    print("PASS 291 VM decision maps, thirty-one shared mutants rejected and restored")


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
