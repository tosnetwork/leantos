"""Exercise fail-closed decisions without the private corpus."""

import hashlib
import json
import os
import re
import tempfile
from pathlib import Path
from unittest.mock import patch

import account_path
import action_cases
import address_cases
import api_stack
import arg_flow_cases
import begins_cases
import bit_store_cases
import bls_cases
import builder_cases
import catch_cases
import causal
import closure_cases
import commit_cases
import compare
import composition
import config_cases
import credit_cases
import credit_native
import credit_return
import custom_cases
import data_size_cases
import decision_map
import delivery
import dict_prefix_cases
import dict_read_cases
import dict_wire_cases
import dict_write_cases
import digest_cases
import division_cases
import exit_cases
import flow_cases
import footprint
import gas_cases
import global_cases
import immediate
import integer_load_cases
import integer_store_cases
import load_cases
import loop_flow_cases
import map_catalog
import metadata_cases
import meter_cases
import native_scope
import nested_cases
import open_cases
import page_cases
import param_cases
import push_cases
import queue_delta
import read_cases
import rebind
import recovery_archive
import recovery_boot
import recovery_cleanup
import recovery_close
import recovery_history
import recovery_lease
import recovery_queue
import recovery_receipts
import recovery_store
import ref_flow_cases
import refund
import refusal
import register_cases
import repeat_cases
import return_chain
import root_update
import runvm_cases
import settlement
import signature_cases
import slice_replay
import special_end_cases
import state_frame
import state_roots
import store_cases
import stored_tree
import successor
import throw_flow_cases
import tree_history
import value_flow
import var_cases
import vm_catalog
import vm_map
import vm_profiles
import window_cases
from full_evidence import (
    EXTENSION_PAIRS,
    GROUPS,
    REPEATED_COMMIT,
    STACK_METHODS,
    TARGETS,
    check_controls,
    check_cpp,
    check_main,
    compare_transfers,
    count_rows,
    validate,
)

from cells import admission, minimum, paths, payload, readback, readers


def fails(fn, *args):
    try:
        fn(*args)
    except (ValueError, FileNotFoundError) as e:
        print("EXPECTED REJECTION", e)
        return
    raise RuntimeError("unexpected success")


def check_map_catalog():
    # Include equal names across modules, repeat methods and overloads.
    first = Path("a/src/main.rt")
    second = Path("b/src/main.rt")
    f = "fn read(v: u32) {}\n"
    method = "impl Item {\n    fn read(v: u32) {}\n}\n"
    rows = map_catalog.inventory([(first, f + method), (second, f)])
    if set(rows) != {"a.read", "a.Item.read", "b.read"}:
        raise ValueError("lost qualified name")
    for source in (
        f + f,
        f + f.replace("u32", "u64"),
        method + method,
        f + "async fn hidden() {}",
        "pub fn misplaced() {}",
    ):
        fails(map_catalog.inventory, [(first, source)])
    fails(map_catalog.inventory, [(Path("a/src/new.rt"), f)])
    with patch.dict(map_catalog.EXTRA_PINS, fees="0" * 64):
        fails(lambda: list(map_catalog.catalog()))
    with patch.dict(map_catalog.relay_map.PINS, {"relay/specs/Lib.antt": "0" * 64}):
        fails(lambda: list(map_catalog.catalog()))
    with patch.dict(map_catalog.DECISIONS, {"validator.vote": "absent"}):
        fails(lambda: list(map_catalog.catalog()))
    bridge = (map_catalog.ROOT / "BRIDGE.md").read_text()
    row = next(
        line for line in bridge.splitlines() if line.startswith("| validator.vote |")
    )
    fails(map_catalog.descriptions, bridge + "\n" + row, "")
    with patch.object(map_catalog, "descriptions", return_value={}):
        fails(lambda: list(map_catalog.catalog()))
    decisions = map_catalog.decision_map
    with patch.object(decisions, "PAYMENT_SOURCE", "0" * 64):
        fails(lambda: list(map_catalog.catalog()))
    with patch.object(decisions, "PAYMENT_REPORTS", ("missing",)):
        fails(lambda: list(map_catalog.catalog()))
    reports = [
        f"'Pay.{name}' does not depend on any axioms"
        for name in decisions.PAYMENT_REPORTS
    ]
    decisions.check_payments("\n".join(reports))
    for altered in (
        reports[:-1],
        reports + reports[:1],
        ["'Pay.extra' depends on axioms: [propext]"] + reports,
    ):
        fails(decisions.check_payments, "\n".join(altered))
    with patch.dict(decisions.COMMAND_PINS, driver="0" * 64):
        fails(lambda: list(map_catalog.catalog()))
    with patch.dict(
        decisions.COMMANDS, {"replay.votes": ("VoteDriver", ["unknown"], "", "")}
    ):
        fails(lambda: list(map_catalog.catalog()))
    with patch.object(decisions, "COMMAND_MODULES", ("CommitteeDriver", "VoteDriver")):
        fails(lambda: list(map_catalog.catalog()))
    with patch.dict(decisions.COMMAND_PINS, restart_replay="0" * 64):
        fails(lambda: list(map_catalog.catalog()))
    with patch.dict(
        decisions.COMMANDS,
        {"restart_replay.main": ("RestartDriver", ["missing"], "", "")},
    ):
        fails(lambda: list(map_catalog.catalog()))
    commands = [
        f"'{ns}.{name}' does not depend on any axioms"
        for ns, names, _, _ in decisions.COMMANDS.values()
        for name in names
    ]
    decisions.check_commands("\n".join(commands))
    for altered in (
        commands[:-1],
        commands + commands[:1],
        ["'VoteDriver.extra' depends on axioms: [propext]"] + commands,
        [commands[0].split("' ")[0] + "' depends on axioms: [sorryAx]"] + commands[1:],
    ):
        fails(decisions.check_commands, "\n".join(altered))
    list(map_catalog.catalog())
    with patch.object(decisions, "POOL_DRIVER_SOURCE", "0" * 64):
        fails(lambda: list(map_catalog.catalog()))
    with patch.object(decisions, "POOL_REPORTS", ("missing",)):
        fails(lambda: list(map_catalog.catalog()))
    fails(
        decisions.check_driver, "\n".join(reports), "PoolDrive", decisions.POOL_REPORTS
    )
    for name in decisions.TRANSFER_PINS:
        with patch.dict(decisions.TRANSFER_PINS, {name: "0" * 64}):
            fails(lambda: list(map_catalog.catalog()))
    for ns in decisions.TRANSFER_REPORTS:
        with patch.dict(decisions.TRANSFER_REPORTS, {ns: ["missing"]}):
            fails(lambda: list(map_catalog.catalog()))
    fails(decisions.check_transfer, "\n".join(commands))
    replay = map_catalog.replay_reports
    for key, (module, _, domain, output) in replay.COMMANDS.items():
        with patch.dict(replay.COMMANDS, {key: (module, "0" * 64, domain, output)}):
            fails(lambda: list(map_catalog.catalog()))
        with patch.dict(replay.REPORTS, {module: ("missing",)}):
            fails(lambda: list(map_catalog.catalog()))
        actual = [module + "." + name for name in replay.REPORTS[module]]
        replay.check(module, actual)
        for altered in (actual[:-1], actual + actual[:1], actual + ["extra"]):
            fails(replay.check, module, altered)
    list(map_catalog.catalog())
    links = map_catalog.driver_links
    original = links.read

    def altered(path, old, new):
        before = original(path)
        if before.count(old) != 1:
            raise ValueError("review driver control " + old)

        def edited(file):
            return before.replace(old, new) if file == path else original(file)

        with patch.object(links, "read", edited):
            fails(lambda: list(map_catalog.catalog()))

    with patch.dict(links.PINS, {"block_replay/src/main.rt": "0" * 64}):
        fails(lambda: list(map_catalog.catalog()))
    altered(
        "check/bridge/DriverLinks.tsv",
        "cells_replay/src/main.rt:3\t",
        "cells_replay/src/main.rt:4\t",
    )
    altered(
        "check/bridge/ReplayLoops.lean",
        "namespace ReplayLoops",
        "namespace ReplayCheckpoint",
    )
    altered(
        "check/bridge/ReplayLoops.lean", "#print axioms ReplayLoops.nestedExact", ""
    )
    altered("check/compound/run.py", "#print axioms {x}", "missing {x}")
    altered("check/extensions/run.py", "#print axioms ", "missing ")
    altered("check/compound/run.py", "copyExact", "swapExact")
    altered(
        "check/bridge/DriverSites.tsv",
        "check/block/BlockCommand.lean:144",
        "check/block/BlockCommand.lean:145",
    )
    with patch.dict(links.REPLAY, {"ReplayCalls": []}):
        fails(lambda: list(map_catalog.catalog()))
    # Both names exist, share their last component and use the same gate.
    p = "check/bridge/DriverLinks.tsv"
    before = original(p)
    changed = (
        before.replace("ReplayCheckpoint.nestedExact", "TEMP")
        .replace("ReplayLoops.nestedExact", "ReplayCheckpoint.nestedExact")
        .replace("TEMP", "ReplayLoops.nestedExact")
    )
    with patch.object(links, "read", lambda f: changed if f == p else original(f)):
        fails(lambda: list(map_catalog.catalog()))
    list(map_catalog.catalog())
    methods = links.stack_contracts
    with patch.object(methods, "PIN", "0" * 64):
        fails(lambda: list(map_catalog.catalog()))
    with patch.object(methods, "REPORTS", methods.REPORTS[:-1]):
        fails(lambda: list(map_catalog.catalog()))
    with patch.dict(
        methods.METHODS,
        {"tvm_replay.Stack.copy": methods.METHODS["tvm_replay.Stack.swap"]},
    ):
        fails(lambda: list(map_catalog.catalog()))
    list(map_catalog.catalog())
    conversion = links.byte_contracts
    with patch.object(conversion, "PIN", "0" * 64):
        fails(lambda: list(map_catalog.catalog()))
    with patch.object(conversion, "REPORTS", conversion.REPORTS[:-1]):
        fails(lambda: list(map_catalog.catalog()))
    with patch.dict(
        conversion.METHODS,
        {"cells_replay.emit": conversion.METHODS["cells_replay.word"]},
    ):
        fails(lambda: list(map_catalog.catalog()))
    list(map_catalog.catalog())
    print("PASS mapping inventory 60 controls rejected and restored")


check_map_catalog()


def check_returns():
    m = return_chain
    receipt = m.RECEIPT
    m.validate(receipt)
    for text in ("", receipt + "0", receipt + "\n" + receipt):
        fails(m.validate, text)
    row = [(800, b"")]
    original = "0 1 26 26 0 26 0 25 14 26 1 26"
    for altered in (
        "1" + original[1:],
        original + " 0",
        original.replace("25 14", "24 14"),
        original.replace("14 26 1", "14 25 1"),
        original.replace("25 14", "25 0"),
        original[:-1],
        original.replace(" 1 26 ", " 1 27 "),
        original.replace(" 0 26 0 ", " 0 26 1 "),
    ):
        fails(m.collect, row, [altered])
    if m.collect(row, [original]) != (
        [(26, b""), (25, b"")],
        [(0, 26, True, []), (-14, 26, False, ["26"])],
    ):
        raise ValueError("return representative")
    transfer = ((0, 1, ()), 100)
    block = (25, bytes.fromhex("93db3079d8db3079"))
    for value in [(0, 80, [7, 9]), (0, 82, [7, 8]), (1, 82, [7, 9])]:
        fails(m.compose, {transfer: value}, block)
    for value in [(1, 36, [36]), (14, 36, [18])]:
        fails(m.compose, {transfer: (0, 82, [7, 9]), ((0, 1, ()), 25): value}, block)
    if m.compose(
        {transfer: (0, 82, [7, 9]), ((0, 1, ()), 25): (14, 36, [36])}, block
    ) != (-14, 36, False, ["36"]):
        raise ValueError("return entry")
    print("PASS nested returns 16 refusals")


check_returns()


def check_credit_returns():
    m = credit_return
    m.validate(m.RECEIPT)
    for text in ("", m.RECEIPT + "0", m.RECEIPT + "\n" + m.RECEIPT):
        fails(m.validate, text)
    block = (1, 0, 26, 10000, bytes.fromhex("db3079"))
    target = m.compose(block, {block[:4]: (52, 1, 26, 26)}, {})
    fields = [0, *target]
    for i in range(len(fields)):
        tmp = fields.copy()
        tmp[i] += 1
        fails(m.outcome, 0, " ".join(map(str, tmp)), target)
    if m.outcome(0, " ".join(map(str, fields)), target) != (-14, 52, True, ["52"]):
        raise ValueError("credit denial")
    initial = (0, 1, 26, 77, bytes.fromhex("db3079"))
    if m.compose(
        initial, {initial[:4]: (78, 1, 0, 77)}, {((2, 0, ()), 25): (14, 26, [26])}
    ) != (14, 78, 0, 77, 1, 78):
        raise ValueError("credit absolute exhaustion")
    print("PASS credit returns 10 refusals")


check_credit_returns()


def check_api_stack():
    m = api_stack
    m.validate(m.RECEIPT)
    for text in ("", m.RECEIPT + "x", m.RECEIPT + "\n" + m.RECEIPT):
        fails(m.validate, text)
    for mode, width in ((3, 1), (1, -1), (2, 9)):
        fails(m.sentinels, mode, width)
    row = [1, 800, 0, 76, 5, 4, 0, 2041, 0, 0, 0, 0, 0, 0, 0, 32, 1, 0, 0, 0, 0]
    for pos, value in ((0, 3), (4, 4), (5, 3), (6, -1), (6, 9), (7, 2042), (7, 2045)):
        tmp = row.copy()
        tmp[pos] = value
        fails(m.inspect_fields, " ".join(map(str, tmp)))
    if m.inspect_fields(" ".join(map(str, row))) != (
        2041,
        (0, 0, 0, 0, 800),
        1,
        0,
        76,
        [0, 0, 0, 32],
        [],
        [1, 0, 0, 0, 0],
    ):
        raise ValueError("API field order")
    if len(m.sentinels(2, 0)) != 255 or m.sentinels(1, 2) != ["null", "-41", "42"]:
        raise ValueError("API stack markers")
    example = (2041, (0, 0, 0, 0, 800), 1)
    for rows in (
        [],
        [(2041, (10, 0, 0, 0, 0), 1)],
        [(2041, (0, 0, 0, 0, 0), 0)],
        [(2041, (0, 0, 0, 0, 799), 2)],
        [example, example],
    ):
        fails(m.check_budget_sets, rows)
    print("PASS API stacks 18 refusals")


check_api_stack()


def check_meters():
    m = meter_cases
    receipts = [
        m.RECEIPT,
        *[line for line in GROUPS["proofs"] if " budget representatives " in line],
    ]
    if len(receipts) != 5:
        raise ValueError("budget marker inventory")
    text = "\n".join(receipts)
    for receipt in receipts:
        fails(m.validate, text.replace(receipt, ""))
        fails(m.validate, text + "\n" + receipt)
        fails(m.validate, text.replace(receipt, receipt + "1"))
    m.validate(text)
    for fees in ([], [34, -1, 5], [34, 100000, 5], [35, 500, 5], [34, 500, 50]):
        fails(m.boundaries, 2044, (0, 0), 100000, fees)
    if m.boundaries(2044, (0, 0), 100000, [34, 500, 5]) != [
        539,
        33,
        538,
        534,
        539,
        0,
        100000,
    ]:
        raise ValueError("partial extension boundary")
    for i, (module, _, cap) in enumerate(m.FAMILIES, 2041):
        with patch.object(m, "select", return_value=[]):
            fails(m.cases, Path("."), i, module, cap)
    print("PASS public API budgets 24 refusals")


check_meters()


def check_vm_profiles():
    p = vm_profiles
    rows = p.profiles()
    p.check(rows, rows)
    for bad in (rows[:-1], rows + rows[:1], rows[::-1], [rows[0], *rows[:-1]]):
        fails(p.check, bad, rows)
    for bad in ("", p.RECEIPT + "0", p.RECEIPT + "\n" + p.RECEIPT):
        fails(p.validate, bad)
    p.validate(p.RECEIPT)
    ranges = p.coverage()
    ctx = json.loads(digest_cases.request((0, 0, 0, 0, 800), 16))
    if p.decode(dict(ctx), 16, "digest_cases", 0, ranges) != "f81000":
        raise ValueError("profile seed")
    for v, k in ((17, 0), (16, 1), (16, 8)):
        fails(p.decode, dict(ctx), v, "digest_cases", k, ranges)
    fails(p.decode, {**ctx, "code": ""}, 16, "digest_cases", 0, ranges)
    good = {"exit_code": 0}
    old = {"exit_code": 8}
    other = {"exit_code": -14}
    p.compare("cf2300", "special_end_cases", old, good, old, old)
    p.compare("cf2300", "special_end_cases", other, good, other, good)
    for c, r in ((old, good), (good, good), (old, other)):
        fails(p.compare, "cf2300", "special_end_cases", old, good, c, r)
    fails(p.compare, "cf2300", "special_end_cases", other, good, other, other)
    fails(p.compare, "cf2300", "special_end_cases", good, good, good, good)
    fails(p.compare, "f81000", "digest_cases", good, other, good, other)
    fails(p.compare, "f81000", "digest_cases", good, good, other, other)
    with (
        patch.object(p, "tree", return_value="tree"),
        patch.object(p, "run", return_value=b"block/src/cell/builder.rs"),
    ):
        fails(p.tools, "tos", "rtos")
    with (
        tempfile.TemporaryDirectory() as tmp,
        patch.object(p, "tree", return_value="tree"),
        patch.object(p, "run", return_value=b""),
        patch.dict(os.environ, LEANTOS_MAIN_TOOLS=tmp),
    ):
        path = Path(tmp) / p.BUILD
        path.mkdir()
        (path / "conformance").write_bytes(b"wrong VM")
        fails(p.tools, "tos", "rtos")
    print("PASS CP0 profile controls 20 refusals")


check_vm_profiles()


def check_vm_catalog():
    native = GROUPS["native"]
    table = (vm_catalog.HERE / "families.tsv").read_text()
    source = (vm_catalog.HERE / "Machine.lean").read_text()
    coverage = (vm_catalog.HERE / "coverage.tsv").read_text()
    log = "\n".join(native) + "\nExit status: 0\n"
    log += (
        "\n".join(
            (s + " pair") if s.startswith("PASS CP0 756 ") else s
            for s in GROUPS["proofs"]
        )
        + "\n"
    )
    record = next(s for s in native if s.startswith("PASS slice BLS API calls "))
    gap = next(s for s in native if s.startswith("OPEN CLEVEL "))
    for bad in (
        log.replace(record, ""),
        log + record + "\n",
        log.replace(gap, ""),
        log.replace(vm_profiles.RECEIPT, ""),
        log.replace(record, record + "0"),
        log.replace("Exit status: 0", "Exit status: 1"),
    ):
        fails(vm_catalog.receipts, native, bad)
    for model in (
        "PASS slice BLS API rows 770",
        "PASS slice CLEVEL model rows 4",
        "19086 compound",
    ):
        fails(vm_catalog.catalog, native, log.replace(model, "changed"))
    for before, after in (
        ("ext_budget", "ext_other"),
        ("bls_cases", "other_cases"),
        ("\tBLS API\t24", "\tBLS API\t23"),
        ("\tBLS API\tpublic BLS", "\tmissing\tpublic BLS"),
    ):
        fails(vm_catalog.catalog, native, log, table.replace(before, after))
    for before, after in (
        ("CLEVEL native gap", "CLEVEL"),
        ("f93000\tf93001", "f93000\tf93002"),
    ):
        fails(vm_catalog.catalog, native, log, table, coverage.replace(before, after))
    fails(
        vm_catalog.proofs,
        source.replace("#print axioms Machine.short", "#print axioms Machine.dispatch"),
    )
    vm_catalog.catalog(native, log)
    print("PASS CP0 catalog 16 controls rejected and restored")


check_vm_catalog()


def check_checkpoints():
    obs = commit_cases.observation
    before = (3, 0, 0, 0, 237)
    after = (3, 0, 0, 0, 238)
    obs(before, 14, 238, [1, 2, 238])
    obs(after, 14, 264, [3, 2, 264])
    fails(obs, before, 14, 238, [3, 2, 238])
    fails(obs, after, 14, 264, [1, 2, 264])
    fails(obs, after, 14, 263, [3, 2, 263])
    fails(obs, (3, 0, 1, 1, 400), 16, 366, [3, 4, 0])
    fails(obs, (3, 1, 1, 1, 400), 16, 366, [3, 2, 0])
    fails(obs, (3, 0, 0, 0, 292), 0, 292, [3, 4])
    roots = {"c4_hash": commit_cases.digest(3), "c5_hash": commit_cases.digest(2)}
    commit_cases.roots(after, None, roots)
    for key in roots:
        fails(commit_cases.roots, after, None, {**roots, key: None})
    print("PASS checkpoint comparison controls restored")


check_checkpoints()


def check_nested():
    obs = nested_cases.observation
    if (
        obs((2, 11, 352), 14, 352, [0])[0] != 14
        or obs((2, 11, 351), 14, 352, [352])[0] != -14
    ):
        raise ValueError("nested TRY exit classification")
    fails(obs, (2, 11, 352), 14, 352, [352])
    fails(obs, (2, 11, 351), 14, 352, [0])
    fails(obs, (2, 3, 1000), 0, 322, [0, 11, 4, 5])
    fails(obs, (2, 3, 1000), 0, 322, [100, 101, 0, 12, 4, 5])
    fails(obs, (4, 255, 1000), 18, 636, [0])
    fails(obs, (4, 255, 1000), 17, 644, [0])
    print("PASS nested comparison controls restored")


check_nested()


def check_credit():
    obs = credit_cases.observation
    obs((1, 1, 0, 83, 10000), 0, 83, [1, 83, 83, 78])
    fails(obs, (1, 1, 0, 83, 10000), 0, 83, [1, 0, 83, 78])
    fails(obs, (1, 0, 0, 51, 10000), 0, 83, [1, 0, 10000, 78])
    fails(obs, (1, 0, 0, 52, 10000), 14, 52, [1, 52, 52, 52])
    fails(obs, (1, 53, 0, 128, 10000), 14, 52, [1, 0, 51, 52])
    fails(obs, (1, 54, 0, 128, 10000), 14, 78, [1, 0, 180, 78])
    fails(obs, (0, 1, 1, 26, 10000), 16, 128, [0, 0, 10000, 0])
    fails(obs, (0, 0, 0, 26, 26), 0, 83, [1, 0, 10000, 78])
    print("PASS credit comparison controls restored")


check_credit()


def check_repeats():
    obs = repeat_cases.observation
    obs((0, 0, 3, 1, 2, 4096), 1, 134, [100, 43])
    fails(obs, (0, 0, 3, 1, 2, 4096), 0, 134, [100, 43, 9])
    fails(obs, (0, 1, 3, 1, 2, 4096), 0, 317, [100, 43, 9])
    fails(obs, (1, 0, 3, 1, 2, 4096), 0, 165, [100, 46, 9])
    fails(obs, (1, 1, 2, 2, 2, 4096), 0, 182, [100, 42, 9])
    fails(obs, (0, 1, 2, 0, 1, 4096), 11, 144, [0])
    fails(obs, (1, 1, 2, 5, 0, 4096), 0, 67, [100, 43, 9])
    fails(obs, (0, 1, 0, 10, 2**31 - 1, 4096), 14, 4097, [4097])
    print("PASS repeat pair comparison controls restored")


check_repeats()


def check_gas_fields():
    rows = [(1, 1, 0, 83, 10000), (1, 54, 0, 128, 10000)]
    output = b"83 0 83 0 83\n0 52 52 -26 78\n"
    check = credit_native.check
    fails(check, [], b"")
    fails(check, rows, output.splitlines()[0])
    fails(check, rows, output + output)
    fails(check, rows, output.replace(b"-26 ", b""))
    for field in range(5):
        changed = output.splitlines()[1].split()
        changed[field] = b"77"
        if check(rows, output.splitlines()[0] + b"\n" + b" ".join(changed)) is None:
            raise ValueError("gas field comparison")
    if check(rows, output) is not None:
        raise ValueError("gas comparison restoration")
    print("PASS gas field comparisons restored")


check_gas_fields()


def check_decisions():
    # Run the source and declaration checks before the controlled kernel run.
    for module in decision_map.FUNCTIONS:
        decision_map.programs(module)
    with patch.dict(decision_map.PINS, cells="0" * 64):
        fails(decision_map.programs, "cells")
    with patch.dict(decision_map.FUNCTIONS, cells=decision_map.FUNCTIONS["cells"][:-1]):
        fails(decision_map.programs, "cells")
    decision_map.programs("cells")
    with patch.object(vm_map, "PIN", "0" * 64):
        fails(vm_map.programs)
    with patch.object(vm_map, "SPEC", vm_map.SPEC[:-1]):
        fails(vm_map.programs)
    with patch.object(vm_map, "PROOFS", {"decode": "decode"}):
        fails(vm_map.programs)
    vm_map.programs()
    print("PASS decision sources and declarations restored")


check_decisions()


def check_recovery_snapshots():
    receipts = recovery_receipts
    key = next(iter(native_scope.BUILDS))
    with (
        patch.object(receipts, "reviewed", return_value=True),
        patch.object(receipts, "tree", return_value=key),
        patch.object(receipts, "tos_tree", return_value="unintegrated"),
    ):
        frozen = receipts.manifest("cpp", native_scope.RUST_BASE)
        third = receipts.manifest("cpp", "rust")
        with patch.object(receipts, "tos_tree", return_value=compare.SEND_BASE[0]):
            fourth = receipts.manifest("cpp", "rust")
    if (
        frozen != list(receipts.FROZEN)
        or third
        != frozen + [("main-rust", native_scope.BUILDS[key]["block_conformance"])]
        or fourth
        != third
        + [
            (
                "main-cpp",
                native_scope.cpp_build(compare.SEND_BASE[0])[1]["conformance-ref-cli"],
            )
        ]
    ):
        raise ValueError("wrong recovery engine selection")
    with patch.object(receipts, "reviewed", return_value=False):
        fails(receipts.manifest, "cpp", "rust")
    checkpoints = receipts.CHECKPOINTS
    if len(checkpoints) != 11 or len(set(checkpoints)) != 11:
        raise ValueError("wrong recovery inventory")
    lines = [
        f"Recovery snapshot {label} {sha} {row}"
        for label, sha in fourth
        for row in checkpoints
    ]
    for engines in [frozen, third, fourth]:
        selected = lines[: 11 * len(engines)]
        log = "\n".join(selected)
        for bad in (
            selected[:-1],
            selected + [selected[-1]],
            selected[11:],
            [selected[1], selected[0], *selected[2:]],
            [selected[0].replace("frozen-cpp", "main-cpp"), *selected[1:]],
            [selected[0].replace(frozen[0][1], frozen[1][1]), *selected[1:]],
            [*selected[:-1], selected[-1] + "0"],
        ):
            fails(receipts.validate, "\n".join(bad), engines)
        receipts.validate(log, engines)
        transcripts = [successor.marker(*engine) for engine in engines]
        for bad in (
            transcripts[:-1],
            transcripts + [transcripts[-1]],
            [transcripts[1], transcripts[0], *transcripts[2:]],
            [transcripts[0].replace(frozen[0][1], frozen[1][1]), *transcripts[1:]],
            [transcripts[0].replace("26 refusals", "25 refusals"), *transcripts[1:]],
            [*transcripts[:-1], transcripts[-1] + "0"],
        ):
            fails(successor.validate, "\n".join(bad), engines)
        successor.validate("\n".join(transcripts), engines)
        histories = [tree_history.marker(*engine) for engine in engines]
        for bad in (
            histories[:-1],
            histories + [histories[-1]],
            [histories[1], histories[0], *histories[2:]],
            [histories[0].replace(frozen[0][1], frozen[1][1]), *histories[1:]],
            [histories[0].replace("319 edits", "318 edits"), *histories[1:]],
            [*histories[:-1], histories[-1] + "0"],
        ):
            fails(tree_history.validate, "\n".join(bad), engines)
        tree_history.validate("\n".join(histories), engines)
        stored = [stored_tree.marker(*engine) for engine in engines]
        for bad in (
            stored[:-1],
            stored + [stored[-1]],
            [stored[1], stored[0], *stored[2:]],
            [stored[0].replace(frozen[0][1], frozen[1][1]), *stored[1:]],
            [stored[0].replace("319 links", "318 links"), *stored[1:]],
            [*stored[:-1], stored[-1] + "0"],
        ):
            fails(stored_tree.validate, "\n".join(bad), engines)
        stored_tree.validate("\n".join(stored), engines)
        packets = [state_frame.marker(*engine) for engine in engines]
        for bad in (
            packets[:-1],
            packets + [packets[-1]],
            [packets[1], packets[0], *packets[2:]],
            [packets[0].replace(frozen[0][1], frozen[1][1]), *packets[1:]],
            [packets[0].replace("366 frames", "365 frames"), *packets[1:]],
            [*packets[:-1], packets[-1] + "0"],
        ):
            fails(state_frame.validate, "\n".join(bad), engines)
        state_frame.validate("\n".join(packets), engines)
        joint = [composition.marker(*engine) for engine in engines]
        for bad in (
            joint[:-1],
            joint + [joint[-1]],
            [joint[1], joint[0], *joint[2:]],
            [joint[0].replace(frozen[0][1], frozen[1][1]), *joint[1:]],
            [joint[0].replace("366 blocks", "365 blocks"), *joint[1:]],
            [*joint[:-1], joint[-1] + "0"],
        ):
            fails(composition.validate, "\n".join(bad), engines)
        composition.validate("\n".join(joint), engines)
        packet = (b"graph", b"bytes", b"rows")
        state_frame.check(None, packet, packet)
        for i in range(3):
            bad = list(packet)
            bad[i] = bad[i][:-1]
            fails(state_frame.check, None, tuple(bad), packet)
        frames = ["abcd", "efgh"]
        for bad in [
            {"done": "-1"},
            {"done": "3"},
            {"done": "1"},
            {"done": "1", "tree.0": "abc"},
            {"done": "1", "tree.0": "abce"},
            {"done": "1", "tree.0": "abcd", "tree.1": "efgh"},
        ]:
            fails(stored_tree.checkpoint, bad, frames)
        if stored_tree.checkpoint(
            {"done": "2", "tree.0": "abcd", "tree.1": "efgh"}, frames
        ) != ({"done": "2"}, frames):
            raise ValueError("stored tree control")
        with patch.object(root_update, "tree", return_value=key):
            updates = [
                root_update.marker(
                    label, digest, root_update.codec(label, digest, "rust")
                )
                for label, digest in engines
            ]
            for bad in (
                updates[:-1],
                updates + [updates[-1]],
                [updates[1], updates[0], *updates[2:]],
                [updates[0].replace("366 blocks", "365 blocks"), *updates[1:]],
                [
                    updates[0],
                    updates[1].replace(
                        root_update.codec("frozen-rust", "", "rust"), "0" * 64
                    ),
                    *updates[2:],
                ],
                [*updates[:-1], updates[-1] + "0"],
            ):
                fails(root_update.validate, "\n".join(bad), engines, "rust")
            root_update.validate("\n".join(updates), engines, "rust")
            paired = [
                (label, sha, root_update.codec(label, sha, "rust"))
                for label, sha in engines
            ]
            cells = [causal.marker(*entry) for entry in paired]
            for bad in (
                cells[:-1],
                cells + [cells[-1]],
                cells[::-1],
                [cells[0].replace("576 transactions", "575 transactions"), *cells[1:]],
                [*cells[:-1], cells[-1] + "0"],
            ):
                fails(causal.validate, "\n".join(bad), paired)
            causal.validate("\n".join(cells), paired)
            flows = [value_flow.marker(*entry) for entry in paired]
            for bad in (
                flows[:-1],
                flows + [flows[-1]],
                flows[::-1],
                [flows[0].replace("11 returns", "10 returns"), *flows[1:]],
                [*flows[:-1], flows[-1] + "0"],
            ):
                fails(value_flow.validate, "\n".join(bad), paired)
            value_flow.validate("\n".join(flows), paired)
            refunds = [refund.marker(*entry) for entry in paired]
            for bad in (
                refunds[:-1],
                refunds + [refunds[-1]],
                refunds[::-1],
                [refunds[0].replace("12 accounts", "11 accounts"), *refunds[1:]],
                [*refunds[:-1], refunds[-1] + "0"],
            ):
                fails(refund.validate, "\n".join(bad), paired)
            refund.validate("\n".join(refunds), paired)
            accounts = [account_path.marker(*entry) for entry in paired]
            for bad in (
                accounts[:-1],
                accounts + [accounts[-1]],
                accounts[::-1],
                [accounts[0].replace("994 endpoints", "993 endpoints"), *accounts[1:]],
                [*accounts[:-1], accounts[-1] + "0"],
            ):
                fails(account_path.validate, "\n".join(bad), paired)
            account_path.validate("\n".join(accounts), paired)
            dictionaries = [settlement.marker(*entry) for entry in paired]
            for bad in (
                dictionaries[:-1],
                dictionaries + [dictionaries[-1]],
                dictionaries[::-1],
                [
                    dictionaries[0].replace(
                        "732 account dictionaries", "731 account dictionaries"
                    ),
                    *dictionaries[1:],
                ],
                [*dictionaries[:-1], dictionaries[-1] + "0"],
            ):
                fails(settlement.validate, "\n".join(bad), paired)
            settlement.validate("\n".join(dictionaries), paired)
            subtrees = [footprint.marker(*entry) for entry in paired]
            for bad in (
                subtrees[:-1],
                subtrees + [subtrees[-1]],
                subtrees[::-1],
                [
                    subtrees[0].replace("2658 subtree roots", "2657 subtree roots"),
                    *subtrees[1:],
                ],
                [*subtrees[:-1], subtrees[-1] + "0"],
            ):
                fails(footprint.validate, "\n".join(bad), paired)
            footprint.validate("\n".join(subtrees), paired)
            anchors = [state_roots.marker(*entry) for entry in paired]
            for bad in (
                anchors[:-1],
                anchors + [anchors[-1]],
                anchors[::-1],
                [
                    anchors[0].replace("2698 pruned anchors", "2697 pruned anchors"),
                    *anchors[1:],
                ],
                [*anchors[:-1], anchors[-1] + "0"],
            ):
                fails(state_roots.validate, "\n".join(bad), paired)
            state_roots.validate("\n".join(anchors), paired)
            rebuilt = [rebind.marker(*entry) for entry in paired]
            for bad in (
                rebuilt[:-1],
                rebuilt + [rebuilt[-1]],
                rebuilt[::-1],
                [
                    rebuilt[0].replace("366 rebuilt proofs", "365 rebuilt proofs"),
                    *rebuilt[1:],
                ],
                [*rebuilt[:-1], rebuilt[-1] + "0"],
            ):
                fails(rebind.validate, "\n".join(bad), paired)
            rebind.validate("\n".join(rebuilt), paired)
            diagnosed = [refusal.marker(*entry) for entry in paired]
            for bad in (
                diagnosed[:-1],
                diagnosed + [diagnosed[-1]],
                diagnosed[::-1],
                [
                    diagnosed[0].replace("164 cells", "163 cells"),
                    *diagnosed[1:],
                ],
                [*diagnosed[:-1], diagnosed[-1] + "0"],
            ):
                fails(refusal.validate, "\n".join(bad), paired)
            refusal.validate("\n".join(diagnosed), paired)
            deliveries = [immediate.marker(*entry) for entry in paired]
            for bad in (
                deliveries[:-1],
                deliveries + [deliveries[-1]],
                deliveries[::-1],
                [
                    deliveries[0].replace("1434 cells", "1433 cells"),
                    *deliveries[1:],
                ],
                [*deliveries[:-1], deliveries[-1] + "0"],
            ):
                fails(immediate.validate, "\n".join(bad), paired)
            immediate.validate("\n".join(deliveries), paired)
            deltas = [queue_delta.marker(*entry) for entry in paired]
            for bad in (
                deltas[:-1],
                deltas + [deltas[-1]],
                deltas[::-1],
                [
                    deltas[0].replace("48 cells", "47 cells"),
                    *deltas[1:],
                ],
                [*deltas[:-1], deltas[-1] + "0"],
            ):
                fails(queue_delta.validate, "\n".join(bad), paired)
            queue_delta.validate("\n".join(deltas), paired)
            reports = [delivery.marker(*entry) for entry in paired]
            for bad in (
                reports[:-1],
                reports + [reports[-1]],
                reports[::-1],
                [
                    reports[0].replace("41 cells", "40 cells"),
                    *reports[1:],
                ],
                [*reports[:-1], reports[-1] + "0"],
            ):
                fails(delivery.validate, "\n".join(bad), paired)
            delivery.validate("\n".join(reports), paired)
    fails(receipts.publish, "frozen-cpp", frozen[0][1], ["wrong", *checkpoints[1:]])
    print("PASS recovery snapshot manifest controls restored")


check_recovery_snapshots()


def check_close():
    compare = recovery_close.compare
    states = [(1, 3, 0), (2, 16, 1), (2, 4, 3), (3, 8, 2)]
    for i, other in [(0, (0, 1, 3)), (1, (2, 4, 1)), (2, (2, 16, 3)), (3, (3, 8, 3))]:
        revised = states.copy()
        revised[i] = other
        fails(compare, states, revised)
    fails(compare, states, states[:-1])
    fails(compare, states, states + [states[-1]])
    compare(states, states)
    print("PASS outbox close controls restored")


check_close()


def check_lease():
    compare = recovery_lease.compare
    rows = [row for _, row in recovery_lease.outcomes(*recovery_lease.COLD)]
    expected = [
        (0, 3, 1, 1, 1, 0),
        (0, 2, 1, 1, 2, 0),
        (0, 2, 1, 1, 0, 1),
        (0, 0, 0, 1, 0, 0),
        (1, 3, 1, 2, 3, 0),
        (0, 2, 0, 2, 3, 0),
    ]
    compare(expected, rows)
    for i, row in enumerate(rows):
        for j in range(len(row)):
            changed = rows.copy()
            changed[i] = (*row[:j], row[j] + 1, *row[j + 1 :])
            fails(compare, expected, changed)
    fails(compare, expected, rows[:-1])
    fails(compare, expected, rows + [rows[-1]])
    compare(expected, rows)
    print("PASS lease 38 controls rejected and restored")


check_lease()


def check_cleanup():
    compare = recovery_cleanup.compare
    rows = [row for _, row in recovery_cleanup.outcomes(*recovery_cleanup.RETRY)]
    expected = [
        (0, 3, 1, 0, 1, 7),
        (1, 3, 2, 0, 1, 6),
        (2, 3, 3, 0, 2, 6),
        (3, 3, 4, 5, 3, 4),
        (0, 0, 4, 0, 3, 4),
        (4, 3, 5, 1, 3, 0),
        (0, 0, 5, 1, 3, 0),
        (0, 0, 5, 0, 3, 8),
    ]
    compare(expected, rows)
    for i, row in enumerate(rows):
        for j in range(len(row)):
            changed = rows.copy()
            changed[i] = (*row[:j], row[j] + 1, *row[j + 1 :])
            fails(compare, expected, changed)
    fails(compare, expected, rows[:-1])
    fails(compare, expected, rows + [rows[-1]])
    compare(expected, rows)
    print("PASS cleanup 50 controls rejected and restored")


check_cleanup()


def check_outbound():
    compare = recovery_queue.compare
    cases = [
        (95, 5, 100, 2000, 1, 2100, 800, 1000, 0, 0, 0, 1, 13),
        (95, 4, 100, 150, 1, 150, 101, 100, 0, 0, 0, 1, 4),
        (100, 0, 100, 150, 0, 150, 100, 100, 0, 1, 0, 1, 12),
        (1, 2**64 - 1, 2**64 - 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 7),
    ]
    clean = b"1 1 1 1 1\n0 0 0 0 0\n1 1 0 0 1\n1 0 1 0 0\n"
    rows = recovery_queue.pack(map(recovery_queue.decision, cases))
    compare(clean, rows)
    for i, byte in enumerate(rows):
        if byte in b"01":
            fails(compare, clean, rows[:i] + bytes([byte ^ 1]) + rows[i + 1 :])
    fails(compare, clean, rows[10:])
    fails(compare, clean, rows + rows[:10])
    fails(compare, clean, rows[10:] + rows[:10])
    compare(clean, rows)
    print("PASS outbound 23 controls rejected and restored")


check_outbound()


def check_joint():
    compare = recovery_store.compare_joint
    states = [(2, 3, 1, 12, 2, 2), (2, 3, 2, 12, 3, 2)]
    for i in range(6):
        changed = list(states[1])
        changed[i] += 1
        fails(compare, states, [states[0], tuple(changed)])
    fails(compare, states, states[:-1])
    fails(compare, states, states + [states[-1]])
    fails(compare, states, states[::-1])
    compare(states, states)
    print("PASS joint publication and claim controls restored")


check_joint()


def check_cursors():
    # A caught-up shard cannot advance beyond the committed master head.
    # The no-effect sentinel must be the full size, never the current head.
    cases = [
        (4, 2, 2, 1, 2, 3),
        (4, 3, 1, 0, 3, 3),
        (4, 3, 1, 1, 1, 1),
        (4, 3, 1, 1, 1, 3),
    ]
    clean = [(2, 2, 4), (4, 1, 4), (3, 1, 4), (3, 2, 1)]
    for i, wrong in enumerate(((2, 3, 2), (4, 4, 4), (3, 1, 3), (3, 2, 4))):
        changed = clean.copy()
        changed[i] = wrong
        fails(recovery_archive.compare, cases, changed)
    fails(recovery_archive.compare, cases, clean[:-1])
    fails(recovery_archive.compare, cases, clean + [clean[-1]])
    recovery_archive.compare(cases, clean)
    print("PASS recovery archive 6 controls rejected and restored")


check_cursors()


def check_storage():
    recovery_store.check_sources()
    for source in recovery_store.SOURCES:
        with patch.dict(recovery_store.SOURCES, {source: "0" * 64}):
            fails(recovery_store.check_sources)
    expected = {"sent": "1", "claimed.0": "7", "out.1": "7"}
    for bad in [
        {"sent": "0", "claimed.0": "7", "out.1": "7"},
        {"sent": "1", "claimed.0": "7"},
        {**expected, "out.0": "7"},
    ]:
        fails(recovery_store.verify, bad, expected)
    recovery_store.verify(expected, expected)
    recovery_store.check_sources()
    print("PASS recovery storage guards restored")


check_storage()


def check_windows():
    row = (0x22, 1000, 2, 8, 3, 4, 0, 0, 0)
    stack = window_cases.stack_values(row, 0, [7, 8, 3, 3])
    obs = [(0, 31, True, stack)]
    ok = {"exit_code": 0, "gas_used": 31, "committed": True, "stack": stack}
    moved = dict(ok, stack=[stack[0].rsplit(":", 1)[0] + ":0-0"])
    check = window_cases.check_results
    for bad in ([moved], [], [ok, ok], [ok, moved]):
        fails(check, 17, [row], [ok], bad, obs)
    # Even identical VM errors must disagree with the independent model.
    fails(check, 17, [row], [moved], [moved], obs)
    check(17, [row], [ok], [ok], obs)
    print("PASS window comparator restored")


def check_prefixes():
    row = (0, bytes.fromhex("D727"), [("10", 3), ("1", 1)], 1000)
    observe = begins_cases.observation
    expected = observe(row, 0, 31, [1, 2, 0, 3, -1])
    ok = dict(
        zip(("exit_code", "gas_used", "committed", "stack"), expected, strict=True)
    )
    for bad in ([1, 2, 1, 3, -1], [1, 2, 0, 3], [1, 2, 0, 3, 1]):
        fails(observe, row, 0, 31, bad)
    original = ok["stack"][0].replace(":1-2:", ":0-2:")
    wrong = dict(ok, stack=[original, "-1"])
    check = slice_replay.check_results
    for other in ([], [ok, ok], [wrong]):
        fails(check, 17, [row], [ok], other, [expected])
    fails(check, 17, [row], [wrong], [wrong], [expected])
    check(17, [row], [ok], [ok], [expected])
    print("PASS prefix comparator restored")


check_windows()
check_prefixes()


def check_reads():
    row = (0xD4, 31, ("01", 4), 0)
    observe = read_cases.observation
    expected = observe(row, 0, 23, [0, 0, 2, 1, 4])

    def result(stack):
        return {"exit_code": 0, "gas_used": 23, "committed": True, "stack": stack}

    ok = result(expected[3])
    fails(observe, row, 0, 23, [4, 0, 2, 1, 4])
    fails(observe, (0x4C, *row[1:]), 0, 31, [0, 0, 2, 1, 4])
    for wrong in (
        observe(row, 0, 23, [1, 0, 2, 1, 4])[3],
        observe(row, 0, 23, [0, 0, 2, 0, 4])[3],
        expected[3][::-1],
    ):
        other = result(wrong)
        fails(slice_replay.check_results, 16, [row], [other], [other], [expected])
    slice_replay.check_results(16, [row], [ok], [ok], [expected])
    print("PASS read comparator restored")


check_reads()


def check_loads():
    row = (0x1A, 31, 2, 7, 4, 6)
    observe = load_cases.observation
    values = [0, 3, 0, 0, 3, 7, 0, 4, -1]
    expected = observe(row, 0, 31, values)
    for bad in (
        values[:-1],
        values[:-1] + [0],
        values[:4] + [-1],
        values[:-2] + [5, -1],
    ):
        fails(observe, row, 0, 31, bad)
    for wrong in ([0, 3, 0, 4, *values[4:]], values[4:8] + values[:4] + [-1]):
        stack = observe(row, 0, 31, wrong)[3]
        other = {"exit_code": 0, "gas_used": 31, "committed": True, "stack": stack}
        fails(slice_replay.check_results, 17, [row], [other], [other], [expected])
    if observe((0x1B, 31, 2, 0, 4, 4), 0, 31, [0])[3] != ["0"]:
        raise ValueError("preload miss")
    print("PASS load comparator restored")


check_loads()


def check_integer_loads():
    row = (0x10, 31, ("1", 4), 0)
    observe = integer_load_cases.observation
    window = [0, 1, 0, 4]
    digits = [0] * 29 + [128, 0, 0, 0]
    expected = observe(row, 0, 31, window + digits)
    if expected[3][1] != "2147483648":
        raise ValueError("zero fill")
    for bad in (window + digits[1:], digits + window, window + digits + [0]):
        fails(observe, row, 0, 31, bad)
    for other in (digits[::-1], [0] * 33):
        stack = observe(row, 0, 31, window + other)[3]
        wrong = {"exit_code": 0, "gas_used": 31, "committed": True, "stack": stack}
        fails(slice_replay.check_results, 17, [row], [wrong], [wrong], [expected])
    print("PASS integer load comparator restored")


check_integer_loads()


def check_metadata():
    row = (0x66, 1000, 3, 4, (), 0)
    c = {"exit_code": 0, "gas_used": 31, "committed": True, "stack": ["3"]}
    rust = {**c, "stack": ["1"]}
    obs = (0, 31, True, ["3"])
    gap = metadata_cases.check_gap
    gap(17, row, c, rust, obs)
    fails(slice_replay.check_results, 17, [row], [c], [rust], [obs])
    fails(gap, 17, row, c, c, obs)
    fails(gap, 17, row, rust, rust, obs)
    fails(gap, 17, row, c, {**rust, "gas_used": 32}, obs)
    fails(gap, 17, row, c, rust, (0, 31, True, ["1"]))
    value = metadata_cases.observation
    for bad in ([0] * 31, [0] * 33, [0] * 31 + [256]):
        fails(value, (0x70,), 0, 31, bad)
    if value((0x68,), 0, 31, [128] + [0] * 31)[3] != [str(1 << 255)]:
        raise ValueError("unsigned hash")
    print("PASS metadata comparator restored")


check_metadata()


def check_open():
    row = (0x3B, 131, 3, "", 0, 8)
    c = {"exit_code": 0, "gas_used": 131, "committed": True, "stack": ["0"]}
    root = open_cases.encode("", 0, 8)[1].hex().upper()
    rust = {**c, "stack": ["cell:" + root, "0"]}
    obs = (0, 131, True, ["0"])
    gap = open_cases.check_gap
    gap(17, row, c, rust, obs)
    fails(slice_replay.check_results, 17, [row], [c], [rust], [obs])
    fails(gap, 17, row, c, c, obs)
    fails(gap, 17, row, rust, rust, obs)
    fails(gap, 17, row, c, {**rust, "stack": ["cell:" + "0" * 64, "0"]}, obs)
    fails(gap, 17, row, c, {**rust, "gas_used": 31}, obs)
    sample = (0xD5, 123, 2, "1", 1, 0)
    for bad in ([2, 1, 1, 0, 3], [2, 1, 1, 1], [3, 2, 1, 1, 1]):
        fails(open_cases.observation, sample, 0, 123, bad)
    fail = open_cases.observation(row, 0, 131, [0])
    if fail != obs:
        raise ValueError("quiet failure")
    print("PASS cell open comparator restored")


check_open()


def check_builder():
    observe = builder_cases.observation
    row = (0xCE, 1000, 3, 1022, 3, 1, 1)
    expected = observe(row, 0, 59, [1023, 4])
    for bad in ([1022, 4], [1023, 3], [1023, 4, 0]):
        fails(observe, row, 0, 59, bad)
    fails(observe, (0xCE, 1000, 3, 1023, 4, 1, 1), 0, 59, [1024, 5])
    for wrong in (observe((0xCE, 1000, 2, 1023, 4, 0, 0), 0, 59, [1023, 4])[3], ["0"]):
        out = {"exit_code": 0, "gas_used": 59, "committed": True, "stack": wrong}
        fails(slice_replay.check_results, 17, [row], [out], [out], [expected])
    fails(observe, row, 14, 54, [0])
    print("PASS builder comparator restored")


check_builder()


def check_stores():
    observe = store_cases.observation
    for op, gas, order in [(0x19, 139, [0, 1, -1]), (0x1D, 121, [1, 0, -1])]:
        row = (op, 1000, 3, 3, 4, 1, 1)
        expected = observe(row, 0, gas, order)
        fails(observe, row, 0, gas, [order[1], order[0], -1])
        fails(observe, row, 0, gas, order[:-1])
        cpp = {"exit_code": 0, "gas_used": gas, "committed": True, "stack": expected[3]}
        stack = expected[3].copy()
        stack[order.index(0)] = store_cases.builder(0, 0, store_cases.digest("", []))
        rust = {**cpp, "stack": stack}
        gap = store_cases.check_gap
        gap(17, row, cpp, rust, expected)
        fails(slice_replay.check_results, 17, [row], [cpp], [rust], [expected])
        fails(gap, 17, row, cpp, cpp, expected)
        fails(gap, 17, row, cpp, {**rust, "gas_used": gas + 1}, expected)
        fails(gap, 17, row, cpp, {**rust, "stack": stack[::-1]}, expected)
        fails(gap, 17, row, cpp, {**rust, "stack": stack + ["0"]}, expected)
    linked = (0x11, 1000, 3, 1023, 3, 12, 4)
    observe(linked, 0, 639, [3, 1023, 4])
    for bad in ([2, 1023, 4], [3, 1023, 3], [3, 1023, 4, 0]):
        fails(observe, linked, 0, 639, bad)
    fails(observe, linked, 14, 634, [0])
    print("PASS store comparator restored")


check_stores()


def check_integer_stores():
    observe = integer_store_cases.observation
    gap = integer_store_cases.check_gap
    for op, tag, n, x, status, other, gas in [
        (0xCA, 2, 1023, 128, 8, 5, 112),
        (0xCA, 5, 0, 0, 5, 4, 156),
        (0xCA, 5, 1023, 0, 8, 4, 156),
        (4, 2, 1023, 128, 0, 0, 85),
        (6, 5, 1023, 0, 0, 0, 147),
    ]:
        row = (op, 1000, tag, n, 1, 10, x)
        indices = [1, 0] if op == 6 else [0, 1]
        expected = observe(row, status, gas, [0] if status else [-1, *indices])
        cpp = {
            "exit_code": status,
            "gas_used": gas,
            "committed": not status,
            "stack": expected[3],
        }
        rust = {**cpp, "exit_code": other}
        if not status:
            rust["stack"] = cpp["stack"][:-1] + ["1"]
            fails(observe, row, 0, gas, [-1, *indices[::-1]])
            fails(observe, row, 0, gas, [-1])
        fails(slice_replay.check_results, 17, [row], [cpp], [rust], [expected])
        fails(gap, 17, row, cpp, cpp, expected)
        fails(gap, 17, row, cpp, {**rust, "gas_used": gas + 1}, expected)
        fails(gap, 17, row, cpp, {**rust, "stack": []}, expected)
        fails(gap, 17, (op, gas - 1, *row[2:]), cpp, rust, expected)
        gap(17, row, cpp, rust, expected)
    row = (4, 1000, 2, 0, 1, 3, -1)
    for bad in ([0, 1], [0, 2, 0], [0, 1, 1]):
        fails(observe, row, 0, 85, bad)
    observe(row, 0, 85, [0, 1, 0])
    print("PASS integer store comparator restored")


check_integer_stores()


def check_bit_stores():
    observe = bit_store_cases.observation
    gap = bit_store_cases.check_gap
    for k in (0x40, 0x41):
        for x in (1, 1026):
            row = (k, 94, 1, 0, 0, x, 0, 0, 0)
            expected = observe(row, 5, 94, [0])
            cpp = {"exit_code": 5, "gas_used": 94, "committed": False, "stack": ["0"]}
            rust = {**cpp, "exit_code": 7}
            fails(slice_replay.check_results, 17, [row], [cpp], [rust], [expected])
            for wrong in (
                cpp,
                {**rust, "gas_used": 93},
                {**rust, "stack": []},
                {**rust, "committed": True},
            ):
                fails(gap, 17, row, cpp, wrong, expected)
            for wrong_row in (
                (k, 93, *row[2:]),
                (0x42, *row[1:]),
                (k, 94, 2, *row[3:]),
                (k, 94, 1, 0, 0, 1025, 0, 0, 0),
            ):
                fails(gap, 17, wrong_row, cpp, rust, expected)
            gap(17, row, cpp, rust, expected)
    row = (0x80, 1000, 2, 1022, 3, 0, 1, 1, 3)
    for bad in ([0, 1], [1, 2], [1, 1, 1]):
        fails(observe, row, 0, 65, bad)
    fails(observe, row, 14, 60, [0])
    observe(row, 0, 65, [1, 1])
    print("PASS bit store comparator restored")


check_bit_stores()


def check_special_ends():
    probe = special_end_cases
    empty = hashlib.sha256(bytes(2)).hexdigest().upper()
    for data, refs in [(b"", 0), *(x for x in probe.valid() if x[1])]:
        b = probe.bits(data)
        row = (1000 if refs else 80, 4, 2, b[:-1] + "1" if refs else "", refs)
        cpp = {
            "exit_code": 8 if refs else -14,
            "gas_used": 630 if refs else 580,
            "committed": False,
            "stack": ["0" if refs else "580"],
            "steps": 5,
            "c4_hash": None,
            "c5_hash": None,
        }
        rust = (
            {
                **cpp,
                "exit_code": 0,
                "gas_used": 585,
                "stack": [probe.result_cell(row, 0)],
                "committed": True,
                "c4_hash": empty,
                "c5_hash": empty,
            }
            if refs
            else {**cpp, "steps": 6, "gas_used": 630, "stack": ["630"]}
        )
        expected = (
            probe.observation(row, 8, 630, [0])
            if refs
            else probe.observation(row, 14, 580, [580])
        )
        fails(slice_replay.check_results, 17, [row], [cpp], [rust], [expected])
        for field in rust:
            fails(probe.check_gap, 17, row, cpp, {**rust, field: "changed"}, expected)
            fails(probe.check_gap, 17, row, {**cpp, field: "changed"}, rust, expected)
        for wrong in (
            (row[0], 4, 1, row[3], refs),
            (1000 if refs else 580, 4, 2, b, refs),
        ):
            fails(probe.check_gap, 17, wrong, cpp, rust, expected)
        probe.check_gap(17, row, cpp, rust, expected)
    print("PASS ENDXC comparator restored")


check_special_ends()


def check_pushes():
    observe = push_cases.observation
    short = (bytes.fromhex("8b04"), 0, 27)
    window = observe(short, 0, 27, [3, 12, 13, 0])
    if not window[3][0].endswith(":12-13:0-0"):
        raise ValueError("slice range")
    for fields in ([3, 11, 13, 0], [3, 12, 16, 0], [3, 12, 11, 0], [3, 12, 13, 1], [0]):
        fails(observe, short, 0, 27, fields)
    fails(observe, short, 14, 22, [0])
    fails(observe, short, 6, 72, [72])
    cont = (bytes.fromhex("8e8188"), 1, 31)
    for fields in ([4, 0, 136], [4, 1, 112], [4, 1], [5, 256]):
        fails(observe, cont, 0, 31, fields)
    observe(cont, 0, 31, [4, 1, 136])
    call = (bytes.fromhex("8f028888d8"), 2, 1000)
    expected = observe(call, 0, 90, [5, 256, 257])
    swapped = observe(call, 0, 90, [5, 257, 256])
    for fields in ([5, 258], [5, 11], [5, -1]):
        fails(observe, call, 0, 90, fields)
    native = {"exit_code": 0, "gas_used": 90, "committed": True, "stack": expected[3]}
    fails(slice_replay.check_results, 17, [call], [native], [native], [swapped])
    slice_replay.check_results(17, [call], [native], [native], [expected])
    print("PASS data push comparator restored")


check_pushes()


def check_flows():
    obs = flow_cases.observation
    alt = (3, 0, (1,), 26)
    expected = obs(alt, 1, 26, [1])
    native = {"exit_code": 1, "gas_used": 26, "committed": True, "stack": ["1"]}
    for wrong in (obs(alt, 0, 26, [1]), obs(alt, 1, 26, [0]), obs(alt, 1, 25, [1])):
        fails(slice_replay.check_results, 17, [alt], [native], [native], [wrong])
    fails(obs, alt, 14, 26, [26])
    fails(obs, alt, 7, 26, [7])
    fails(obs, alt, 1, 26, [-1])
    fails(obs, alt, 1, 26, [10])
    fails(obs, alt, 0, 27, [1])
    slice_replay.check_results(17, [alt], [native], [native], [expected])
    print("PASS control flow comparator restored")


check_flows()


def check_ref_flows():
    obs = ref_flow_cases.observation
    row = (3, 0, 1, 0, (1,), 149)
    good = obs(row, 0, 149, [1, 16, 1, 7])
    if not good[3][1].endswith(":16-24:1-1"):
        raise ValueError("wrong residual slice")
    for wrong in (
        [1, 0, 1, 7],
        [1, 16, 0, 7],
        [2, 16, 1, 7],
        [1, 16, 1, 10],
        [1, 16, 1, 7, 8, 9],
    ):
        fails(obs, row, 0, 149, wrong)
    fails(obs, row, 14, 149, [149])
    fails(obs, row, 6, 76, [76])
    fails(obs, row, 0, 150, [1, 16, 1, 7])
    call = (11, 0, 2, 0, (0,), 172)
    fails(obs, call, 0, 172, [0, 16, 0, 8, 9])
    native = {"exit_code": 0, "gas_used": 172, "committed": True, "stack": ["8", "9"]}
    for wrong in ([0, 0, 0, 7, 9], [0, 0, 0, 8], [1, 0, 0, 8, 9]):
        fails(
            slice_replay.check_results,
            16,
            [call],
            [native],
            [native],
            [obs(call, 0, 172, wrong)],
        )
    slice_replay.check_results(
        16, [call], [native], [native], [obs(call, 0, 172, [0, 0, 0, 8, 9])]
    )
    print("PASS reference flow comparator restored")


check_ref_flows()


def check_arg_flows():
    obs = arg_flow_cases.observation
    row = (5, 2, 1, 1, 3, 93)
    good = obs(row, 0, 93, [1, 1, 9])
    if good != (0, 93, True, ["100", "102", "9"]):
        raise ValueError("wrong captured prefix")
    for wrong in ([2, 2], [1, -1, 9], [1, 1, 8], [1, 1, 9, 7], [1, 1, 7, 7, 9]):
        fails(obs, row, 0, 93, wrong)
    fails(obs, row, 14, 93, [93])
    fails(obs, row, 5, 76, [76])
    fails(obs, row, 0, 94, [1, 1, 9])
    native = {
        "exit_code": 0,
        "gas_used": 93,
        "committed": True,
        "stack": ["100", "102", "9"],
    }
    for wrong in ([0, 2, 9], [2, 0, 9], [1, 1, 7, 9], [1, 1]):
        fails(
            slice_replay.check_results,
            16,
            [row],
            [native],
            [native],
            [obs(row, 0, 93, wrong)],
        )
    slice_replay.check_results(16, [row], [native], [native], [good])
    print("PASS argument flow comparator restored")


check_arg_flows()


def check_throw_flows():
    obs = throw_flow_cases.observation
    row = (12, 14, 1, 1, 76)
    explicit = obs(row, 14, 76, [42])
    exhausted = obs((*row[:-1], 75), 65536, 76, [76])
    if explicit != (14, 76, False, ["42"]) or exhausted != (-14, 76, False, ["76"]):
        raise ValueError("explicit throw and exhaustion")
    fails(obs, row, 65536, 76, [76])
    fails(obs, row, 14, 77, [42])
    fails(obs, row, 14, 76, [9])
    fails(obs, row, 0, 76, [9])
    fails(obs, row, 65537, 76, [0])
    fails(obs, (*row[:-1], 75), 65536, 76, [42])
    native = {"exit_code": 14, "gas_used": 76, "committed": False, "stack": ["42"]}
    for wrong in (exhausted, obs(row, 14, 76, [0]), obs(row, 0, 76, [42])):
        fails(slice_replay.check_results, 17, [row], [native], [native], [wrong])
    slice_replay.check_results(17, [row], [native], [native], [explicit])
    print("PASS throw flow comparator restored")


check_throw_flows()


def check_loop_flows():
    obs = loop_flow_cases.observation
    row = (10, 1, 2, 1, 93)
    expected = obs(row, 0, 93, [100, 2, 9])
    if expected != (0, 93, True, ["100", "2", "9"]):
        raise ValueError("loop resume")
    fails(obs, row, 1, 93, [100, 2])
    fails(obs, row, 0, 93, [100, 2])
    fails(obs, row, 0, 94, [100, 2, 9])
    fails(obs, row, 11, 93, [100, 0])
    fails(obs, row, 14, 93, [93])
    fails(obs, row, 14, 94, [0])
    native = {"exit_code": 0, "gas_used": 93, "committed": True, "stack": expected[3]}
    for wrong in (
        obs(row, 14, 94, [94]),
        obs(row, 0, 92, [100, 2, 9]),
        obs(row, 0, 93, [100, 1, 9]),
        obs(row, 11, 93, [0]),
    ):
        fails(slice_replay.check_results, 17, [row], [native], [native], [wrong])
    slice_replay.check_results(17, [row], [native], [native], [expected])
    print("PASS loop flow comparator restored")


check_loop_flows()


def check_registers():
    obs = register_cases.observation
    commit = register_cases.check_commit
    empty, mark = register_cases.EMPTY, register_cases.MARK
    for i in (4, 5):
        row = (12, i, 0, 0, 246)
        expected = obs(row, 0, 246, [11])
        native = {"c4_hash": empty, "c5_hash": empty}
        fails(commit, row, expected, native)
        native[f"c{i}_hash"] = mark
        commit(row, expected, native)
        fails(commit, row, obs(row, 0, 246, [10]), native)
        fails(commit, row, obs(row, 5, 180, [0]), native)
        fails(obs, row, 0, 246, [7])
        fails(obs, row, 0, 246, [11, 11])
        fails(obs, row, 0, 247, [11])
    fails(obs, (8, 1, 0, 1, 70), 0, 70, [])
    fails(obs, (0, 7, 0, 0, 71), 14, 71, [71])
    if obs((8, 1, 0, 1, 70), 1, 70, []) != (1, 70, True, []):
        raise ValueError("alternate self-save")
    print("PASS register comparator restored")


check_registers()


def check_exit_flows():
    obs = exit_cases.observation
    call = (13, 0, 0, 16383, 166)
    fails(obs, call, 0, 166, [16382, 7, 9])
    fails(obs, call, 0, 166, [16383, 7])
    fails(obs, call, 1, 166, [16383, 7, 9])
    fails(obs, call, 14, 166, [166])
    fails(obs, (15, 0, 1, 12, 140), 0, 140, [12, 7, 9])
    fails(obs, (9, 1, 0, 0, 150), 0, 150, [7, 0, 9])
    fails(obs, (0, 0, 3, 0, 94), 7, 94, [0])
    if obs(call, 0, 166, [16383, 7, 9]) != (0, 166, True, ["16383", "7", "9"]):
        raise ValueError("dictionary recovery")
    print("PASS exit flow comparator restored")


check_exit_flows()


def check_variables():
    obs = var_cases.observation
    load = (1, 1000, 2, 1, "000111111111", 0)
    word = [255] * 33
    fails(obs, load, 0, 31, word + [11, 12, 0, 1])
    fails(obs, load, 0, 31, word + [12, 12, 0, 0])
    fails(obs, load, 0, 31, [0] + word[1:] + [12, 12, 0, 1])
    fails(obs, load, 0, 31, word + [12, 12, 0, 1, 0])
    fails(obs, load, 14, 26, [26])
    fails(obs, load, 0, 30, word + [12, 12, 0, 1])
    fails(obs, (2, 1000, 2, 0, 1023, -1), 8, 130, [0])
    fails(obs, (0, 25, 0, 0, "", 0), 14, 26, [0])
    store = (3, 1000, 2, 1, 10, -1)
    fails(obs, store, 0, 85, [0, 0, 0, 1] + [1] * 7)
    fails(obs, store, 0, 85, [0, 0, 1, 0] + [1] * 16)
    fails(obs, store, 0, 85, [0, 0, 0, 1] + [0] * 8)
    if obs(load, 0, 31, word + [12, 12, 0, 1])[3][0] != "-1":
        raise ValueError("load recovery")
    if not obs(store, 0, 85, [0, 0, 0, 1] + [1] * 8)[3][0].startswith("builder:22:1:"):
        raise ValueError("store recovery")
    print("PASS variable integer comparator restored")


check_variables()


def check_pages():
    obs = page_cases.observation
    good = (496, 1, 32768, 49)
    fails(obs, good, 6, 49, [0])
    fails(obs, good, 0, 49, [0, 7])
    fails(obs, good, 14, 76, [0])
    fails(obs, (496, 3, 0, 76), 5, 76, [0])
    fails(obs, (257, 0, 0, 76), 0, 49, [7])
    fails(obs, (240, 0, 1, 76), 0, 49, [7])
    fails(obs, (255, 5, 0, 31), 0, 31, [7])
    if obs(good, 0, 49, [7]) != (0, 49, True, ["7"]):
        raise ValueError("code page recovery")
    print("PASS code page comparator restored")


check_pages()


def check_catches():
    obs = catch_cases.observation
    good = (19, 3, 0, 181)
    fails(obs, good, 0, 181, [100, 101, 0, 11, 8, 9])
    fails(obs, good, 0, 181, [0, 2, 8, 9])
    fails(obs, good, 14, 182, [0])
    fails(obs, (256, 1, 2, 1000), 13, 214, [0])
    fails(obs, (256, 1, 4, 1000), 0, 237, [9])
    fails(obs, (20, 3, 0, 1000), 0, 208, [9])
    fails(obs, (17, 0, 6, 1000), 7, 112, [0])
    if obs(good, 0, 181, [100, 101, 0, 2, 8, 9])[3] != [
        "100",
        "101",
        "0",
        "2",
        "8",
        "9",
    ]:
        raise ValueError("TRY recovery")
    print("PASS catch flow comparator restored")


check_catches()


def check_closures():
    obs = closure_cases.observation
    jump = (0, 1, 2, 0, 4, 85)
    fails(obs, jump, 0, 85, [101, 102, 103, 7])
    fails(obs, jump, 0, 86, [103, 101, 102, 7])
    fails(obs, jump, 14, 86, [0])
    fails(obs, (1, 1, 256, 0, 4, 49), 0, 49, [100, 101, 102, 103, 4])
    fails(obs, (0, 2, 1, 2, 4, 120), 2, 120, [0])
    fails(obs, (0, 0, 0, 2, 4, 138), 0, 138, [7])
    fails(obs, (7, 1, 2, 1, 1, 76), 7, 76, [0])
    fails(obs, (6, 258, 260, 0, 4, 2000), 7, 124, [0])
    if obs(jump, 0, 85, [103, 101, 102, 7])[3] != ["103", "101", "102", "7"]:
        raise ValueError("closure recovery")
    print("PASS closure flow comparator restored")


check_closures()


def check_data_size():
    obs = data_size_cases.observation
    shared = (0, 3, 8, 7, 1, 3, 331)
    fails(obs, shared, 0, 331, [4, 8, 3, 1])
    fails(obs, shared, 0, 331, [3, 9, 3, 1])
    fails(obs, shared, 0, 331, [3, 8, 2, 1])
    fails(obs, shared, 0, 331, [3, 8, 3, 0])
    fails(obs, shared, 0, 330, [3, 8, 3, 1])
    fails(obs, (1, 3, 4, 1, 2, 2, 225), 14, 276, [276])
    fails(obs, (2, 4, 0, 1, 0, 0, 31), 0, 31, [0])
    fails(obs, (3, 4, 1, 1, 1, 0, 76), 0, 31, [0])
    fails(obs, (0, 2, 0, 0, 0, 41, 76), 5, 76, [0])
    if obs(shared, 0, 331, [3, 8, 3, 1])[3] != ["3", "8", "3", "-1"]:
        raise ValueError("data size recovery")
    print("PASS data size comparator restored")


check_data_size()


def check_gas_flow():
    obs = gas_cases.observation
    committed = (3, 0, 0, 0, 26, 300)
    fails(obs, committed, 14, 31, [0, 31])
    fails(obs, committed, 14, 31, [1, 26])
    fails(obs, committed, 0, 31, [1])
    fails(obs, committed, 14, 31, [])
    fails(obs, (3, 0, 0, 0, 25, 300), 14, 26, [1, 26])
    fails(obs, (0, 0, 0, 1, 26, 300), 14, 52, [0, 52])
    fails(obs, (1, 5, 2, 0, 250, 300), 14, 52, [0, 52])
    fails(obs, (1, 0, 3, 0, 250, 300), 7, 102, [0, 0])
    fails(obs, (2, 0, 1, 1, 101, 101), 0, 101, [1, 96, 70])
    fails(obs, (0, 0, 0, 4, 250, 300), 16, 128, [0, 0])
    if obs(committed, 14, 31, [1, 31]) != (-14, 31, True, ["31"]):
        raise ValueError("gas flow recovery")
    print("PASS gas flow comparator restored")


check_gas_flow()


def check_param_read():
    obs = param_cases.observation
    fails(obs, (0, 0, 26), 5, 76, [0])
    fails(obs, (16, 5, 31), 0, 31, [55, 1015])
    fails(obs, (17, 4, 31), 0, 31, [55, 0])
    fails(obs, (17, 5, 31), 0, 31, [55, 1009, 31])
    fails(obs, (18, 4, 33), 14, 39, [39])
    fails(obs, (272, 5, 39), 0, 39, [55, 1255])
    fails(obs, (273, 5, 76), 5, 76, [0])
    fails(obs, (288, 6, 76), 7, 76, [0])
    fails(obs, (288, 8, 31), 0, 31, [55, 2014])
    if obs((273, 7, 31), 0, 31, [55, 0]) != (0, 31, True, ["55", "null"]):
        raise ValueError("parameter read recovery")
    print("PASS parameter read comparator restored")


check_param_read()


def check_global_regs():
    obs = global_cases.observation
    fails(obs, (0, 1, 2, 0, 1000), 0, 57, [1, 2, 1, 2])
    fails(obs, (1, 1, 1, 0, 1000), 0, 57, [0, 1, 0])
    fails(obs, (2, 1, 2, 6, 76), 7, 76, [0])
    fails(obs, (2, 1, 2, 4, 76), 0, 57, [2, 1, 2])
    fails(obs, (2, 3, 0, 1, 1000), 0, 61, [4, 0, 0, 0, 0])
    fails(obs, (2, 3, 0, 0, 1000), 0, 61, [4, 0, 0, 1, 999])
    fails(obs, (2, 3, 4, 1, 1000), 0, 57, [4, 1, 2, 3, 0])
    fails(obs, (3, 1, 2, 0, 27), 14, 54, [54])
    fails(obs, (3, 1, 2, 0, 58), 0, 59, [2, 1, 999])
    if obs((3, 1, 2, 1, 59), 0, 59, [2, 1, 0]) != (0, 59, True, ["(1 null)"]):
        raise ValueError("global tuple recovery")
    print("PASS global register comparator restored")


check_global_regs()


def check_addresses():
    obs = address_cases.observation
    standard = address_cases.STD
    fails(obs, (0, 3, "00", 0, 1025, 25), 14, 31, [31])
    fails(obs, (10, 3, "00", 0, 1025, 31), 0, 31, [1, 2, 0, 0])
    fails(obs, (3, 3, "00", 1, 1025, 31), 0, 31, [3, 2, 0, 2])
    fails(obs, (1, 3, "101", 0, 1025, 31), 0, 31, [8, 0, 0, 1])
    fails(obs, (6, 3, standard, 0, 1025, 31), 0, 31, [5, 267, 255, 0])
    fails(obs, (4, 3, standard, 0, 1025, 31), 0, 31, [4, 267, 127, 0] + [0] * 8)
    fails(obs, (12, 3, standard, 0, 757, 200), 0, 67, [6, 267, 127, 0])
    fails(obs, (15, 1, "", 0, 1021, 67), 0, 67, [6, 2, 0, 2])
    row = (12, 3, standard + "0", 0, 0, 200)
    reference = obs(row, 8, 112, [0])
    cpp = {
        "exit_code": 8,
        "gas_used": 112,
        "steps": 4,
        "committed": False,
        "c4_hash": None,
        "c5_hash": None,
        "stack": ["0"],
    }
    empty = hashlib.sha256(bytes(2)).hexdigest().upper()
    rust = {
        "exit_code": 0,
        "gas_used": 67,
        "steps": 4,
        "committed": True,
        "c4_hash": empty,
        "c5_hash": empty,
        "stack": [address_cases.render_builder(0, standard + "0")],
    }
    check = address_cases.check_gap
    fails(check, 16, row, cpp, cpp, reference)
    fails(check, 16, row, cpp, rust | {"gas_used": 66}, reference)
    fails(
        check,
        16,
        row,
        cpp,
        rust | {"stack": [address_cases.render_builder(0, standard)]},
        reference,
    )
    fails(check, 16, row, cpp | {"steps": 5}, rust, reference)
    fails(check, 16, (12, 3, standard, 0, 0, 200), cpp, rust, reference)
    check(16, row, cpp, rust, reference)
    print("PASS address comparator restored")


check_addresses()


def check_dict_wires():
    obs = dict_wire_cases.observation
    fails(obs, (0, 3, 1022, 3, 0, 1, 67), 0, 67, [1, 1023, 3, 0])
    fails(obs, (0, 2, 1023, 4, 0, 1, 112), 0, 67, [1, 1024, 4, 0])
    fails(obs, (0, 1, 0, 0, 0, 0, 76), 7, 76, [0])
    fails(obs, (1, 3, 1, 0, 1, 0, 75), 9, 76, [0])
    fails(obs, (2, 3, 2, 2, 1, 0, 31), 0, 31, [5, 1, 1, 0])
    fails(obs, (3, 3, 2, 2, 0, 0, 31), 0, 31, [5, 1, 1, 0])
    fails(obs, (4, 3, 2, 1, 1, 0, 31), 0, 31, [6, 2, 1, 0])
    fails(obs, (5, 3, 1, 0, 0, 0, 31), 0, 30, [7, 1, 0, 0])
    fails(obs, (6, 3, 1, 0, 1, 0, 31), 0, 31, [0, 0, 0, 1])
    fails(obs, (7, 3, 1, 1, 1, 0, 31), 0, 31, [7, 1, 1, 1])
    if obs((6, 3, 1, 0, 1, 0, 31), 0, 31, [2, 0, 0, 1])[3][-1] != "0":
        raise ValueError("dictionary quiet failure")
    print("PASS dictionary wrapper comparator restored")


check_dict_wires()


def check_divisions():
    obs = division_cases.observation
    limit = division_cases.L

    def word(x):
        return list(x.to_bytes(33, "little", signed=True))

    fails(obs, (0, 3, 0, 0, 0, 0, 0, 0, 76), 2, 76, [0])
    fails(obs, (1, 4, 3, 7, 0, 1, 0, 257, 76), 4, 76, [0])
    fails(obs, (1, 4, 2, 7, 0, 1, 0, 257, 76), 7, 76, [0])
    fails(obs, (9, 4, 2, 7, 0, 1, 0, 257, 84), 5, 84, [0])
    fails(obs, (3, 8, 3, -limit, -limit, 1, 0, 0, 76), 4, 76, [0])
    fails(obs, (5, 4, 3, 7, 3, 0, 0, 1, 39), 0, 31, word(10))
    fails(obs, (7, 4, 3, 1, 0, 1, 0, 256, 84), 0, 39, word(limit))
    fails(obs, (8, 12, 3, 1, 1, 0, 0, 0, 39), 0, 39, word(limit))
    fails(obs, (10, 12, 3, -limit, -limit, 1, 0, 0, 39), 0, 39, word(limit) * 2)
    fails(obs, (12, 12, 3, 1, 0, -1, 0, -1, 39), 5, 84, [0])
    tie = (0, 13, 3, -7, 1, 2, 0, 0, 31)
    fails(obs, tie, 0, 31, word(-4) + word(1))
    fails(obs, tie, 0, 31, word(-3) + word(1))
    if obs(tie, 0, 31, word(-3) + word(-1))[3] != ["-3", "-1"]:
        raise ValueError("division tie")
    print("PASS division comparator restored")


check_divisions()


def check_config_queries():
    obs = config_cases.observation
    fails(obs, (0, 1, 0, 19, 0, 131), 0, 131, [2, 1])
    fails(obs, (1, 1, 4, 19, 0, 31), 0, 131, [1, 0])
    fails(obs, (3, 0, 0, 19, 0, 39), 0, 39, [4, 2])
    fails(obs, (5, 3, 0, 19, 0, 31), 0, 31, [5, 0])
    fails(obs, (6, 0, 0, 3, 1, 31), 0, 31, [0, 8])
    fails(obs, (7, 0, 0, 19, 0, 31), 0, 31, [0, 0])
    fails(obs, (8, 0, 0, 19, 1, 31), 0, 31, [0, 18])
    fails(obs, (9, 0, 4, 19, 0, 76), 5, 76, [0])
    fails(obs, (10, 0, 0, 19, 0, 31), 0, 31, [0, 15])
    fails(obs, (11, 0, 0, 19, 1, 31), 0, 31, [0, 24])
    fails(obs, (12, 0, 0, 19, 0, 125), 14, 131, [131])
    if obs((5, 3, 0, 19, 0, 31), 0, 31, [5, 2**31])[3] != ["-2147483648"]:
        raise ValueError("global ID sign")
    print("PASS configuration comparator restored")


check_config_queries()


def check_dict_reads():
    obs = dict_read_cases.observation
    fails(obs, (0, 0, 2, 42, 0, 231), 0, 231, [1, 4, 2, 0, 2, 0])
    fails(obs, (1, 0, 2, 42, 0, 831), 0, 831, [1, 1, 0, 0, 2, 0])
    fails(obs, (2, 0, 1, 42, 0, 131), 0, 131, [1, 0, 0, 0, 2, 0])
    fails(obs, (3, 0, 0, 42, 0, 31), 0, 31, [0, 4, 0, 0, 1, 0])
    fails(obs, (4, 0, 2, 42, 0, 831), 0, 731, [1, 4, 1, 1, 2, 0])
    fails(obs, (4, 2, 2, 43, 0, 1400), 0, 831, [1, 4, 1, 1, 2, 0])
    fails(obs, (5, 2, 2, 42, 0, 231), 0, 231, [1, 4, 1, 2, 2, 0])
    fails(obs, (6, 4, 2, 42, 0, 231), 0, 231, [1, 4, 1, 3, 2, 0])
    fails(obs, (7, 0, 2, 42, 0, 375), 14, 876, [876])
    fails(obs, (8, 1, 2, 42, 0, 1400), 0, 1381, [2, 1, 1, 1, 2, 0])
    fails(obs, (9, 2, 2, 42, 0, 272), 0, 249, [1, 4, 0, 0, 0, 1])
    fails(obs, (10, 0, 2, 255, 0, 1400), 0, 249, [0, 4, 0, 0, 0, 3])
    if obs((10, 0, 2, 255, 0, 1400), 0, 249, [0, 4, 0, 0, 0, 4])[3] != ["-1", "6"]:
        raise ValueError("dictionary dispatch miss")
    print("PASS dictionary read comparator restored")


check_dict_reads()


def check_dict_writes():
    obs = dict_write_cases.observation
    fails(obs, (0, 0, 1, 170, 0, 1631), 0, 1631, [1, 1, 0, 0])
    fails(obs, (1, 1, 2, 42, 0, 1231), 0, 1231, [3, 1, 1, 2])
    fails(obs, (2, 1, 1, 170, 0, 131), 0, 131, [1, 1, 0, 1])
    fails(obs, (3, 1, 1, 42, 0, 631), 0, 631, [1, 1, 2, 1])
    fails(obs, (4, 0, 2, 170, 0, 231), 0, 231, [3, 0, 0, 2])
    fails(obs, (5, 0, 2, 42, 0, 231), 0, 231, [3, 0, 0, 1])
    fails(obs, (6, 0, 0, 42, 0, 585), 0, 531, [1, 1, 0, 0])
    fails(obs, (7, 0, 0, 42, 0, 584), 0, 585, [1, 1, 0, 1])
    fails(obs, (8, 1, 2, 42, 3, 130), 5, 130, [0])
    fails(obs, (9, 2, 1, 42, 4, 129), 5, 130, [0])
    fails(obs, (10, 0, 0, 42, 0, 585), 0, 585, [1, 1, 0, 1])
    fails(obs, (11, 0, 1, 42, 0, 185), 0, 185, [1, 0, 2, 1])
    fails(obs, (12, 0, 2, 42, 5, 831), 0, 831, [1, 0, 2, 0])
    if obs((12, 0, 0, 42, 5, 31), 0, 31, [0, 0, 3, 0])[3] != ["null", "null"]:
        raise ValueError("optional delete miss")
    print("PASS dictionary write comparator restored")


check_dict_writes()


def check_dict_prefixes():
    obs = dict_prefix_cases.observation
    fails(obs, (0, 0, 1, 2, 0, 131), 0, 131, [1, 1, 1])
    fails(obs, (1, 0, 1, 1, 0, 131), 0, 131, [3, 1, 1])
    fails(obs, (2, 0, 1, 0, 0, 131), 0, 131, [1, 1, 1])
    fails(obs, (3, 0, 2, 0, 0, 831), 0, 831, [1, 0, 1])
    fails(obs, (4, 0, 1, 2, 0, 131), 0, 131, [1, 6, 1])
    fails(obs, (5, 0, 0, 1, 0, 76), 0, 31, [0, 0, 0])
    fails(obs, (6, 0, 2, 3, 0, 249), 0, 249, [2, 3, 4])
    fails(obs, (7, 0, 2, 3, 0, 272), 0, 249, [2, 3, 4])
    fails(obs, (8, 0, 1, 0, 5, 84), 5, 84, [0])
    fails(obs, (9, 0, 1, 0, 4, 83), 6, 84, [0])
    fails(obs, (10, 0, 1, 0, 0, 131), 0, 131, [1, 0, 1])
    fails(obs, (11, 2, 1, 0, 0, 631), 0, 131, [1, 0, 1])
    if obs((8, 0, 1, 0, 0, 39), 0, 39, [1, 8, 0])[3][-1] != "8":
        raise ValueError("dictionary constant")
    print("PASS dictionary prefix comparator restored")


check_dict_prefixes()


def check_vm_effects():
    observe = action_cases.observation
    fails(observe, (1, 0, 5, 0, 1200), 5, 76, [0])
    fails(observe, (4, 3, 0, 3, 1200), 7, 76, [0])
    fails(observe, (5, 1, 1, 0, 1200), 0, 531, [1, 3, 0, 0x26FA1DD4, 0])
    fails(observe, (6, 1024, 2, 0, 1200), 0, 256, [1, 0, 18, 0x0EC3C86D, 0])
    fails(observe, (6, 0, 2, 0, 1200), 0, 756, [1, 0, 17, 0x0EC3C86D, 0])
    row = (6, 0, 2, 0, 1200)
    out = observe(row, 0, 756, [1, 0, 18, 0x0EC3C86D, 0])
    empty = action_cases.digest("", []).hex().upper()
    fails(action_cases.output, row, out, {"c4_hash": empty, "c5_hash": empty})
    check = runvm_cases.observation
    fails(check, (0, 512, 1, 300, 0, 600), 5, 124, [0])
    fails(check, (0, 300, 1, 0, 0, 600), 0, 80, [14, 1, 7, 18])
    fails(check, (0, 300, 1, 300, 6, 600), 0, 155, [13, 76, 0, 0])
    fails(check, (0, 300, 4, 300, 0, 600), 0, 102, [0, 23, 7, 10, 11, 7])
    fails(check, (0, 3, 1, 300, 0, 600), 0, 102, [0, 23, 0, 10, 11, 7])
    fails(check, (1, 3, 1, 300, 0, 600), 0, 102, [0, 23, 0, 10, 11, 0, 7])
    if check((0, 300, 1, 0, 0, 600), 0, 80, [14, 18, 7, 18])[3] != [
        "99",
        "18",
        "-14",
        "null",
        "null",
        "18",
    ]:
        raise ValueError("child output")
    print("PASS VM effect comparators restored")


check_vm_effects()


def check_public_api():
    digest = digest_cases.observation
    fails(digest, (0, 0, 0, 0, 76), 0, 76, [1, 0, 0, 32])
    fails(digest, (2, 0, 4, 0, 76), 0, 76, [2, 0, 0, 32])
    fails(digest, (6, 0, 3, 0, 76), 7, 76, [0])
    fails(digest, (7, 0, 4, 0, 233), 0, 132, [5, 0, 0, 32])
    fails(digest, (8, 0, 1, 0, 67), 0, 531, [4, 0, 0, 32])
    fails(digest, (9, 15, 0, 0, 95), 0, 95, [6, 0, 1, 64])
    fails(digest, (9, 15, 0, 0, 95), 0, 95, [6, 1, 0, 64])
    fails(digest, (9, 15, 0, 0, 95), 0, 95, [6, 1, 1, 32])
    verify = signature_cases.observation
    fails(verify, (0, 1, 31), 0, 31, [0, 2])
    fails(verify, (2, 2, 1531), 0, 1531, [0, 1])
    fails(verify, (3, 0, 1281), 0, 1281, [1, 2])
    fails(verify, (5, 1, 3531), 0, 31, [0, 1])
    fails(verify, (10, 1, 2076), 0, 2031, [0, 1])
    fails(verify, (16, 1, 2039), 5, 2084, [0])
    fails(verify, (17, 1, 789), 0, 789, [0, 2])
    if verify((16, 1, 2039), 0, 2039, [0, 1])[3] != ["0"]:
        raise ValueError("quiet rejection")
    print("PASS public API comparators restored")


check_public_api()


def check_payload():
    rows = [payload.length(d, x) for d in range(256) for x in range(256)]
    correct = [1024 if value is None else value for value in rows]
    for i in (0, 256, 384, 65535):
        changed = correct.copy()
        changed[i] ^= 1
        fails(payload.compare_lengths, changed)
    fails(payload.compare_lengths, correct[:-1])
    fails(payload.compare_lengths, correct + [0])
    payload.compare_lengths(correct)
    print("PASS payload comparisons restored")


check_payload()


def check_readers():
    readers.verify(readers.HERE, readers.SOURCES)
    fails(readers.verify, readers.HERE, {"reader.rs": "0" * 64})
    left, right = b"1/" + b"A" * 64 + b",", b"0/" + b"B" * 64 + b","
    want = [left + right]
    row = want[0] + b" AAAAAAE7 AQAAAAE7"
    base, improved = readers.packets(want, [row])
    for lines in (
        [],
        [row, row],
        [row.replace(b"1/", b"2/")],
        [row.replace(b"A", b"C", 1)],
        [row.replace(want[0], right + left)],
        [row.replace(base, improved)],
        [row.replace(improved, b"AQAAAAA7")],
    ):
        fails(readers.packets, want, lines)
    fails(readers.same_structure, [base, improved], [base, improved + b"x"])
    readers.same_structure([base, improved], [base, improved])
    fails(readers.decoded, want, want)
    fails(readers.decoded, want, [left + right, right + left])
    readers.decoded(want, want * 2)
    print("PASS storage and compression comparators restored")


check_readers()


def check_final_api():
    pairing = bls_cases.observation
    fails(pairing, (0, 1, 61039), 0, 61039, [1, 61000])
    fails(pairing, (1, 1, 100000), 0, 1739, [7, 1700])
    fails(pairing, (8, 0, 100000), 0, 17084, [4, 17044])
    fails(pairing, (22, 1, 31839), 0, 31839, [0, 31800])
    fails(pairing, (23, 0, 39), 0, 39, [1, 0])
    fails(pairing, (17, 2, 84), 7, 84, [0])
    extension = custom_cases.observation
    fails(extension, (0, 1, 9139), 0, 9139, [1, 1])
    fails(extension, (0, 0, 3333), 14, 3339, [3339])
    fails(extension, (1, 0, 23102), 0, 23101, [1, 1])
    fails(extension, (2, 1, 3339), 0, 3339, [1, 1])
    fails(extension, (3, 0, 6140), 0, 6139, [1, 1])
    fails(extension, (4, 0, 2839), 0, 2839, [2, 1])
    fails(extension, (5, 1, 2839), 0, 2839, [4, 1])
    fails(extension, (6, 1, 3738), 0, 3739, [7, 1])
    fails(extension, (6, 2, 83), 2, 84, [0])
    if pairing((22, 1, 31839), 0, 31839, [1, 31800])[3] != ["-1"] or extension(
        (3, 0, 6140), 0, 6140, [1, 1]
    )[3] != ["-1"]:
        raise ValueError("public flags")
    print("PASS final API comparators restored")


check_final_api()

with tempfile.TemporaryDirectory() as d:
    p = Path(d) / "inputs"
    fails(count_rows, p, 1)
    p.write_text("")
    fails(count_rows, p, 1)
    p.write_text('{"key":1}\n')
    count_rows(p, 1)


def check_minimum():
    rows = minimum.inventory()
    lines = [
        b"256" if delta < 0 else b" ".join(str(x).encode() for x in raw)
        for raw, delta in rows
    ]
    # Compare both boundary errors and reject missing, duplicate or reordered results.
    fails(
        minimum.verify,
        rows,
        [b" ".join(str(x).encode() for x in rows[0][0]), *lines[1:]],
    )
    fails(minimum.verify, rows, [lines[0], b"256", *lines[2:]])
    fails(minimum.verify, rows, lines[:-1])
    fails(minimum.verify, rows, [*lines, lines[-1]])
    fails(minimum.verify, rows, [lines[0], lines[2], lines[1], *lines[3:]])
    minimum.verify(rows, lines)


def check_wire_widths():
    # The larger count sets the width even when every slot is the same root.
    for count, w in [(255, 1), (256, 2)]:
        frame = admission.wire([(bytes(2), [])], 0, [0] * count)
        expected = (
            bytes.fromhex("b5ee9c72")
            + bytes([w, 1])
            + b"".join(x.to_bytes(w, "big") for x in (1, count, 0))
            + bytes([2])
            + bytes(count * w + 2)
        )
        if frame != expected:
            raise ValueError("repeated root width")
        cells = admission.wire([(bytes(2), [])] * count, 0)
        if cells[4:6] != bytes([w, 2]) or cells[6 : 6 + w] != count.to_bytes(w, "big"):
            raise ValueError("cell width")

    # The final cache entry includes the low bit for the repeated root.
    for size, mode, z in [(65535, 1, 2), (65536, 1, 3), (32767, 17, 2), (32768, 17, 3)]:
        rows = [(bytes(2), [])] * (size // 2)
        if size % 2:
            rows[-1] = (bytes([0, 2, 65]), [])
        n = len(rows)
        raw = admission.wire(rows, mode, [n - 1, n - 1])
        end = 12 + z + 4 + n * z
        last = 2 * size + 1 if mode == 17 else size
        if (
            raw[5] != z
            or raw[12 : 12 + z] != size.to_bytes(z, "big")
            or raw[end - z : end] != last.to_bytes(z, "big")
            or len(raw) != end + size
        ):
            raise ValueError("offset width")

    for limit in (4, 8):
        if admission.field_width(256**limit - 1, limit) != limit:
            raise ValueError("maximum field width")
        fails(admission.field_width, 256**limit, limit)
        fails(admission.field_width, -1, limit)


check_wire_widths()


def check_readback():
    rows = readback.inventory()
    lines = [
        " ".join(map(str, [int(accepted), int(stable), *dst])).encode()
        for _, _, dst, accepted, stable in rows
    ]
    # The input passes, but its normalization is one byte short.
    if not lines[0].startswith(b"1 0 ") or not lines[1].startswith(b"0 0 "):
        raise ValueError("readback boundary order")
    for first in (b"1 1" + lines[0][3:], b"0 0" + lines[0][3:], lines[0][:-2]):
        fails(readback.verify, rows, [first, *lines[1:]])
    fails(readback.verify, rows, lines[:-1])
    fails(readback.verify, rows, [*lines, lines[-1]])
    fails(readback.verify, rows, [lines[1], lines[0], *lines[2:]])
    readback.verify(rows, lines)

    # A rejected frame must not report roots or a normalization digest.
    boundary = [rows[1]]
    refusal = {"outcome": "rejected", "reason": "boc", "root_hashes": [], "facts": {}}
    lines = [json.dumps(refusal)]

    def ordered(_):
        return ["A", "B"]

    accepted = {
        "outcome": "accepted",
        "root_hashes": ["A", "B"],
        "facts": {"roots": 2, "canonical": False},
        "reserialized_sha256": hashlib.sha256(rows[0][2]).hexdigest(),
    }
    readback.verify_native(rows[:1], [json.dumps(accepted)], "current", ordered)
    for wrong in (
        dict(accepted, root_hashes=["B", "A"]),
        dict(accepted, reserialized_sha256=hashlib.sha256(rows[0][1]).hexdigest()),
        dict(accepted, facts={"roots": 2, "canonical": True}),
    ):
        fails(readback.verify_native, rows[:1], [json.dumps(wrong)], "current", ordered)
    readback.verify_native(boundary, lines, "current", ordered)
    fails(
        readback.verify_native, boundary, lines, next(iter(minimum.HISTORICAL)), ordered
    )
    fails(
        readback.verify_native,
        boundary,
        [json.dumps(dict(refusal, root_hashes=["A"]))],
        "current",
        ordered,
    )


check_minimum()
check_readback()
paths.check(GROUPS)
for group, markers in GROUPS.items():
    data = "Exit status: 0\n" + "\n".join(markers) + "\n" + "Rejected edit\n" * 391
    data += "".join("0" * 64 + f"  bazel-bin/{n}/{n}.theorem\n" for n in TARGETS)
    for bad in (
        data.replace(markers[0], "WRONG"),
        data + "SKIPPED",
        data + "Exit status: 1",
        data + "Exit status: 0",
        data.replace("Exit status: 0", "Exit status: 01"),
        data.replace("Exit status: 0", "Exit status: 1"),
    ):
        fails(validate, group, bad)
    validate(group, data)
    if group in REPEATED_COMMIT:
        mark = REPEATED_COMMIT[group]
        fails(validate, group, data.replace(mark, ""))
        fails(validate, group, data + mark + "\n")
        fails(validate, group, data.replace(mark, mark + "0"))
    if group == "native":
        for mark in (
            *readers.MARKERS,
            *payload.MARKERS,
            "PASS improved payloads 1024 lengths 64 branching cases 1088 accepted 42 refused per reader",
            "PASS improved edges 1732 field and packet checks 89 ordered graphs 99 refusals per reader",
            "PASS LZ4 blocks 4680 emitted 2316 matches 2308 overlaps 136 baseline and 10 improved successes 104 refusals per reader",
            minimum.NATIVE,
            readback.NATIVE,
            "PASS input boundaries 156 frames 90 memory 108 stream 18 strict 1118 size checks 4 edits restored",
            "PASS mixed order 560 frames 140 canonical outputs 1680 ordered roots 4480 compressed decodes",
            "PASS layered graphs 518 frames 336 accepted 182 damaged fields 2688 compressed decodes",
            "PASS reference chains per client 49840 18859 programs 6061 budget rows per version",
            "PASS mask unions 357 graphs 2142 frames 1386 refusals 6048 compressed decodes",
            "PASS compressed Merkle 716 direct packets 244 ordered roots 1188 native refusals",
            "PASS argument chains per client 73472 15808 calls 20928 bindings per version",
            "PASS stored recomputation 744 frames 48 accepted 1260 Rust rows 150 mismatches 4 edits restored",
            "PASS reach bitmap 32823 graphs 10140 fully reached 22683 first misses 4 edits restored",
            "PASS nested child calls per client 9280 3036 successes 1604 gas exits per version",
            "PASS storage windows 33 layouts 19905 spans 63 fills 132 preflight refusals 3 edits restored",
            "PASS stateless envelopes 67 packets 52 native root checks 82 native refusals",
            "PASS pruned levels 47 chains 282 frames 96 depth refusals 1488 compressed decodes 3 controls",
            "PASS state graphs 1403 shared subgraphs 247171 rows 67096 repeated references 1391 reordered",
            "PASS mixed sharing 72 triples 936 observations 144 field refusals 576 compressed decodes",
            "PASS computed observations 192 frames 36 repeated root lists 36 truncations 36 missing digests",
            "PASS special admission 192 frames 8586 observations 144 field refusals 2 depth refusals 368 compressed decodes",
            "PASS special 19046 layouts and child fields 69 matches 11 edits rejected and restored",
            "PASS forest 96 crossed pairs 384 differences 1152 native calls per engine",
            "PASS fixed 384 plain normalizations 384 repeated encodings 384 checksummed cache cycles",
            "PASS early 5406 hits 2118 cache flags 2 additional edits rejected and restored",
            "PASS import 384 graphs 240 shortened 4608 native calls per engine 4 edits rejected and restored",
            "PASS weight 384 graphs 106 reordered 768 native calls per engine 4 edits rejected and restored",
            "PASS visit 768 tables 10 layouts 4 edits rejected and restored",
            "PASS width counters 1188 checks 432 root differences 4 edits rejected and restored",
            *credit_native.MARKERS,
            "PASS reindexed frames 2304 native calls per engine",
            *recovery_boot.tool_marks(),
            *recovery_boot.MARKERS,
            *recovery_history.MARKERS,
            *recovery_archive.MARKERS,
            *recovery_close.MARKERS,
            *recovery_lease.MARKERS,
            *recovery_cleanup.MARKERS,
            *recovery_queue.MARKERS,
            recovery_queue.NATIVE,
            *queue_delta.MARKERS,
            *stored_tree.MARKERS,
        ):
            fails(validate, group, data.replace(mark, ""))
        for tool in recovery_store.TOOLS:
            fails(validate, group, data.replace(recovery_store.marker(tool), ""))
    if group == "proofs":
        if len(set(EXTENSION_PAIRS)) != 5:
            raise ValueError("extension pair receipt count")
        for mark in (*EXTENSION_PAIRS, STACK_METHODS):
            fails(validate, group, data.replace(mark, ""))
            fails(validate, group, data + mark + "\n")
            fails(validate, group, data.replace(mark, mark + " changed"))
        fails(validate, group, data.replace("bazel-bin/relay/relay.theorem", ""))
        # Native Lean reports may surround a marker with other text.
        name = next(mark for mark in markers if mark.startswith("'"))
        validate(group, data.replace(name, f"{name} depends on axioms: [propext]"))
        for marker in (
            minimum.MODEL,
            readback.MODEL,
            "PASS whole frames 1152 reindexings 25 refusals 4 cache boundaries",
            "Refuted shared payload edit in AnTT and Lean",
            "PASS Rattle payload decisions 65536 inputs and 768 ordinary frames",
            "PASS recovery padded selectors 2 archive 2 queue",
            recovery_close.PROFILE,
            recovery_lease.PROFILE,
            recovery_cleanup.PROFILE,
            recovery_queue.PROFILE,
            queue_delta.MODEL,
            "PASS recovery unsigned fields 2 plus signs 8 refusals",
        ):
            fails(validate, group, data.replace(marker, ""))
        for namespace, count in [
            ("Machine.Builder", 35),
            ("Machine.Store", 22),
            ("Machine.Numbers", 27),
            ("Machine.IntegerStore", 41),
            ("Machine.BitStore", 28),
            ("Machine.SpecialEnd", 38),
            ("Machine.DataPush", 16),
            ("Machine.Flow", 66),
            ("Machine.RefFlow", 84),
            ("Machine.ArgFlow", 66),
            ("Machine.ThrowFlow", 14),
            ("Machine.LoopFlow", 16),
            ("Machine.Register", 16),
            ("Machine.ExitFlow", 20),
            ("Machine.VarInteger", 31),
            ("Machine.Page", 22),
            ("Machine.CatchFlow", 18),
            ("Machine.ClosureFlow", 53),
            ("Machine.DataSize", 63),
            ("Machine.Metadata", 33),
            ("Machine.OpenCell", 25),
            ("Machine.GasFlow", 20),
            ("Machine.ParamRead", 20),
            ("Machine.GlobalReg", 39),
            ("Machine.Address", 20),
            ("Machine.DictWire", 20),
            ("Machine.Literal", 22),
            ("Machine.Division", 48),
            ("Machine.ConfigQuery", 20),
            ("Machine.DictRead", 32),
            ("Machine.DictWrite", 57),
            ("Machine.DictPrefix", 52),
            ("Machine.Action", 93),
            ("Machine.Child", 103),
            ("Machine.Digests", 136),
            ("Machine.PublicOps", 28),
            ("Machine.PairingOps", 28),
            ("Machine.VMExtensions", 28),
            ("Machine.Checkpoint", 20),
            ("Machine.Nested", 22),
            ("Machine.Credit", 84),
            ("Machine.Comparison", 16),
            ("Machine.Bits", 31),
            ("Machine.Extrema", 11),
            ("Machine.Shift", 20),
            ("Machine.Windows", 29),
            ("Machine.Loads", 16),
            ("Machine.Begins", 19),
            ("Machine.Slices", 31),
            ("Machine.Reads", 28),
            ("Machine.Shuffle", 8),
            ("Machine.Compound", 32),
            ("Machine.Dynamic", 43),
            ("Machine.Tuples", 52),
            ("Machine.Arithmetic", 35),
            ("Machine.RepeatPair", 20),
            ("Cells.MarkedCache", 8),
            ("Cells.MarkedLegacy", 8),
            ("Cells.Order", 24),
            ("Cells.Roots", 5),
            ("Cells.Sharing", 36),
            ("Cells.Chains", 26),
            ("Cells.Depth", 30),
            ("Cells.Reindex", 30),
            ("Cells.Minimum", 6),
            ("Cells.Admission", 2),
            ("Cells.Dense", 13),
            ("Cells.Predict", 3),
            ("Cells.Inverse", 15),
            ("Cells.Graph", 24),
            ("Cells.Payload", 20),
            ("Cells.Frames", 31),
            ("Cells.Width", 21),
            ("Cells.Visit", 25),
            ("Cells.Weight", 33),
            ("Cells.Import", 35),
            ("Cells.Early", 36),
            ("Cells.Fixed", 35),
            ("Cells.Forest", 32),
            ("Cells.Special", 32),
            ("Cells.Admit", 38),
            ("Cells.Derived", 34),
            ("Cells.Mixed", 28),
            ("Cells.Index", 26),
            ("Cells.Levels", 34),
            ("Cells.Envelope", 20),
            ("Cells.Window", 21),
            ("Cells.Reached", 24),
            ("Cells.Recompute", 21),
            ("Cells.Direct", 27),
            ("Cells.Union", 24),
            ("Cells.Layered", 23),
            ("Cells.Normal", 44),
            ("Cells.Boundary", 27),
            ("Cells.LZ", 43),
            ("Cells.Delta", 37),
            ("Cells.Segment", 27),
            ("DecisionMap.cellPayload", 6),
            ("Recovery.Archive", 15),
            ("Recovery.Joint", 17),
            ("Recovery.Close", 16),
            ("Successor", 20),
            ("RootUpdate", 10),
            ("Causal", 15),
            ("BalanceFlow", 12),
            ("Refund", 11),
            ("AccountPath", 13),
            ("Settlement", 14),
            ("Footprint", 14),
            ("StateRoots", 15),
            ("Rebind", 25),
            ("History", 24),
            ("Refusal", 18),
            ("Lease", 25),
            ("Cleanup", 33),
            ("Outbound", 35),
            ("Immediate", 15),
            ("QueueDelta", 39),
            ("StoredTree", 21),
            ("StateFrame", 32),
            ("Composition", 50),
            ("Delivery", 37),
        ]:
            prefix = (
                f"'{namespace}"
                if namespace == "DecisionMap.cellPayload"
                else f"'{namespace}."
            )
            names = [m for m in markers if m.startswith(prefix)]
            if len(set(names)) != count:
                raise ValueError(f"missing {namespace} theorem names")
            for name in names:
                fails(validate, group, data.replace(name, name[:-1] + "Changed'"))
    if group == "controls":
        fails(validate, group, data.replace("Rejected edit\n", "", 1))
        fails(validate, group, data + "Rejected edit\n")
        scripts = Path(__file__).parent.glob("*-negative.sh")
        if (
            sum(
                line.startswith("mutate ")
                for script in scripts
                for line in script.read_text().splitlines()
            )
            != 391
        ):
            raise ValueError("update mutation evidence count and documentation")
records = (
    "changed exit=1\nmissing exit=1\nduplicate exit=1\nextra exit=1\nrestored exit=0"
)
fails(check_controls, records + "\nchanged exit=0")
fails(check_controls, records.replace("exit=1", "exit=10"))
check_controls(records)
print("PASS evidence checks restored")

revs = ["a" * 40, "b" * 40, "c" * 40, "d" * 40]
tips = " ".join(revs[2:])
markers = [
    "Pool baseline followed by reviewed main replay " + tips,
    "Main transfer executor selected " + revs[3],
    "PASS reviewed executor pool and block replays " + tips,
]
for marker in markers:
    fails(check_main, "\n".join(markers).replace(marker, ""), revs)
check_main("\n".join(markers), revs)

# A matching import alone cannot enroll another revision for native replay.
with patch.object(compare, "source", return_value=b"import Transfer.Printed\n"):
    for key, extra in (
        (compare.PRINTED, []),
        *(
            (tree, ["Transfer/Conservation", "Transfer/Attempt"])
            for tree in compare.ATTEMPT_TREES
        ),
        ("0" * 40, None),
    ):
        with patch.object(compare, "run", return_value=key.encode()):
            if native_scope.reviewed("tip", native_scope.RUST_BASE) != (
                extra is not None and key not in compare.SEND_TREES
            ):
                raise ValueError("unexpected TOS tree admission")
            if extra is None:
                fails(compare.transfer_modules, Path("."), "tip")
            elif compare.transfer_modules(Path("."), "tip") != [
                "Transfer/Rules",
                "Transfer/Settle",
                *extra,
                "Transfer/Printed",
            ]:
                raise ValueError("wrong printed-rule dependencies")


# Distinguish proof-only revisions from revisions with new native code.
def check_cpp_groups():
    groups = compare.SEND_GROUPS
    if len(set(compare.SEND_TREES)) != len(compare.SEND_TREES):
        raise ValueError("overlapping production trees")
    for group in groups:
        for key in group:
            build, pins = native_scope.cpp_build(key)
            if build != group[0] or any(
                not re.fullmatch("[0-9a-f]{64}", h) for h in pins.values()
            ):
                raise ValueError("incorrect C++ build mapping")
    fails(native_scope.cpp_build, "0" * 40)
    for group in groups:
        with patch.dict(native_scope.CPP, {group[0]: {}}):
            fails(native_scope.cpp_build, group[-1])
        with (
            patch("full_evidence.tos_tree", return_value=group[-1]),
            patch.object(native_scope, "tos_tree", return_value=group[-1]),
        ):
            receipts = [
                native_scope.cpp_receipt(stage, revs[2])
                for stage in ("transfer", "pool-block", "profiles", "recovery")
            ]
            log = "\n".join(receipts)
            for line in receipts:
                fails(check_cpp, log.replace(line, ""), revs[2])
                fails(check_cpp, log + "\n" + line, revs[2])
            fails(check_cpp, log, revs[1])
            if not check_cpp(log, revs[2]):
                raise ValueError("missing integrated C++ check")
            for other in groups:
                if other == group:
                    continue
                with patch.object(native_scope, "tos_tree", return_value=other[-1]):
                    foreign = native_scope.cpp_receipt("transfer", revs[2])
                fails(check_cpp, log.replace(receipts[0], foreign), revs[2])
                fails(check_cpp, log + "\n" + foreign, revs[2])
        check_cpp_loader(group)
    print("PASS C++ build selection and cross-build receipt controls")


def check_cpp_loader(group):
    with (
        tempfile.TemporaryDirectory() as d,
        patch.dict(os.environ, LEANTOS_MAIN_TOOLS=d),
        patch.object(native_scope, "tos_tree", return_value=group[-1]),
    ):
        base = Path(d).resolve() / group[0]
        base.mkdir()
        fake = {
            name: hashlib.sha256(name.encode()).hexdigest()
            for name in native_scope.CPP_FILES
        }
        links = "".join(
            f"{name} => {base / name} (0x1)\n" for name in fake if name.endswith(".so")
        )
        for name in fake:
            (base / name).write_bytes(name.encode())
        with (
            patch.dict(native_scope.CPP, {group[0]: fake}),
            patch.object(native_scope, "run") as loader,
        ):
            for name in fake:
                (base / name).write_bytes(b"wrong")
                fails(native_scope.cpp_engines, "tip")
                (base / name).write_bytes(name.encode())
            loader.assert_not_called()
            for lib in ("libconformance-ref.so", "libemulator.so"):
                loader.return_value = links.replace(
                    str(base / lib), "/other/" + lib
                ).encode()
                fails(native_scope.cpp_engines, "tip")
            loader.return_value = links.encode()
            if native_scope.cpp_engines("tip") != fake or any(
                os.environ[var] != str(base / name)
                for var, name in (
                    ("TRANSFER_CLI", "conformance-ref-cli"),
                    ("TRANSFER_EMULATOR", "libemulator.so"),
                )
            ):
                raise ValueError("main C++ selection")


check_cpp_groups()

# Ignore only the time measurement of an otherwise identical emulator result.
with tempfile.TemporaryDirectory() as d:
    frozen, current = (Path(d) / name for name in ("old", "new"))
    answer = '{"transaction":"original","elapsed_time":0.1}'
    row = {"step": 1, "answer": answer}
    frozen.write_text(json.dumps(row))
    for changed in (
        {"step": 2},
        {"answer": answer.replace("original", "wrong")},
        {"answer": answer.replace(',"elapsed_time":0.1', "")},
        {"answer": answer.replace("0.1", "false")},
    ):
        current.write_text(json.dumps(row | changed))
        fails(compare_transfers, frozen, current)
    current.write_text(json.dumps(row).replace("0.1", "0.2"))
    compare_transfers(frozen, current)


# Every reviewed Rust execution tree must have a complete set of tools.
# The frozen 44ef2486 executor uses separate pins in rounds five and seven.
def check_tools(builds, codecs):
    if not builds or set(codecs) != set(builds) | {
        "ff2a0e5fb3601835d8689fcebecc9915351703ed"
    }:
        raise ValueError("unpaired Rust and codec trees")
    for key, codec in codecs.items():
        if not re.fullmatch("[0-9a-f]{40}", key):
            raise ValueError("invalid tree")
        digests = [codec]
        if key in builds:
            if set(builds[key]) != {"txn_execute", "block_conformance"}:
                raise ValueError("incomplete executor pair")
            digests.extend(builds[key].values())
        if any(not re.fullmatch("[0-9a-f]{64}", value) for value in digests):
            raise ValueError("invalid tool digest")


codecs = json.loads((compare.ROOT / "check/cells/tools.json").read_text())
builds = native_scope.BUILDS
key = next(iter(builds))
fails(check_tools, builds, {k: v for k, v in codecs.items() if k != key})
fails(check_tools, builds | {key: {}}, codecs)
fails(check_tools, builds, codecs | {key: "0" * 63})
fails(check_tools, builds | {key: builds[key] | {"txn_execute": "?" * 64}}, codecs)
check_tools(builds, codecs)


def check_buffer_tools(builds, codecs):
    base, updated = vm_profiles.BUILD, vm_profiles.CODEC_BUFFER
    if builds[updated] != builds[base] or codecs[updated] == codecs[base]:
        raise ValueError("whole-buffer codec must change only the codec binary")


updated = vm_profiles.CODEC_BUFFER
check_buffer_tools(builds, codecs)
fails(check_buffer_tools, builds | {updated: {}}, codecs)
fails(check_buffer_tools, builds, codecs | {updated: codecs[vm_profiles.BUILD]})
print("PASS paired native tool manifests", len(builds))
