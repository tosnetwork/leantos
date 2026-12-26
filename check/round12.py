"""Codepage zero dispatch and arithmetic and stack projections."""

import argparse
import base64
import bisect
import hashlib
import itertools
import json
import os
import subprocess
import tempfile
from pathlib import Path

import api_stack
import credit_return
import meter_cases
import return_chain
import vm_profiles
from action_cases import actions
from address_cases import addresses
from arg_flow_cases import arg_flows
from arithmetic_cases import arithmetic
from begins_cases import begins
from bit_store_cases import bit_stores
from bls_cases import bls_calls
from builder_cases import builders
from catch_cases import catches
from closure_cases import closures
from commit_cases import checkpoints
from compare import ROOT, compare, controls, parse, run, source
from config_cases import config_queries
from credit_cases import credits
from credit_native import replay as gas_fields
from custom_cases import extension_calls
from data_size_cases import data_sizes
from dict_prefix_cases import dict_prefixes
from dict_read_cases import dict_reads
from dict_wire_cases import dict_wires
from dict_write_cases import dict_writes
from digest_cases import digests
from division_cases import divisions
from exit_cases import exits
from flow_cases import flows
from gas_cases import gas_flows
from global_cases import global_regs
from integer_load_cases import integers
from integer_store_cases import integer_stores
from literal_cases import literals
from load_cases import loads
from loop_flow_cases import loop_flows
from metadata_cases import metadata
from native_scope import reviewed
from nested_cases import nested
from open_cases import opens
from page_cases import pages
from param_cases import param_reads
from push_cases import pushes
from read_cases import reads
from ref_flow_cases import ref_flows
from register_cases import registers
from repeat_cases import repeats
from round2 import RTOS, TOS
from round5 import BINARIES
from round11 import VM
from runvm_cases import child_calls
from signature_cases import public_ops
from slice_cases import slices
from special_end_cases import special_ends
from store_cases import stores
from throw_flow_cases import throw_flows
from tuple_cases import tuple_context, tuple_rows, tuple_text
from var_cases import variables
from vm_map import verify as verify_maps
from window_cases import windows

HERE = ROOT / "check/vm"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def context(row, version):
    if row[0] >= 1024:
        return tuple_context(row, version)
    op, x, y, n, null, budget = row
    opcode = bytes([op % 256])
    if 512 <= op < 768:
        byte = op - 512
        if byte == 0x54:
            opcode += y.to_bytes(2, "big")
        elif byte not in (*range(0x58, 0x5E), 0x66):
            opcode += bytes([y])
    code = (
        bytes.fromhex("b5ee9c720101010100")
        + bytes([len(opcode) + 2, 0, 0, 2 * len(opcode)])
        + opcode
    )
    stack = [{"type": "int", "value": str(i)} for i in [x, y]]
    if op >= 256:
        # Tag each slot with its top-relative index. Wire order is bottom first.
        n = x
        stack = [{"type": "int", "value": str(i)} for i in reversed(range(n))]
    if op >= 768:
        byte = op - 768
        if byte != 104:
            if null != 1:
                stack.append(argument(y))
            if byte in (99, 100) and null == 0:
                stack.append(argument(row[3]))
        n = len(stack)
    elif null:
        stack[1] = {"type": "null"}
    return {
        "code": base64.b64encode(code).decode(),
        "global_version": version,
        "stack": stack[:n],
        "gas": {"max": budget, "limit": budget},
    }


def registry(d, rev):
    for name in ["cp0_table.rs", "opcode_table.rs"]:
        (d / name).write_bytes(
            source(ROOT.parent / "rtos", rev, "vm/src/executor/engine/" + name)
        )
    (d / "table.rs").write_bytes((HERE / "table.rs").read_bytes())
    run(d, "rustc", "--edition=2021", "-O", "table.rs", "-o", "table")
    results = subprocess.run([d / "table"], check=True, capture_output=True)
    if results.stdout != (HERE / "ranges.tsv").read_bytes():
        raise ValueError("Rust registry")
    return list(map(int, results.stderr.splitlines()))


def rows():
    intervals = [
        line.split() for line in (HERE / "ranges.tsv").read_text().splitlines()
    ]
    starts = [int(row[0], 16) for row in intervals]
    for start, row in zip(starts, intervals, strict=True):
        for version in (16, 17, max(int(row[3]) - 1, 0)):
            for bits in (1, 8, 16, 24):
                unit = 2 ** (24 - bits)
                padded = start - start % unit
                _, a, b, v = intervals[bisect.bisect_right(starts, padded) - 1]
                yield (0, int(a), int(v), version, int(b), bits)
    for op in (160, 168):
        for x, y, n, null in [
            (0, 0, 0, 0),
            (1, 0, 1, 0),
            (1, 0, 2, 1),
            (0, 0, 2, 0),
            (2, 3, 2, 0),
            (65535, 65535, 2, 0),
        ]:
            for g in (1, 17, 18, 22, 23, 67, 68, 1000):
                yield op, x, y, n, null, g

    for op in range(64):
        if op in (16, 17):
            continue
        for n in range(18):
            for g in (1, 17, 18, 22, 23, 67, 68, 1000):
                yield 256 + op, n, 0, 0, 0, g

    yield from dynamic_rows()
    tuples = list(tuple_rows())
    if len({json.dumps(tuple_context(row, 17)) for row in tuples}) != 3884:
        raise ValueError("tuple coverage")
    yield from tuples
    yield from compound_rows()


NULL = 2147483646
NEGATIVE = 2147483647


def argument(x):
    if x == NULL:
        return {"type": "null"}
    return {"type": "int", "value": str(-1 if x == NEGATIVE else x)}


def dynamic_rows():
    for op in range(96, 108):
        if op == 102:
            continue
        pair = op in (99, 100)
        for gas in (1, 17, 18, 22, 23, 67, 68, 1000):
            if op == 104:
                for depth in (0, 1, 5, 255):
                    yield op + 768, depth, 0, 0, 0, gas
                continue
            # No operand, or only a single operand for a pair instruction.
            yield op + 768, 0, 0, 0, 1, gas
            if pair:
                yield op + 768, 0, NULL, 0, 2, gas
                args = [
                    (0, 0),
                    (0, 2),
                    (1, 2),
                    (3, 0),
                    (2, 3),
                    (3, 2),
                    (1, 1),
                    (NULL, NEGATIVE),
                    (NEGATIVE, NULL),
                    (NULL, 1),
                    (1, NEGATIVE),
                    (2**30 - 1, 2**30 - 1),
                ]
            else:
                args = [
                    (x, 0) for x in (0, 1, 2, 4, 5, 6, NEGATIVE, NULL, 2**30 - 1, 2**30)
                ]
            for x, y in args:
                for depth in (0, 1, 5):
                    yield op + 768, depth, x, y, 0, gas
        if op != 104:
            for x in (0, 1, 126, 252, 253, 254, 255):
                yield op + 768, 253 if pair else 254, x, 1 if pair else 0, 0, 1000


def compound_rows():
    # Every 8-bit immediate, selected three-register boundaries. Full depth
    # 256 is model-only because the client interface allows 255 inputs.
    for byte in (0x10, 0x11, *range(0x40, 0x60), 0x66, 0x6C):
        if byte == 0x54:
            args = [
                k * 4096 + x
                for k in range(8)
                for x in (0, 1, 0x012, 0x123, 0x321, 0x111, 0x10F, 0xF00, 0x0F0, 0xFFF)
            ]
            base = 34
        elif byte in (*range(0x58, 0x5E), 0x66):
            args = [0]
            base = 18
        else:
            args = range(16 if byte == 0x6C else 0, 256)
            base = 26
        for arg in args:
            n = min(arg + 1, 255) if byte in (0x11, 0x56, 0x57) else 32
            yield byte + 512, n, arg, 0, 0, 1000
            if arg % 256 in (0, 1, 16, 18, 33, 255):
                for depth in sorted({0, 1, 2, 3, 4, 15, 16, n - 1, n}):
                    for gas in (
                        base - 1,
                        base,
                        base + 4,
                        base + 5,
                        base + 49,
                        base + 50,
                    ):
                        yield byte + 512, depth, arg, 0, 0, gas
    for byte in (0x11, 0x56, 0x57):
        yield byte + 512, 256, 255, 0, 0, 1000


def original(d, cli, rust):
    tos = Path(os.environ["FEE_TOS"])
    rtos = Path(os.environ["FEE_RTOS"])
    for folder, count, pin in [
        (
            tos / "test/conformance/vectors/vm/fixtures",
            171253,
            "0ff556f637b5b3e96536977f898596406628eb87e88089c933bf1cf139fe58d0",
        ),
        (
            rtos / "vm/tests/data/conformance/vm/fixtures",
            10290,
            "83736045f8d80af4fc9f20d7b9e3c9f575c804d0bf3ef0e1149ae0cb35d1da83",
        ),
    ]:
        if (
            digest(
                "".join(
                    f.name + digest(f.read_bytes())
                    for f in sorted(folder.glob("*.json*"))
                ).encode()
            )
            != pin
        ):
            raise ValueError(folder)
        for bin in [cli, rust]:
            result = run(
                d,
                "python3",
                tos / "test/conformance/runner/conformance.py",
                "run",
                "--target",
                bin,
                "--harness",
                "vm",
                *sorted(folder.glob("*.jsonl")),
            )
            if (
                result.decode().strip()
                != f"compared {count}, equal {count}, mismatched 0, refused 0, skipped 0"
            ):
                raise ValueError(result[:256])
            print("PASS corpus", bin.name, count, flush=True)


def check_stack_codes(codes):
    # Expand the independent CP0 registry, including holes, rather than
    # deriving the expected set from the generators under test.
    starts = [line.split() for line in (HERE / "ranges.tsv").read_text().splitlines()]
    expected = set()
    for (start, assigned, bits, _), following in itertools.pairwise(starts):
        lo, hi = int(start, 16), int(following[0], 16)
        if lo >= 0x700000:
            break
        if assigned == "0":
            continue
        if bits == "24":
            # The eight 0x54 register triples each sample ten immediates.
            if not 0x540000 <= lo < hi <= 0x548000 or hi - lo != 4096:
                raise ValueError(start)
            for offset in (
                0,
                1,
                0x012,
                0x123,
                0x321,
                0x111,
                0x10F,
                0xF00,
                0x0F0,
                0xFFF,
            ):
                expected.add((lo + offset).to_bytes(3, "big"))
        elif bits in ("8", "16"):
            size = int(bits) // 8
            for word in range(lo, hi, 256 ** (3 - size)):
                expected.add(word.to_bytes(3, "big")[:size])
        else:
            raise ValueError(start)
    if codes != expected:
        raise ValueError(
            (
                "stack encodings",
                sorted(expected - codes)[:5],
                sorted(codes - expected)[:5],
            )
        )
    print("PASS CP0 stack encodings", len(codes))


def native_inputs(body, version):
    codes = set()
    lines = []
    for row in body:
        case = context(row, version)
        if row[0] >= 256:
            raw = base64.b64decode(case["code"], validate=True)
            # The single-cell envelope has thirteen bytes before its code.
            codes.add(raw[13:])
        lines.append(json.dumps(case))
    check_stack_codes(codes)
    return ("\n".join(lines) + "\n").encode()


def native(d, body, expected):
    cli = Path(os.environ["TRANSFER_CLI"])
    rust = Path(os.environ["ELECTOR_VM"])
    table = cli.parents[2] / "crypto/pq/test-vm-opcode-table"
    for binary, pin in [
        (cli, BINARIES["TRANSFER_CLI"]),
        (rust, VM),
        (table, "e126d5a22123e39e33e950720464190aefd2d6e60aecd7068570f9828c53b8f2"),
    ]:
        if digest(binary.read_bytes()) != pin:
            raise ValueError(binary)
    if run(d, table) != (HERE / "ranges.tsv").read_bytes():
        raise ValueError("C++ registry")
    for v in (16, 17):
        data = native_inputs(body, v)

        def feed(binary, data=data):
            return [
                json.loads(x)
                for x in subprocess.check_output(
                    [binary, "vm"], input=data, cwd=d
                ).splitlines()
            ]

        for key, c, r in zip(range(9072, 43757), feed(cli), feed(rust), strict=True):
            shuffle = key >= 9168
            base = key * 1000 if shuffle else key
            tuple_row = body[key - 9072][0] >= 1024
            val, rest = divmod(expected[base], 1000000 if tuple_row else 10000)
            stack = (
                [str(expected[base + j]) for j in range(val, 0, -1)]
                if shuffle
                else [str(val)]
            )
            if tuple_row:
                stack = tuple_text([expected[base + j] for j in range(1, val + 1)])
            gas, code = divmod(rest, 100)
            if c != r or (
                c["exit_code"],
                c["gas_used"],
                c["committed"],
                c["stack"],
            ) != (-14 if code == 14 else code, gas, code == 0, stack):
                raise ValueError((key, body[key - 9072], c, r, expected[base], stack))
    print("PASS VM 192 native arithmetic calls per client")
    print("PASS VM 17856 native shuffle calls per client")
    print("PASS VM 7768 native tuple calls per client")
    print("PASS VM 5388 native dynamic calls per client")
    print("PASS VM 38166 native compound calls per client, 3 model-only rows")
    original(d, cli, rust)


def main(d):
    parser = argparse.ArgumentParser()
    parser.add_argument("--main", action="store_true")
    controls()
    refs = [(TOS, RTOS)]
    tips = None
    if parser.parse_args().main:
        tips = tuple(
            run(ROOT.parent / r, "git", "rev-parse", "origin/main").decode().strip()
            for r in ["tos", "rtos"]
        )
        if tips not in refs:
            if not reviewed(*tips):
                raise ValueError(tips)
            refs.append(tips)
    os.environ["LEAN_PATH"] = str(d)
    (d / "Machine.lean").write_bytes((HERE / "Machine.lean").read_bytes())
    log = run(d, "lean", "-DwarningAsError=true", "-o", "Machine.olean", "Machine.lean")
    if b"sorryAx" in log or log.count(b"'Machine.") != 2039:
        raise ValueError(log)
    print(log.decode())
    wire = run(d, "lean", "-DwarningAsError=true", HERE / "GeneralWire.lean")
    if b"sorryAx" in wire or wire.count(b"'GeneralWire.") != 36:
        raise ValueError(wire)
    print(wire.decode())
    seed = run(d, "lean", "-DwarningAsError=true", HERE / "SeedContext.lean")
    if b"sorryAx" in seed or seed.count(b"'SeedContext.") != 34:
        raise ValueError(seed)
    print(seed.decode())
    digest_input = run(d, "lean", "-DwarningAsError=true", HERE / "DigestInput.lean")
    if b"sorryAx" in digest_input or digest_input.count(b"'DigestInput.") != 46:
        raise ValueError(digest_input)
    print(digest_input.decode())
    store_order = run(d, "lean", "-DwarningAsError=true", HERE / "StoreOrder.lean")
    if b"sorryAx" in store_order or store_order.count(b"'StoreOrder.") != 23:
        raise ValueError(store_order)
    print(store_order.decode())
    verify_maps(d)
    inputs = list(rows())
    # Truncating ADD (0xa0) to one bit selects 0x800000, with a 16-bit charge.
    if (0, 1, 0, 16, 16, 1) != inputs[
        [line[:6] for line in (HERE / "ranges.tsv").read_text().splitlines()].index(
            "a00000"
        )
        * 12
    ]:
        raise ValueError("short prefix was not zero padded")
    lines = [" ".join(map(str, [i, *row])) for i, row in enumerate(inputs)]
    data = ("\n".join(lines) + "\n").encode()
    raw = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", HERE / "Oracle.lean"],
        input=data,
        cwd=d,
    )
    expected = parse("Lean", raw)
    keys = set(range(9168))
    for i in range(9168, 43760):
        tuple_row = inputs[i][0] >= 1024
        size = expected[i * 1000] // (1000000 if tuple_row else 10000)
        if size > 258:
            raise ValueError("stack width")
        keys.update(range(i * 1000, i * 1000 + size + 1))
    if len(inputs) != 43760 or set(expected) != keys:
        raise ValueError("coverage")
    binary = ROOT / "bazel-bin/tvm_replay/tvm_replay"
    out = b"".join(
        run(d, binary, *" ".join(lines[i : i + 250]).split())
        for i in range(0, len(lines), 250)
    )
    compare("Rattle", out, expected)
    for pair in refs:
        if registry(d, pair[1]) != [expected[i] for i in range(9072)]:
            raise ValueError(pair)
        print(
            "PASS CP0 756 ranges 9072 dispatches 96 arithmetic 8928 shuffle 19086 compound 2694 dynamic 3884 tuple rows",
            *pair,
            digest(data + raw),
        )
    if "ELECTOR_VM" in os.environ:
        native(d, inputs[9072:43757], expected)
        gas_fields(d)
        if tips is not None:
            (d / "profiles.jsonl").touch(exist_ok=False)
    else:
        print("SKIPPED native VM")
    literals(d, binary, "ELECTOR_VM" in os.environ)
    arithmetic(d, binary, "ELECTOR_VM" in os.environ)
    slices(d, binary, "ELECTOR_VM" in os.environ)
    windows(d, binary, "ELECTOR_VM" in os.environ)
    begins(d, binary, "ELECTOR_VM" in os.environ)
    reads(d, binary, "ELECTOR_VM" in os.environ)
    loads(d, binary, "ELECTOR_VM" in os.environ)
    integers(d, binary, "ELECTOR_VM" in os.environ)
    metadata(d, binary, "ELECTOR_VM" in os.environ)
    opens(d, binary, "ELECTOR_VM" in os.environ)
    builders(d, binary, "ELECTOR_VM" in os.environ)
    stores(d, binary, "ELECTOR_VM" in os.environ)
    integer_stores(d, binary, "ELECTOR_VM" in os.environ)
    bit_stores(d, binary, "ELECTOR_VM" in os.environ)
    special_ends(d, binary, "ELECTOR_VM" in os.environ)
    pushes(d, binary, "ELECTOR_VM" in os.environ)
    flows(d, binary, "ELECTOR_VM" in os.environ)
    ref_flows(d, binary, "ELECTOR_VM" in os.environ)
    arg_flows(d, binary, "ELECTOR_VM" in os.environ)
    throw_flows(d, binary, "ELECTOR_VM" in os.environ)
    loop_flows(d, binary, "ELECTOR_VM" in os.environ)
    registers(d, binary, "ELECTOR_VM" in os.environ)
    exits(d, binary, "ELECTOR_VM" in os.environ)
    variables(d, binary, "ELECTOR_VM" in os.environ)
    pages(d, binary, "ELECTOR_VM" in os.environ)
    catches(d, binary, "ELECTOR_VM" in os.environ)
    closures(d, binary, "ELECTOR_VM" in os.environ)
    data_sizes(d, binary, "ELECTOR_VM" in os.environ)
    gas_flows(d, binary, "ELECTOR_VM" in os.environ)
    param_reads(d, binary, "ELECTOR_VM" in os.environ)
    global_regs(d, binary, "ELECTOR_VM" in os.environ)
    addresses(d, binary, "ELECTOR_VM" in os.environ)
    dict_wires(d, binary, "ELECTOR_VM" in os.environ)
    divisions(d, binary, "ELECTOR_VM" in os.environ)
    config_queries(d, binary, "ELECTOR_VM" in os.environ)
    dict_reads(d, binary, "ELECTOR_VM" in os.environ)
    dict_writes(d, binary, "ELECTOR_VM" in os.environ)
    dict_prefixes(d, binary, "ELECTOR_VM" in os.environ)
    actions(d, binary, "ELECTOR_VM" in os.environ)
    child_calls(d, binary, "ELECTOR_VM" in os.environ)
    bls_calls(d, binary, "ELECTOR_VM" in os.environ)
    extension_calls(d, binary, "ELECTOR_VM" in os.environ)
    checkpoints(d, binary, "ELECTOR_VM" in os.environ)
    repeats(d, binary, "ELECTOR_VM" in os.environ)
    credits(d, binary, "ELECTOR_VM" in os.environ)
    nested(d, binary, "ELECTOR_VM" in os.environ)
    digests(d, binary, "ELECTOR_VM" in os.environ)
    public_ops(d, binary, "ELECTOR_VM" in os.environ)
    if tips is not None and "ELECTOR_VM" in os.environ:
        vm_profiles.audit(d, tips)
        meter_cases.meter_cases(d, binary, tips)
        api_stack.verify(d, tips, binary)
        credit_return.verify(d, tips, binary)
        return_chain.verify(d, tips, binary)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp))
