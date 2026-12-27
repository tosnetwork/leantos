"""Independent Lean audit, with an optional check of the built Rattle program."""

import argparse
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from registry import HERE, ROOT, audit, model, require, split, table, verify_registry

MODULES = (
    "Machine",
    "Registry",
    "Segments",
    "Ordinary",
    "Blocks",
    "All",
    "Mutable",
    "CommandBase",
    "DynamicCommand",
    "DynamicRoute",
    "DynamicMarker",
    "TupleCommand",
    "Audit",
)


# Reports are scoped to the shared helper model and four Stack methods.
STACK_REPORTS = {
    "shared": ("len", "get", "repr", "castExact", "sticky", "underflow"),
    "Stack.swap": ("swapExact",),
    "Stack.copy": ("copyExact",),
    "Stack.drop_at": (
        "dropExact",
        "popExact",
        "dropZero",
        "already",
        "commute",
        "many",
    ),
    "Stack.run": (
        "step",
        "halt",
        "execute",
        "tagged",
        "rotated",
        "reversed",
        "removed",
        "ordinary",
        "runExact",
        "compoundExact",
        "wireExact",
    ),
}


COMMAND_REPORTS = {
    "dynamic": [
        "DynamicCommand.removeOne",
        "DynamicCommand.pullExact",
        "DynamicCommand.prefixReverse",
        "DynamicCommand.blocks",
        "DynamicCommand.insertExact",
        "DynamicCommand.trimExact",
        "DynamicCommand.loseExact",
        "DynamicCommand.first",
        "DynamicCommand.rollback",
        "DynamicCommand.swapValues",
        "DynamicCommand.vectorExact",
        "DynamicCommand.faultExact",
        "DynamicCommand.roomSafe",
        "DynamicCommand.receiptExact",
        "DynamicCommand.lengthBound",
        "DynamicCommand.keyBound",
        "DynamicCommand.entryExact",
        "DynamicCommand.allTokens",
        "DynamicCommand.retained",
        "DynamicRoute.domain",
        "DynamicRoute.actual",
        "DynamicRoute.code",
        "DynamicRoute.bounded",
        "DynamicRoute.unary",
        "DynamicRoute.normalized",
        "DynamicRoute.model",
        "DynamicRoute.route",
        "DynamicRoute.selector",
        "DynamicRoute.retained",
        "DynamicRoute.tags",
        "DynamicRoute.payload",
        "DynamicRoute.full",
        "DynamicRoute.linked",
        "DynamicRoute.dataNext",
        "DynamicRoute.dataPair",
        "DynamicRoute.lostUnary",
        "DynamicRoute.lostBoth",
        "DynamicRoute.lostTop",
        "DynamicRoute.extraMarker",
        "DynamicRoute.incompatible",
        "DynamicRoute.free",
        "DynamicRoute.suffix",
        "DynamicRoute.restoredSlot",
        "DynamicRoute.recovery",
        "DynamicRoute.agreesExact",
        "DynamicRoute.packetIff",
        "DynamicRoute.receiptIff",
        "DynamicRoute.streamIff",
    ],
    "tuple_result": [
        "TupleCommand.padExact",
        "TupleCommand.writeExact",
        "TupleCommand.targetSafe",
        "TupleCommand.suffix",
        "TupleCommand.readExact",
        "TupleCommand.typedExact",
        "TupleCommand.treeExact",
        "TupleCommand.insertExact",
        "TupleCommand.rawExact",
    ],
    "tuple_row": [
        "TupleCommand.soundTyped",
        "TupleCommand.select",
        "TupleCommand.soundTrial",
        "TupleCommand.finishExact",
        "TupleCommand.receiptExact",
        "TupleCommand.bound",
        "TupleCommand.header",
        "TupleCommand.keys",
        "TupleCommand.entryExact",
        "TupleCommand.allTokens",
        "TupleCommand.retained",
    ],
}


def check_context(source):
    """Bind the manual stack projection to the reviewed input builder."""
    context = source[source.index("def context(") : source.index("def registry(")]
    arguments = source[source.index("NULL = ") : source.index("def dynamic_rows(")]
    require(
        hashlib.sha256((context + arguments).encode()).hexdigest()
        == "01dd6d2cf63c63668d7199fffbd4a3684e76b3811c6bcd9c98a8c08cc63ccf10",
        "dynamic context changed",
    )


def command_base():
    """Import the two reference models and the lemmas used by the commands."""
    src = (ROOT / "check/vm/Machine.lean").read_text()
    blocks = ["import Mutable"]
    for name in ("Dynamic", "Tuples"):
        ns = "Machine." + name
        start, end = "namespace " + ns, "end " + ns
        sections = re.findall(
            "^" + re.escape(start) + r"$.*?^" + re.escape(end) + "$",
            src,
            re.MULTILINE | re.DOTALL,
        )
        require(len(sections) == 2, ns + " sections")
        # Later compound theorems depend on additional machine definitions.
        if name == "Dynamic":
            body, sep, _ = sections[1].partition("theorem pickSingle ")
            require(sep, "dynamic boundary")
            sections[1] = body + end
        blocks.extend(sections)
    return "\n".join(blocks) + "\n"


def cases(spans):
    for op, lo, hi, bits in split(spans):
        for arg in range(lo, hi):
            n = arg + 1 if op in (17, 86, 87) else 32
            yield op, arg, n, 1000
        base = 10 + bits
        for arg in sorted({lo, hi - 1}):
            for n in (0, 256):
                for g in (base - 1, base, base + 4, base + 5, base + 49, base + 50):
                    yield op, arg, n, g


def rows(spans):
    return [
        (i, op + 512, n, arg, 0, 0, g)
        for i, (op, arg, n, g) in enumerate(cases(spans), 1)
    ]


def serialize(rows):
    return "".join(" ".join(map(str, row)) + "\n" for row in rows).encode()


def lean(temp, *args, **opts):
    return subprocess.run(
        ["lean", "-j1", "-M1536", "-DwarningAsError=true", *args],
        env={**os.environ, "LEAN_PATH": str(temp)},
        cwd=temp,
        capture_output=True,
        check=False,
        timeout=180,
        **opts,
    )


def compile_all(temp):
    names = []
    (temp / "CommandBase.lean").write_text(command_base())
    for name in MODULES:
        path = temp / (name + ".lean")
        if name == "Audit":
            require(len(names) == len(set(names)) == 163, "theorem inventory")
            command_names = [x for group in COMMAND_REPORTS.values() for x in group]
            require(
                [
                    x
                    for x in names
                    if x.startswith(
                        ("DynamicCommand.", "DynamicRoute.", "TupleCommand.")
                    )
                ]
                == command_names,
                "command reports",
            )
            registered = {
                "Compound.Mutable." + theorem
                for group in STACK_REPORTS.values()
                for theorem in group
            }
            require(
                {x for x in names if x.startswith("Compound.Mutable.")} == registered,
                "mutable stack reports",
            )
            path.write_text(
                "import DynamicMarker\nimport TupleCommand\n"
                + "".join(f"#print axioms {x}\n" for x in names)
            )
        if not path.exists():
            src = (HERE / path.name).read_text()
            path.write_text(src)
            for line in src.splitlines():
                if line.startswith("namespace "):
                    namespace = line.split()[1]
                if line.startswith("theorem "):
                    names.append(namespace + "." + line.split()[1])
        proc = lean(temp, "-o", name + ".olean", path.name)
        if proc.returncode:
            raise RuntimeError(proc.stdout.decode() + proc.stderr.decode())
        lines = proc.stdout.decode().splitlines()
        require(
            not proc.stderr
            and all(
                re.fullmatch(
                    r"'[\w.]*' (?:does not depend on any axioms|depends on axioms: \[(?:propext|Classical.choice|Quot.sound)(?:, (?:propext|Classical.choice|Quot.sound))*\])",
                    line,
                )
                for line in lines
            ),
            "unexpected compiler output " + name + repr(lines[:8]),
        )
        if name == "Audit":
            require([x.split("'")[1] for x in lines] == names, "axiom coverage")
            print("Lean declarations", len(names), "audited")


def controls(temp, main, lib, ordinary, ranges):
    samples = [
        (main, "if op == 2000 {", "if op == 1159 {", "dispatcher shadow"),
        (main, "s.swap(0,a);", "s.swap(1,a);", "dynamic changed"),
        (main, "if k == 13 {", "if k == 12 {", "tuple_result changed"),
        (main, "out.len()*1000000+gas", "out.len()*10000+gas", "tuple_row changed"),
        (lib, "if x + y > n { 2 }", "if x + y >= n { 2 }", "room changed"),
        (lib, "used += extra as u16;", "used += 1;", "tuple_meter changed"),
        (main, "self.slots[i] = a;", "self.slots[i] = b;", "stack changed"),
        (
            main,
            "self.slots.insert(0,value);",
            "self.slots.push(value);",
            "stack changed",
        ),
        (main, "self.slots.remove(i);", "self.slots.remove(0);", "stack changed"),
        (main, "self.swap(1,3);", "self.swap(1,2);", "call sequence"),
        (main, "rotate_left(z+1)", "rotate_left(y+1)", "stack changed"),
        (main, "self.drop_at(z);", "self.drop_at(y);", "stack changed"),
        (main, "z..z+y+2", "z..z+y+1", "stack changed"),
        (main, "if op == 2000 {", "if op == 597 {", "dispatcher shadow"),
        (main, "op-512,a,b,e", "op-512,b,a,e", "dispatch changed"),
        (
            lib,
            "base + if fault == 0 { 5u8 }",
            "base + if fault == 0 { 4u8 }",
            "meter changed",
        ),
        (ranges, "6c1000\t1", "6c1100\t1", "range coverage"),
        (ranges, "547000\t1", "547000\t0", "interval count"),
    ]
    for data, before, after, expected in samples:
        require(before in data, expected + " target")
        bad = data.replace(before, after, 1)
        try:
            if data is ranges:
                verify_registry(bad)
            else:
                audit(
                    bad if data is main else main, bad if data is lib else lib, ordinary
                )
        except ValueError as exc:
            require(str(exc) == expected, str(exc) + " vs " + expected)
        else:
            raise ValueError("accepted " + expected)
    print("Rejected", len(samples), "source and range mutations")
    for index in (0x548000, 0x6C0000, 0x6C0F00):
        op = index >> 16
        arg = (index & 65535) if op == 84 else (index >> 8) & 255
        line = f"example : Compound.accepts {op} {arg} = true := by decide +kernel\n"
        (temp / "Gap.lean").write_text("import Mutable\n" + line)
        p = lean(temp, "Gap.lean")
        require(
            p.returncode == 1
            and p.stdout.count(b"error:") == 1
            and b"Gap.lean:2:" in p.stdout
            and b"false" in p.stdout,
            "gap witness",
        )
    print("Rejected 3 invalid encodings in Lean")


# Generated by the Lean model, checked against tvm_replay and both native clients.
INPUT_SHA256 = "80f71a8c25439f082a30a25469a07ebba3f85ed045743db5321a5f77fec4874c"
WIRE_SHA256 = "6787d6ee620c63af573f709778a8c46f8a164d79c4bb7ca92140c73e4051fbf4"


def verify_wire(stream):
    digest = hashlib.sha256(stream).hexdigest()
    require(digest == WIRE_SHA256, "compound replay digest")
    return digest


def verify_inputs(data, spans):
    require(len(data) == 40899, "compound request count")
    require(len({r[1:] for r in data}) == len(data), "duplicate requests")
    primary = [(i - 512, a) for _, i, _, a, _, _, gas in data if gas == 1000]
    assigned = [(op, a) for op, lo, hi, _ in split(spans) for a in range(lo, hi)]
    require(primary == assigned, "compound primary coverage")
    stream = serialize(data)
    require(hashlib.sha256(stream).hexdigest() == INPUT_SHA256, "compound input digest")
    return stream


def replay(temp, spans, binary, clients):
    data = rows(spans)
    stream = verify_inputs(data, spans)
    # Omitting 0x1002 can leave every result unchanged as both rows fail.
    require(data[2] == (3, 528, 32, 2, 0, 0, 1000), "negative control target")
    for arg, reason in ((3, "compound primary coverage"), (2, "compound input digest")):
        changed = data.copy()
        changed[2] = (3, 528, 31, arg, 0, 0, 1000)
        try:
            verify_inputs(changed, spans)
        except ValueError as exc:
            require(str(exc) == reason, str(exc))
        else:
            raise ValueError("accepted changed compound inputs")
    (temp / "Replay.lean").write_bytes((HERE / "Replay.lean").read_bytes())
    result = lean(temp, "--run", "Replay.lean", input=stream)
    if result.returncode or result.stderr:
        raise RuntimeError(result.stdout[-600:].decode() + result.stderr.decode())
    digest = verify_wire(result.stdout)
    for changed in (result.stdout[:-1], result.stdout + b"0 0\n"):
        try:
            verify_wire(changed)
        except ValueError as exc:
            require(str(exc) == "compound replay digest", str(exc))
        else:
            raise ValueError("accepted altered replay")
    if clients:
        from native import check

        check(temp, clients, data, result.stdout)
    if binary:
        actual = hashlib.sha256()
        for start in range(0, len(data), 160):
            actual.update(
                subprocess.check_output(
                    [binary, *serialize(data[start : start + 160]).decode().split()],
                    cwd=temp,
                    timeout=30,
                )
            )
        require(actual.hexdigest() == digest, "Rattle replay")
    print(
        "Requests",
        len(data),
        "wire",
        digest,
        "Rattle",
        "matched" if binary else "not requested",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--driver", type=Path, help="also compare the compiled tvm_replay output"
    )
    parser.add_argument(
        "--clients",
        type=Path,
        nargs=2,
        metavar=("CPP", "RUST"),
        help="also compare two native VM programs",
    )
    parser.add_argument(
        "--antt",
        action="store_true",
        help="also check all fifteen mutable method fields with AnTT",
    )
    opts = parser.parse_args()
    sys.path.insert(0, str(ROOT / "check"))
    import stack_contracts

    clients = [p.resolve(strict=True) for p in opts.clients or []]
    require(len(set(clients)) == len(clients), "duplicate VM")
    driver = opts.driver.resolve(strict=True) if opts.driver else None
    ranges = (ROOT / "check/vm/ranges.tsv").read_text()
    src = (ROOT / "tvm_replay/src/main.rt").read_text()
    lib = (ROOT / "tvm/src/lib.rt").read_text()
    ordinary = (HERE / "Ordinary.lean").read_text()
    spans = verify_registry(ranges)
    audit(src, lib, ordinary)
    check_context((ROOT / "check/round12.py").read_text())
    methods = re.findall(r"^    fn (\w+)\(", src.split("fn compound(")[0], re.MULTILINE)
    require(
        ["Stack." + method for method in methods]
        == [k for k in STACK_REPORTS if k != "shared"],
        "stack methods",
    )
    print(
        "Checked",
        len(spans),
        "intervals,",
        len(split(spans)),
        "slices,",
        sum(h - l for _, l, h, _ in split(spans)),
        "encodings",
        flush=True,
    )
    with tempfile.TemporaryDirectory() as directory:
        temp = Path(directory)
        (temp / "Registry.lean").write_text(table(spans))
        (temp / "Machine.lean").write_text(model(ROOT))
        compile_all(temp)
        markers = lean(temp, "--run", str(HERE / "MarkerCases.lean"))
        require(
            markers.returncode == 0
            and not markers.stderr
            and markers.stdout == b"108 72 108 440 88 192 360 432 648 2168 400 888\n",
            "noncanonical dynamic marker partition " + repr(markers.stdout[:200]),
        )
        print("Checked 5904 extra noncanonical dynamic marker rows")
        stack_contracts.audit(temp, lean, opts.antt)
        controls(temp, src, lib, ordinary, ranges)
        replay(temp, spans, driver, clients)


if __name__ == "__main__":
    main()
