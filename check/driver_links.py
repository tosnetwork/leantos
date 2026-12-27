"""Join reviewed driver projections to the proof locations used by their gates."""

import ast
import csv
import hashlib
import re

import byte_contracts
import stack_contracts
from compare import ROOT
from vm_map import REPLAY

COMMANDS = {
    "lean": "python3 check/ci-lean.py",
    "vm": "python3 check/vm_map.py",
    "compound": "python3 -IB check/compound/run.py",
    "relay": "python3 -IB check/extensions/run.py",
}
PINS = {
    "block_replay/src/main.rt": "e47e4efc22d863a628cd92878a3344856ffc121bdb95a9cf7469a65db107f311",
    "cells_replay/src/main.rt": "0960b52a7a267e9e8aaf67c22161dccbd8e2580a3c5fa7193d80f8bb3fc46ddd",
    "finality_replay/src/main.rt": "75ffa74e1421443eeb1d7c6b00d2bda6fc43e8439f65e3f0b45b3fb1758e43d5",
    "relay_replay/src/main.rt": "e892e33bb7817255ef92e2b208aac15c7bfcf33de3bad52af544cfbd71750d0b",
    "tvm_replay/src/main.rt": "43b413f993aa8727095bc38f294db370d249f85499d6b92d4b7a71e78b1e7631",
}
# Bind the reviewed function-to-fact assignments, including the four shared routes.
LINK_PIN = "04195293a3c6dd1fa20246ea619a261a7b647957993ef85d8a508d3a35973e02"


def read(path):
    return (ROOT / path).read_text()


def manifest(text, name):
    """Read literal inventories without executing the other audit scripts."""
    for node in ast.parse(text).body:
        if isinstance(node, ast.Assign) and any(
            isinstance(t, ast.Name) and t.id == name for t in node.targets
        ):
            return ast.literal_eval(node.value)
    raise ValueError("missing gate inventory " + name)


def positions(module):
    """These files use one explicit namespace at a time, with named ends."""
    namespace = ""
    declared, printed = {}, {}
    for pos, line in enumerate(read(module).splitlines(), 1):
        if line.startswith("namespace "):
            namespace = line.split()[1]
        elif line == "end " + namespace:
            namespace = ""
        elif m := re.match(r"^theorem (\w+)\b", line):
            name = namespace + "." + m[1]
            if name in declared:
                raise ValueError("duplicate declaration " + name)
            declared[name] = f"{module}:{pos}"
        elif line.startswith("#print axioms "):
            name = line.split()[-1]
            if "." not in name:
                name = namespace + "." + name
            if name in printed:
                raise ValueError("duplicate report " + name)
            printed[name] = f"{module}:{pos}"
    return declared, printed


def generated(script, marker):
    matches = [
        n
        for n, line in enumerate(read(script).splitlines(), 1)
        if line.strip() == marker
    ]
    if len(matches) != 1:
        raise ValueError("review report generator " + script)
    return f"{script}:{matches[0]}"


def audit_sites():
    main = manifest(read("check/ci-lean.py"), "EXPECTED")
    compound = "check/compound/run.py"
    relay = "check/extensions/run.py"
    modules = manifest(read(compound), "MODULES")
    extensions = manifest(read(relay), "THEOREMS")
    if "Audit" not in modules:
        raise ValueError("missing compound audit")
    dynamic = generated(
        compound,
        '"import TupleCommand\\n" + "".join(f"#print axioms {x}\\n" for x in names)',
    )
    external = generated(
        relay,
        'src + "".join("#print axioms " + name + "\\n" for name in inventory[module])',
    )
    files = {}
    sites = {}
    for fact, decl, report in table("DriverSites", "fact declaration report"):
        module = decl.partition(":")[0]
        if not re.fullmatch(r"check/\w+/\w+\.lean", module):
            raise ValueError("invalid driver module " + module)
        if module not in files:
            files[module] = positions(module)
        declarations, reports = files[module]
        if fact in sites or declarations.get(fact) != decl:
            raise ValueError("review driver declaration " + fact)
        _, folder, filename = module.split("/")
        stem = filename.removesuffix(".lean")
        namespace, _, name = fact.rpartition(".")
        site = reports.get(fact)
        if folder == "compound" and stem in modules:
            gate, site = "compound", dynamic
        elif (
            folder == "extensions"
            and namespace == stem
            and name in extensions.get(stem, ())
        ):
            gate, site = "relay", external
        elif folder == "bridge" and namespace == stem and name in REPLAY.get(stem, ()):
            gate = "vm"
        elif f"{folder}/{stem}" in main:
            gate = "lean"
        else:
            raise ValueError("unregistered driver proof " + fact)
        if site != report:
            raise ValueError("review driver report " + fact)
        sites[fact] = gate
    return sites


def table(name, header):
    rows = csv.reader(
        read("check/bridge/" + name + ".tsv").splitlines(), delimiter="\t"
    )
    if next(rows, None) != header.split():
        raise ValueError("review columns in " + name)
    return rows


def projections(sources, expected):
    for path, digest in PINS.items():
        if hashlib.sha256((ROOT / path).read_bytes()).hexdigest() != digest:
            raise ValueError("review driver source " + path)
    sites = audit_sites()
    byte_contracts.sources()
    if not byte_contracts.METHODS.keys() <= expected:
        raise ValueError("review byte conversion coverage")
    stack_contracts.sources()
    if not stack_contracts.METHODS.keys() <= expected:
        raise ValueError("review Stack driver coverage")
    compound = read("check/compound/run.py")
    grouped = manifest(compound, "COMMAND_REPORTS")
    methods = manifest(compound, "STACK_REPORTS")
    for method, names in methods.items():
        if method != "shared":
            grouped[method] = ["Compound.Mutable." + name for name in names]
    grouped["compound"] = ["Compound.agreement"]
    used = set()
    drivers = {}
    for src, key, gate, scope, domain, result, names in table(
        "DriverLinks", "source function gate scope domain observation facts"
    ):
        if (
            key in drivers
            or key not in expected
            or sources[key][0] != src
            or src.partition(":")[0] not in PINS
        ):
            raise ValueError("review driver location " + key)
        facts = names.split()
        if (
            not facts
            or len(set(facts)) != len(facts)
            or any(sites.get(n) != gate for n in facts)
        ):
            raise ValueError("review driver facts " + key)
        if gate == "compound" and facts != grouped.pop(
            key.removeprefix("tvm_replay."), None
        ):
            raise ValueError("review compound report assignment " + key)
        used.update(facts)
        if key in byte_contracts.METHODS:
            drivers[key] = byte_contracts.mapped(key, names)
            continue
        if key in stack_contracts.METHODS:
            drivers[key] = stack_contracts.mapped(key, names)
            continue
        drivers[key] = (
            "",
            names,
            domain,
            result,
            COMMANDS[gate],
            "manual projection, " + scope + ", no AnTT contract",
        )
    if grouped or drivers.keys() != expected or used != sites.keys():
        raise ValueError("incomplete driver coverage")
    if (
        hashlib.sha256(read("check/bridge/DriverLinks.tsv").encode()).hexdigest()
        != LINK_PIN
    ):
        raise ValueError("review function-to-proof assignments")
    return drivers
