"""Use only existing public fixtures. Operand contents are opaque to the VM model."""

import ast
import base64
import hashlib
import json
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECK = HERE.parent


def need(ok, label):
    if not ok:
        raise ValueError(label)


def constant(file, name):
    tree = ast.parse((CHECK / file).read_text())
    found = [
        n.value
        for n in tree.body
        if isinstance(n, ast.Assign)
        and isinstance(n.targets[0], ast.Name)
        and n.targets[0].id == name
    ]
    need(len(found) == 1, name)
    return ast.literal_eval(found[0])


def encode(ops):
    return base64.b64encode(
        bytes.fromhex("b5ee9c720101010100")
        + bytes([len(ops) + 2, 0, 0, len(ops) * 2])
        + ops
    ).decode()


def opcode(k):
    return bytes((249, 49 + k // 4, k % 4))


def chain(boc):
    # The pinned cell operands consist of ordinary byte-aligned linear chains.
    raw = base64.b64decode(boc, validate=True)
    need(raw[:5] == bytes.fromhex("b5ee9c7201"), "BOC flags")
    off = raw[5]
    n = raw[6]
    need(
        off in (1, 2) and n > 0 and raw[7:9] == bytes((1, 0)) and raw[9 + off] == 0,
        "BOC header",
    )
    need(len(raw) == 10 + off + int.from_bytes(raw[9 : 9 + off], "big"), "BOC size")
    pos = 10 + off
    for i in range(n):
        refs, size = raw[pos : pos + 2]
        need(refs == int(i + 1 < n) and size % 2 == 0, "cell kind")
        pos += 2
        yield raw[pos : pos + size // 2]
        pos += size // 2
        if refs:
            need(raw[pos] == i + 1, "chain order")
            pos += 1
    need(pos == len(raw), "trailing cells")


def load(tos):
    ref = constant("round2.py", "TOS")
    pins = constant("custom_cases.py", "PINS")
    out = []
    for k, (family, *ids) in enumerate(constant("custom_cases.py", "SOURCES")):
        path = f"{ref}:test/conformance/vectors/vm/fixtures/{family}."

        def raw(suffix, path=path):
            return subprocess.check_output(["git", "-C", tos, "show", path + suffix])

        blobs = json.loads(raw("blobs.json"))
        examples = raw("jsonl").splitlines()
        for t, i in enumerate(ids):
            ctx = json.loads(
                examples[i],
                object_hook=lambda obj, blobs=blobs: (
                    blobs[obj["blob"]] if obj.keys() == {"blob"} else obj
                ),
            )["context"]
            stack = ctx["stack"]
            need(
                hashlib.sha256(json.dumps(stack, sort_keys=True).encode()).hexdigest()
                == pins[2 * k + t],
                "fixture identity",
            )
            need(ctx["code"] == encode(opcode(k)), "opcode")
            out.append(stack)
    need(len(out) == 14, "fixture count")
    return out


def tracks(stacks):
    ids = {}
    rates = []
    for i, stack in enumerate(stacks):
        k = i // 2
        row = []
        if k == 1:
            row.append(20000)
        if k in (4, 5):
            row.append(2800)
        if k == 6:
            row.extend([500, 3000])
        for j, item in enumerate(x for x in reversed(stack) if x["type"] == "cell"):
            if k == 3 and j == 1:
                row.append(500 + 3 * 1067)
            cells = tuple(chain(item["boc"]))
            for at, blob in enumerate(cells):
                key = cells[at:]
                row.append(-ids.setdefault(key, len(ids) + 1))
                if k == 1 and blob:
                    row.append(len(blob))
        need(
            len([x for x in row if x < 0]) == len({x for x in row if x < 0}),
            "intra-call duplicate",
        )
        rates.append(row)
    return rates


def swap(a, b):
    return (len(b) - 1) * 16 + len(a) - 1


def pair(i, j, stacks, outputs, version, g):
    a = outputs[i]
    b = stacks[j]
    code = encode(opcode(i // 2) + bytes([0x55, swap(a, b)]) + opcode(j // 2))
    return {
        "code": code,
        "stack": [{"type": "int", "value": "41"}, {"type": "int", "value": "-7"}]
        + b
        + stacks[i],
        "global_version": version,
        "gas": {"limit": g, "max": 100000},
    }


def payloads():
    tags = constant("custom_cases.py", "OUTPUTS")
    return [
        tags[1 - t if k < 4 else 2 + 2 * (k - 4) + t]
        for k in range(7)
        for t in range(2)
    ]
