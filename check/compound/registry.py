"""Normalize the assigned CP0 ranges and audit the restricted Stack driver."""

import hashlib
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def registry(text):
    rows = []
    for row in text.splitlines():
        start, on, width, version = row.split()
        rows.append((int(start, 16), int(on), int(width), int(version)))
    require(rows and rows[0][0] == 0 and rows[-1][0] < 2**24, "registry limits")
    spans = []
    for (first, on, bits, v), (last, *_) in zip(
        rows, rows[1:] + [(2**24,)], strict=True
    ):
        require(first < last, "registry order")
        byte = first >> 16
        if not on or byte not in (16, 17, 102, 108, *range(64, 96)):
            continue
        require(on == 1 and v == 0 and bits in (8, 16, 24), "registry width/version")
        unit = 1 << (24 - bits)
        require(first % unit == last % unit == 0, "registry alignment")
        spans.append((first, last, bits))
    require(len(spans) == 29, "interval count")
    return spans


def split(spans):
    result = []
    for first, last, bits in spans:
        unit = 1 << (24 - bits)
        for op in range(first >> 16, ((last - 1) >> 16) + 1):
            start = op << 16
            lo = (max(first, start) - start) // unit
            hi = (min(last, start + 65536) - start) // unit
            result.append((op, lo, hi, bits))
    return result


def model(root):
    src = (root / "check/vm/Machine.lean").read_text()
    before = "namespace Machine\n\ninductive Shuffle where"
    after = "#print axioms Machine.compoundBoundary\n"
    require(src.count(before) == src.count(after) == 1, "Machine boundaries")
    return src[src.index(before) : src.index(after) + len(after)]


def table(spans):
    sub = split(spans)
    return (
        "namespace Compound\nabbrev Slice := Nat × Nat × Nat × Nat\n"
        + "def registry : List Slice := [\n  "
        + ",\n  ".join(f"({op},{lo},{hi},{width})" for op, lo, hi, width in sub)
        + "\n]\nend Compound\n"
    )


def fingerprint(s):
    return hashlib.sha256(s.encode()).hexdigest()


def fragments(main, lib):
    def part(s, begin, end):
        require(s.count(begin) == 1, begin)
        i = s.index(begin)
        return s[i : s.index(end, i + len(begin))]

    dispatch = main.split("fn main() {")[1]
    prefix = dispatch.split(
        "        let a = next();\n        let b = next();\n        let c = next();\n        let d = next();\n        let e = next();\n        if op == 0 {"
    )[0]
    # Every branch preceding the common five-field row must bypass 512..1281.
    guards = re.findall(r"^        (\S.*)$", prefix, re.MULTILINE)
    require(
        guards[:2]
        == [
            "let mut next = || args.next().unwrap().parse::<u32>().unwrap();",
            "let op = next();",
        ],
        "dispatcher read",
    )
    require(guards[2:] and len(guards[2:]) % 2 == 0, "dispatcher shape")
    for test, end in zip(guards[2::2], guards[3::2], strict=True):
        m = re.fullmatch(r"if op == (\d+) \{", test)
        require(m and int(m[1]) >= 1282 and end == "}", "dispatcher shadow")
    return {
        "dynamic": part(main, "fn dynamic(", "\n}\n"),
        "tuple_result": part(main, "fn tuple_result(", "\n}\n"),
        "tuple_row": part(main, "fn tuple_row(", "\n}\n"),
        "operand": part(lib, "pub fn operand(", "\n}\n"),
        "room": part(lib, "pub fn room(", "\n}\n"),
        "tuple_width": part(lib, "pub fn tuple_width(", "\n}\n"),
        "tuple_meter": part(lib, "pub fn tuple_meter(", "\n}\n"),
        "stack": part(main, "struct Stack {", "fn compound("),
        "output": part(main, "fn compound(", "\n}\n"),
        "dispatch": dispatch[len(prefix) :].split("} else if op >= 256 {")[0],
        "exchange": part(lib, "pub fn exchange(", "\n}\n"),
        "meter": part(lib, "pub fn meter(", "\n}\n"),
    }


def translate(calls):
    body = calls.strip(" {},;").replace("(op & 15) as usize", "(op % 16)")
    steps = []
    for c in body.split(";"):
        match = re.fullmatch(r"self\.(swap|copy|drop_at)\((.*)\)", c.strip())
        require(match is not None, "unknown call")
        f, args = match.groups()
        require(f != "drop_at" or args == "0", "unexpected drop")
        s = {"swap": "exchange", "copy": "push", "drop_at": "pop"}[f]
        args = args.split(",")
        require(
            all(re.fullmatch(r"arg|[xyz0-9](?:\+[12])?|\(op % 16\)", v) for v in args),
            "unknown operand",
        )
        steps.append(s + " " + " ".join("(" + v + ")" for v in args))
    return "some [" + ", ".join(steps) + "]"


def lowering(stack):
    # Registration and non-linear branches are separately pinned below.
    lines = stack.split("match op {\n")[1].splitlines()
    calls = {}
    triples = []
    for line in lines:
        if re.match(r"                [0-7] => ", line):
            op, c = line.strip().split(" => ")
            require(int(op) == len(triples), "triple order")
            triples.append(f"    | {op} => " + translate(c))
        if not line.startswith("            0x"):
            continue
        op, c = line.strip().split(" => ")
        lo, hi = int(op.split("..=")[0], 16), int(op.split("..=")[-1], 16)
        if lo in (84, 85, 87, 94, 95, 108):
            continue
        for k in range(lo, hi + 1):
            if k == 16:
                calls[k] = "if y = 0 ∨ y ≥ z then none else " + translate(
                    c.split("else")[1]
                )
            else:
                calls[k] = translate(c)
    require(len(triples) == 8, "triple coverage")
    calls[84] = "match arg/4096 with\n" + "\n".join(triples) + "\n    | _ => none"
    calls[87] = "some [pop arg]"
    calls[95] = (
        "some (if y = 0 then List.replicate z (pop 0) else List.replicate y (push z))"
    )
    return "".join(f"  | {k} => {calls[k]}\n" for k in sorted(calls))


PINS = {
    "dynamic": "2aef5d7b6bd195f76674c450f2ab90b3a5bf3d24ad123f36250ca2a01e2fa760",
    "tuple_result": "9c7c33dc45f84d4aba1773b5d8fbcdb411f9ad98b9b7bbc43f465e41d3e832f0",
    "tuple_row": "13ab423f225b9c6e5d0d477c94d595843a8c89ad814de682f010c150a2d51c00",
    "operand": "b30aa3b9d5bed4fad225d8f0de81c64dca285a5477ccd8e2ba1fe108d90c2e43",
    "room": "cb88e3e9c439301b3613fae0348f6e21838bbfe6e33836795e536f95d1f671f2",
    "tuple_width": "21fc1f6ff9b684c5b94569163cf17f72b3d0308102b4a23b4a8ebdc0bd6d1bbc",
    "tuple_meter": "c87ca338c58ffcb088b128be94697723f898befda5897e79be863e44ffc3399c",
    "stack": "1cbc9dbe6e402d4c09e92700fd806e944bf7996da924b6da62bc1053373170f9",
    "output": "202929731a7207b9c981ee4c1b1da8c60d913356a3deb731db78cd3b06c18758",
    "dispatch": "4ed204d58306b62a9674cda32145e17d9478ad773a1d406f56d04eb44231f841",
    "exchange": "988774fa73b4ff3a558dab0a8e6e8d110f73f4c9a8d48f48159219812a14aca3",
    "meter": "7ad0cc1e2e5f0ffc962a798a8b26ebc9470a360e416cde61df0771f73ed76300",
}


def audit(main, lib, ordinary):
    parts = fragments(main, lib)
    expected = ordinary.split("  match op with\n")[1].split(
        "  | _ => none\ndef selected"
    )[0]
    require(lowering(parts["stack"]) == expected, "call sequence")
    for key, digest in PINS.items():
        require(fingerprint(parts[key]) == digest, key + " changed")


def verify_registry(text):
    spans = registry(text)
    # This universe is independent of the range file, including both holes.
    items = []
    for op in (16, 17, *range(64, 96), 102, 108):
        bits = 24 if op == 84 else 8 if 88 <= op <= 93 or op == 102 else 16
        for arg in range(
            16 if op == 108 else 0, 32768 if bits == 24 else 1 if bits == 8 else 256
        ):
            items.append((op, arg, bits))
    require(
        [(o, a, b) for o, l, h, b in split(spans) for a in range(l, h)] == items,
        "range coverage",
    )
    return spans
