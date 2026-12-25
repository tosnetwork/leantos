"""Audit the original and newer executions of the 75 restricted CP0 intervals."""

import base64
import csv
import hashlib
import json
import os
import subprocess
from collections import Counter, defaultdict
from itertools import islice
from pathlib import Path

from compare import ROOT, run
from native_scope import cpp_engines, cpp_receipt, tree

HERE = ROOT / "check/vm"
BUILD = "62d1f112d2238f95b84e258e5fd40767204e8db7"
# Only the reviewed codec example, its fixtures and guide changed outside
# the formal sources. Keep the exception bound to this exact Git tree.
CODEC_BUFFER = "8ed3bb38910ca313f768f0f8c508412ad146b421"
RUST = "73ce84ee77e8fec98f2531ae3c7388d2ecbb555c73d51defe06634319bb1da9b"
PUBLIC = {"digest_cases", "signature_cases", "bls_cases", "custom_cases"}
OPEN = {
    "metadata_cases",
    "open_cases",
    "store_cases",
    "integer_store_cases",
    "bit_store_cases",
    "special_end_cases",
    "address_cases",
}
RECEIPT = (
    "PASS CP0 restricted profiles 59 public intervals 18884 matches 16 open intervals 11192 prior differences 12 restored 11180 remaining "
    + BUILD
    + " "
    + RUST
)
HEADER = [
    "start",
    "source",
    "rows",
    "returns",
    "exhausted",
    "exceptions",
    "prior_open",
    "restored",
    "still_open",
    "transcript_sha256",
]


def capture(d, source, v, cases, inputs, cpp, rs, *, opened):
    if (
        source not in (OPEN if opened else PUBLIC)
        or not (d / "profiles.jsonl").exists()
    ):
        return
    with (d / "profiles.jsonl").open("a") as out:
        for row, raw, c, r in zip(cases, inputs, cpp, rs, strict=True):
            if not raw.endswith("\n") or raw.count("\n") != 1:
                raise ValueError("VM input line")
            print(
                json.dumps([source, v, row[0], raw, c, r], separators=(",", ":")),
                file=out,
            )


def interval(source, k):
    if source == "digest_cases":
        return (
            0xF81000,
            0xF81100,
            0xF81400,
            0xF81500,
            0xF90000,
            0xF90100,
            0xF90200,
            0xF90300,
            0xF91600,
            0xF90400,
        )[k]
    if source == "signature_cases":
        return (
            0xF91000 + 256 * k
            if k < 6
            else 0xF92000 + 256 * (k - 6)
            if k < 13
            else 0xB7F921 + k - 13
        )
    if source == "bls_cases":
        return 0xF93000 + (0, 1, 2, 3, *range(16, 25), *range(32, 41), 48, 49)[k]
    if source == "custom_cases":
        return 0xF93100 + k // 4 * 256 + k % 4
    if source == "integer_store_cases":
        return (
            k << 16
            if k in (202, 203)
            else 0xCF0000
            if k < 8
            else 0xCF0800
            if k < 16
            else 0xCF2800
        )
    if source == "special_end_cases":
        return 0xCF2300
    if source == "address_cases":
        return 0xFA0000 + 256 * (k + 70)
    if source in ("metadata_cases", "open_cases"):
        return 0xD70000 + 256 * k
    if source in ("store_cases", "bit_store_cases"):
        return 0xCF0000 + 256 * k
    raise ValueError(source)


def coverage():
    return {
        int(a, 16): (int(b, 16), int(v), int(width), label)
        for a, b, v, width, _, label in (
            line.split("\t")
            for line in (HERE / "coverage.tsv").read_text().splitlines()
        )
    }


def decode(ctx, v, source, k, ranges):
    if ctx.pop("global_version") != v or v not in (16, 17):
        raise ValueError("profile version")
    start = interval(source, k)
    end, since, width, label = ranges[start]
    raw = base64.b64decode(ctx["code"], validate=True)
    if (
        raw[:9] != bytes.fromhex("b5ee9c720101010100")
        or raw[9] != len(raw) - 11
        or raw[10:12] != bytes(2)
        or raw[12] != 2 * (len(raw) - 13)
    ):
        raise ValueError("profile envelope")
    body = raw[13:]
    # The four seed programs end with GETPARAM. All other target
    # instructions occur after any setup code.
    if source == "digest_cases" and k < 4:
        if body[2:] != b"\xf8\x26":
            raise ValueError("seed suffix")
        body = body[:2]
    size = width // 8
    op = int.from_bytes(body[-size:], "big") << (24 - width)
    if (
        since > v
        or width not in (16, 24)
        or len(body) < size
        or not start <= op < end
        or ("native" in label) != (source in OPEN)
    ):
        raise ValueError("profile opcode")
    return f"{start:06x}"


def canonical(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode()


def compare(start, source, c, r, cc, rr):
    # The sole change in these rows is ENDXC checking child depths.
    mismatch = source in OPEN
    restored = start == "cf2300" and c["exit_code"] == 8 and r["exit_code"] == 0
    if (
        (c != r) != mismatch
        or canonical(cc) != canonical(c)
        or canonical(rr) != canonical(c if restored else r)
    ):
        raise ValueError(("profile mismatch", start))
    status = c["exit_code"]
    return (
        1,
        int(status in (0, 1)),
        int(status == -14),
        int(status not in (0, 1, -14)),
        int(mismatch),
        int(restored),
        int(mismatch and not restored),
    )


def driver(d, tool, env, payload):
    return [
        json.loads(line)
        for line in subprocess.check_output(
            [tool, "vm"], env=env, cwd=d, input=payload, timeout=90
        ).splitlines()
    ]


def summarize(stream, execute):
    ranges = coverage()
    totals = defaultdict(Counter)
    hashes = defaultdict(hashlib.sha256)
    seen = set()
    while block := list(islice(stream, 1024)):
        rows = [json.loads(line) for line in block]
        data = "".join(row[3] for row in rows).encode()
        cpp, rust = execute(data)
        for (source, v, k, raw, c, r), cc, rr in zip(rows, cpp, rust, strict=True):
            ctx = json.loads(raw)
            start = decode(ctx, v, source, k, ranges)
            digest = hashlib.sha256(canonical([v, ctx])).digest()
            if digest in seen:
                raise ValueError("duplicate VM profile input")
            seen.add(digest)
            key = (start, source, v)
            totals[key].update(dict(enumerate(compare(start, source, c, r, cc, rr))))
            hashes[key].update(canonical([ctx, c, r, cc, rr]))
    output = []
    for start, source in sorted({(s, m) for s, m, _ in totals}):
        a, b = (start, source, 16), (start, source, 17)
        if totals[a] != totals[b] or hashes[a].digest() != hashes[b].digest():
            raise ValueError("version correspondence")
        output.append(
            [
                start,
                source,
                *[str(totals[a][i]) for i in range(7)],
                hashes[a].hexdigest(),
            ]
        )
    return output


def profiles():
    blob = (HERE / "profiles.tsv").read_bytes()
    if (
        hashlib.sha256(blob).hexdigest()
        != "80577b7c6523941cccfe285ae6d8da5172a57c6ecb651d247cdf6adc61ad14cf"
    ):
        raise ValueError("profile manifest")
    head, *rows = csv.reader(blob.decode().splitlines(), delimiter="\t")
    if head != HEADER:
        raise ValueError("profile schema")
    return rows


def validate(log):
    if [s for s in log.splitlines() if s.startswith("PASS CP0 restricted")] != [
        RECEIPT
    ]:
        raise ValueError("profile receipt")


def check(rows, expected):
    if len(rows) != 75 or rows != expected:
        raise ValueError("CP0 profile transcript")


def tools(tos, rtos):
    repo = ROOT.parent / "rtos"
    key = tree(rtos)
    if key != CODEC_BUFFER and run(
        repo,
        "git",
        "diff",
        "--name-only",
        BUILD,
        key,
        "--",
        ".",
        ":(exclude)formal/",
        ":(exclude).github/workflows/formal.yml",
    ):
        raise ValueError("new VM build required")
    rust = Path(os.environ["LEANTOS_MAIN_TOOLS"]).resolve() / BUILD / "conformance"
    if hashlib.sha256(rust.read_bytes()).hexdigest() != RUST:
        raise ValueError("profile VM binary")
    original = os.environ.copy()
    try:
        if not cpp_engines(tos):
            raise ValueError("missing reviewed C++ VM")
        env = os.environ.copy()
    finally:
        for key in ("LD_LIBRARY_PATH", "TRANSFER_CLI", "TRANSFER_EMULATOR"):
            if key in original:
                os.environ[key] = original[key]
            else:
                os.environ.pop(key, None)
    return (env["TRANSFER_CLI"], env), (rust, original)


def audit(d, tips):
    pair = tools(*tips)
    with (d / "profiles.jsonl").open() as stream:
        actual = summarize(
            stream, lambda payload: [driver(d, *side, payload) for side in pair]
        )
    check(actual, profiles())
    print(cpp_receipt("profiles", tips[0]))
    print(RECEIPT)
