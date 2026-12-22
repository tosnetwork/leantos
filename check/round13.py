"""Byte-level compact BOC round trips and native parser boundaries."""

import argparse
import base64
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path

from cells.cases import chain, examples
from compare import ROOT, controls, run
from native_scope import reviewed, tree
from round2 import RTOS, TOS
from round5 import BINARIES

HERE = ROOT / "check/cells"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def root(raw):
    # Independent projection for these canonical level-zero DAGs.
    pos = 11
    rows = []
    for _ in range(raw[6]):
        count = raw[pos] % 8
        end = pos + 2 + (raw[pos + 1] + 1) // 2
        rows.append((raw[pos:end], raw[end : end + count]))
        pos = end + count
    if pos != len(raw):
        raise ValueError("size")
    cells = {}
    for i in reversed(range(len(rows))):
        head, refs = rows[i]
        children = [cells[x] for x in refs]
        depths = b"".join(n.to_bytes(2, "big") for n, _ in children)
        hashes = b"".join(d for _, d in children)
        cells[i] = (
            max((n for n, _ in children), default=-1) + 1,
            hashlib.sha256(head + depths + hashes).digest(),
        )
    return cells[0][1].hex().upper()


def model(d, rows):
    os.environ["LEAN_PATH"] = str(d)
    (d / "Cells.lean").write_bytes((HERE / "Cells.lean").read_bytes())
    audit = run(d, "lean", "-DwarningAsError=true", "-o", "Cells.olean", "Cells.lean")
    if b"sorryAx" in audit or audit.count(b"'Cells.") != 10:
        raise ValueError(audit)
    print(audit.decode())
    data = "".join(" ".join(map(str, b)) + "\n" for _, b, _ in rows).encode()
    results = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", HERE / "Oracle.lean"],
        input=data,
        cwd=d,
    )
    binary = ROOT / "bazel-bin/cells_replay/cells_replay"
    for (key, raw, good), line in zip(rows, results.splitlines(), strict=True):
        expected = list(raw) if good else [256]
        actual = run(d, binary, *map(str, raw))
        if expected != list(map(int, line.split())) or expected != list(
            map(int, actual.split())
        ):
            raise ValueError((key, line, actual))
    print("PASS cells 49 structural rows", sha(data + results))


def native(d, rows, refs):
    config = json.loads((HERE / "tools.json").read_text())
    tools = Path(os.environ["CODEC_TOOLS"])
    binaries = [(Path(os.environ["TRANSFER_CLI"]), BINARIES["TRANSFER_CLI"])]
    for revision in dict.fromkeys(refs):
        key = tree(revision)
        binaries.append((tools / key / "codec_conformance", config[key]))
    cases = rows + [
        (str(depth), chain(depth), depth <= 1024) for depth in [1023, 1024, 1025]
    ]
    data = "".join(
        json.dumps({"type": "cell", "boc": base64.b64encode(b).decode()}) + "\n"
        for _, b, _ in cases
    ).encode()
    tos = Path(os.environ["FEE_TOS"])
    folder = tos / "test/conformance/vectors/codec/fixtures"
    if (
        sha(
            "".join(
                f.name + sha(f.read_bytes()) for f in sorted(folder.glob("*.json*"))
            ).encode()
        )
        != "f24028d59d253ce26bf52e91299f86db3df3dd9a599ea874da5a7b89b9ce4024"
    ):
        raise ValueError("corpus drift")
    baseline = None
    for binary, pin in binaries:
        if sha(binary.read_bytes()) != pin:
            raise ValueError(binary)
        out = subprocess.check_output([binary, "codec"], input=data, cwd=d)
        effects = [json.loads(line) for line in out.splitlines()]
        if baseline is None:
            baseline = effects
        for (key, raw, ok), row, expected in zip(cases, effects, baseline, strict=True):
            if row != expected or row["outcome"] != ("accepted" if ok else "rejected"):
                raise ValueError((key, row))
            if ok:
                if row["facts"] != {"canonical": True, "roots": 1} or row[
                    "reserialized_sha256"
                ] != sha(raw):
                    raise ValueError(key)
                if len(raw) <= 266 and row["root_hashes"] != [root(raw)]:
                    raise ValueError((key, row))
            elif row["reason"] != "boc":
                raise ValueError(key)
        result = run(
            d,
            "python3",
            tos / "test/conformance/runner/conformance.py",
            "run",
            "--target",
            binary,
            "--harness",
            "codec",
            *sorted(folder.glob("*.jsonl")),
        )
        if (
            result.decode().strip()
            != "compared 5040, equal 5040, mismatched 0, refused 0, skipped 0"
        ):
            raise ValueError(result[:160])
        print("PASS codec", binary, pin)
    print("PASS cells native 52 cases and 5040 fixtures per engine", len(binaries))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--main", action="store_true")
    controls()
    refs = [RTOS]
    if parser.parse_args().main:
        tips = tuple(
            run(ROOT.parent / r, "git", "rev-parse", "origin/main").decode().strip()
            for r in ["tos", "rtos"]
        )
        if tips != (TOS, RTOS) and not reviewed(*tips):
            raise ValueError(tips)
        refs.append(tips[1])
    rows = list(examples())
    if len({k for k, _, _ in rows}) != 49 or len(rows) != 49:
        raise ValueError("coverage")
    with tempfile.TemporaryDirectory() as tmp:
        model(Path(tmp), rows)
        if "CODEC_TOOLS" in os.environ:
            native(Path(tmp), rows, refs)
        else:
            print("SKIPPED native codec")
