"""Round six: certificate gates before signature verification."""

import argparse
import hashlib
import itertools
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from compare import ROOT, compare, controls, parse, run, source
from round2 import RTOS, TOS, section

HERE = ROOT / "check/certificates"
CAP = (2**64 - 1) // 3


def build(d, tos, rtos):
    def read(path):
        return source(ROOT.parent / "tos", tos, path)

    (d / "tos").mkdir()
    for file in ["tos/quorum.h", "formal/esbmc/include/tos/tos-types.h"]:
        (d / "tos" / Path(file).name).write_bytes(read(file))
    text = read("validator/consensus/simplex/certificate.cpp").decode()
    code = section(
        text,
        "std::vector<bool> voted(bus.validator_set.size(), false);",
        "for (const auto& [who, signature] : signatures)",
    )
    # Expose the accumulated weight on the insufficient branch only.
    marker = 'return td::Status::Error("Not enough signatures in certificate");'
    if code.count(marker) != 1:
        raise ValueError("C++ branch drift")
    (d / "certificate.inc").write_text(
        code.replace(marker, "return 2 * voted_weight + 1;")
    )
    for name, flags in [("cpp", []), ("portable", ["-DTOS_QUORUM_FORCE_PORTABLE"])]:
        run(
            d,
            "g++",
            "-O2",
            "-std=c++20",
            "-I.",
            *flags,
            HERE / "native.cpp",
            "-o",
            name,
        )
    rust = ROOT.parent / "rtos"
    (d / "quorum.rs").write_bytes(source(rust, rtos, "block/src/quorum.rs"))
    utils = source(rust, rtos, "rtos/simplex/src/utils.rs").decode()
    desc = source(rust, rtos, "rtos/simplex/src/session_description.rs").decode()
    (d / "threshold.rs").write_text(
        section(utils, "pub fn threshold_66(", "\n}") + "\n}\n"
    )
    (d / "session.rs").write_text(
        "impl SessionDescription {\n"
        + section(desc, "pub fn get_threshold_66(", "\n    }")
        + "\n    }\n}\n"
    )
    text = source(rust, rtos, "rtos/simplex/src/certificate.rs").decode()
    code = section(
        text,
        "let num_validators = desc.get_total_nodes();",
        "// Fixed C++ certificate.cpp completes index/duplicate/weight checks",
    )
    marker = section(
        code,
        'fail!(\n                "Not enough signatures in certificate:',
        "\n        }",
    )
    (d / "certificate.inc").write_text(
        "{\n"
        + code.replace(marker, "return Ok(2 * voted_weight + 1);")
        + "Ok(2 * voted_weight + 2)\n}"
    )
    shutil.copy(HERE / "native.rs", d)
    run(d, "rustc", "--edition=2021", "-O", "native.rs", "-o", "rust")
    (d / "Simplex").mkdir()
    (d / "Simplex/Quorum.lean").write_bytes(read("formal/lean/Simplex/Quorum.lean"))
    for name in ["Rules.lean", "Oracle.lean"]:
        shutil.copy(HERE / name, d)
    for name in ["Simplex/Quorum", "Rules"]:
        audit = run(
            d, "lean", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"
        )
        if b"sorryAx" in audit or (
            name == "Rules"
            and audit.count(
                b"depends on axioms: [propext, Classical.choice, Quot.sound]"
            )
            != 7
        ):
            raise ValueError(audit)
        print(audit.decode(), end="")


def certificates():
    for ws in [
        (1,),
        (1, 2),
        (1, 1, 1),
        (2, 3, 5),
        (1, 2, 3, 4),
        (CAP // 3,) * 3,
        (CAP - 1, 1),
    ]:
        n = len(ws)
        for m in range(n + 2):
            for ids in itertools.product(range(n + 1), repeat=m):
                yield (n, sum(ws), *ws, m, *ids)
        yield (n, sum(ws), *ws, 1, 2**32 - 1)
    # All subsets of eight members, in both orders for multi-signer sets.
    for ws in [(1,) * 8, (1, 2, 4, 8, 16, 32, 64, 128), (CAP - 7, 1, 1, 1, 1, 1, 1, 1)]:
        for m in range(9):
            for ids in itertools.combinations(range(8), m):
                yield (8, sum(ws), *ws, m, *ids)
                if m > 1:
                    yield (8, sum(ws), *ws, m, *reversed(ids))
    # Isolate checked-add behavior outside the admitted committee domain.
    for ws in [(0, 1), (CAP, 1), (1, 2**64 - 1), (2**64 - 1, 1)]:
        yield (2, CAP, *ws, 2, 0, 1)


def margins():
    for t in [*range(1, 31), CAP - 2, CAP - 1, CAP]:
        for f in sorted({0, t // 3, t // 3 + 1, t, 2 * ((2 * t + 2) // 3) - t}):
            if f <= t:
                for d in sorted({0, t - f, t // 3 - f - 1, t // 3 - f, t // 3 - f + 1}):
                    if 0 <= d <= t - f:
                        yield (0, t, f, d)


def replay(d, tos, rtos):
    print("sources", tos, rtos, flush=True)
    os.environ["LEAN_PATH"] = str(d)
    build(d, tos, rtos)
    for name, rows in [
        ("certificate", list(certificates())),
        ("bounds", list(margins())),
    ]:
        if len(set(rows)) != len(rows):
            raise ValueError("duplicate input")
        lines = [" ".join(map(str, (i, *row))) for i, row in enumerate(rows)]
        data = ("\n".join(lines) + "\n").encode()

        def feed(*cmd, data=data):
            return subprocess.check_output(cmd, input=data, cwd=d)

        oracle = feed("lean", "-DwarningAsError=true", "--run", "Oracle.lean")
        expected = parse("Lean", oracle)
        if set(expected) != set(range(len(rows))):
            raise ValueError("Lean row coverage")
        if name == "certificate":
            for engine in ["cpp", "portable", "rust"]:
                compare(engine, feed(d / engine), expected)
            invalid = sum(v == 0 for v in expected.values())
            below = sum(v % 2 for v in expected.values())
            print(
                "four-way",
                invalid,
                "invalid",
                below,
                "below",
                len(rows) - invalid - below,
                "sufficient",
            )
        else:
            print("model only", [list(expected.values()).count(i) for i in range(4)])
        driver = ROOT / "bazel-bin/certificates_replay/certificates_replay"
        output = b"".join(
            run(d, driver, *" ".join(lines[i : i + 200]).split())
            for i in range(0, len(lines), 200)
        )
        compare("LEANTOS " + name, output, expected)
        print(name, len(rows), "PASS", hashlib.sha256(data + oracle).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--main", action="store_true")
    args = parser.parse_args()
    controls()
    refs = [(TOS, RTOS)]
    if args.main:
        refs.append(
            tuple(
                run(ROOT.parent / r, "git", "rev-parse", "origin/main").decode().strip()
                for r in ["tos", "rtos"]
            )
        )
    for pair in refs:
        with tempfile.TemporaryDirectory() as tmp:
            replay(Path(tmp), *pair)
