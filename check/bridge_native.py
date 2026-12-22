"""Rebuild the three native threshold checks from committed production sources."""

import argparse
import hashlib
import subprocess
import tempfile
from pathlib import Path

from bridge import HERE, witness
from compare import ROOT, run, source
from round2 import RTOS, TOS


def red_green(d, cmd, path, old, new, diagnostic):
    original = path.read_text()
    if original.count(old) != 1:
        raise ValueError(f"source drift in {path}: {old}")
    path.write_text(original.replace(old, new))
    try:
        r = subprocess.run(
            cmd,
            cwd=d,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            check=False,
        )
        print(r.stdout, flush=True)
        if not r.returncode or diagnostic not in r.stdout:
            raise ValueError(f"wrong mutation verdict: {old}")
        print("EXPECTED REJECTION", old, flush=True)
    finally:
        path.write_text(original)
    restored = subprocess.run(
        cmd,
        cwd=d,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
    )
    print(restored.stdout, flush=True)
    restored.check_returncode()
    return restored.stdout


def verify(d, tos, rtos):
    expr = witness()
    if expr != "(((2 * t) + 2) / 3)":
        raise ValueError("review machine widths before changing expression")
    print(
        "source pair",
        tos,
        rtos,
        "witness",
        hashlib.sha256(expr.encode()).hexdigest(),
        flush=True,
    )

    def copy(name, rev, files):
        for path in files:
            target = d / path
            target.parent.mkdir(parents=True, exist_ok=True)
            data = source(ROOT.parent / name, rev, path)
            target.write_bytes(data)
            print(hashlib.sha256(data).hexdigest(), path)

    copy("tos", tos, ["tos/quorum.h", "formal/esbmc/include/tos/tos-types.h"])
    cpp = (HERE / "native.cpp").read_text().replace("BRIDGE_EXPR", expr)
    (d / "native.cpp").write_text(cpp)
    for flags in [[], ["-DTOS_QUORUM_FORCE_PORTABLE"]]:
        cmd = [
            "esbmc",
            "native.cpp",
            "-I",
            "formal/esbmc/include",
            "-I",
            ".",
            *flags,
            "--function",
            "shared_threshold",
            "--std",
            "c++20",
            "--unsigned-overflow-check",
            "--timeout",
            "600",
        ]
        old = "((total_weight % 3) * 2 + 2)" if flags else "(t * 2 + 2)"
        out = red_green(
            d,
            cmd,
            d / "tos/quorum.h",
            old,
            old.replace("+ 2)", "+ 1)"),
            "FAILED       [shared_threshold.assertion.2]",
        )
        if "VERIFICATION SUCCESSFUL" not in out or "NOT CHECKED" in out:
            raise ValueError(flags)
    copy(
        "rtos",
        rtos,
        [
            "formal/kani/Cargo.toml",
            "formal/kani/Cargo.lock",
            "formal/kani/src/lib.rs",
            "block/src/quorum.rs",
            "rtos/simplex/src/decision_rule.rs",
            "rtos/simplex/src/parent_rule.rs",
            "formal/kani/src/parent_proofs.rs",
            "formal/kani/src/decision_proofs.rs",
            "formal/kani/src/quorum_proofs.rs",
        ],
    )
    crate = d / "formal/kani"
    flags = []
    modules = (crate / "src/lib.rs").read_text()
    if "mod settlement;" in modules:
        copy(
            "rtos",
            rtos,
            ["executor/src/settlement.rs", "formal/kani/src/settlement_proofs.rs"],
        )
        flags = ["-Z", "stubbing"]
    # The selected harness still builds the complete Kani crate. Copy
    # only the known source paths, from the same commit as lib.rs.
    if "mod rules;" in modules:
        copy("rtos", rtos, ["formal/rules/settlement.rs"])
    if "mod send_adapter;" in modules:
        copy(
            "rtos",
            rtos,
            ["executor/src/send_adapter.rs", "formal/kani/src/adapter_proofs.rs"],
        )
        if "mod plain_fields;" in (crate / "src/adapter_proofs.rs").read_text():
            copy("rtos", rtos, ["executor/src/plain_fields.rs"])
    module = crate / "src/quorum_proofs.rs"
    with module.open("a") as f:
        f.write("\n" + (HERE / "native.rs").read_text().replace("BRIDGE_EXPR", expr))
    out = red_green(
        crate,
        ["cargo", "kani", *flags, "--harness", "shared_threshold"],
        d / "block/src/quorum.rs",
        "(2 * total as u128 + 2)",
        "(2 * total as u128 + 1)",
        "Failed Checks: assertion failed: u128::from(q) == expected",
    )
    if (
        "VERIFICATION:- SUCCESSFUL" not in out
        or "1 successfully verified harnesses" not in out
    ):
        raise ValueError("Kani did not certify the harness")
    print("PASS shared threshold: C++ wide, C++ portable, Rust")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--main", action="store_true")
    args = parser.parse_args()
    pairs = [(TOS, RTOS)]
    if args.main:
        pairs.append(
            tuple(
                run(ROOT.parent / r, "git", "rev-parse", "origin/main").decode().strip()
                for r in ("tos", "rtos")
            )
        )
    for pair in dict.fromkeys(pairs):
        with tempfile.TemporaryDirectory() as tmp:
            verify(Path(tmp), *pair)
