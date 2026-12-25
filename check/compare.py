"""Replay pinned native quorum functions against Simplex.threshold and LEANTOS."""

import argparse
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOS = "9eb45461ccb653cf0ed8997ee13f62ec049ab392"
RTOS = "aff10f52f35306bf772e2b2f951c2d7116a9a74d"
VECTOR_HASH = "b6ad5018cca4887fcc281add80bb87ca51a077092671f4c159eace81da453d5c"


def run(cwd, *cmd):
    try:
        return subprocess.check_output(cmd, cwd=cwd)
    except subprocess.CalledProcessError as error:
        sys.stderr.buffer.write(error.output)
        raise


def source(repo, rev, path):
    return run(repo, "git", "show", f"{rev}:{path}")


def parse(name, raw):
    rows = {}
    for line in raw.decode("ascii").splitlines():
        t, q = map(int, line.split())
        if line != f"{t} {q}" or not (0 <= t < 2**64 and 0 <= q < 2**64):
            raise ValueError(f"{name}: malformed row {line!r}")
        if t in rows:
            raise ValueError(f"{name}: duplicate input {t}")
        rows[t] = q
    if not rows:
        raise ValueError(f"{name}: no rows")
    return rows


def compare(name, raw, expected):
    got = parse(name, raw)
    for t in sorted(got.keys() | expected.keys()):
        if t not in got or t not in expected or got[t] != expected[t]:
            raise ValueError(
                f"{name}: input {t}, expected {expected.get(t)}, got {got.get(t)}"
            )


def controls():
    """Check process exit codes as well as localization of the fault."""
    for case, data, detail in [
        ("changed", b"1 0\n", "input 1"),
        ("missing", b"", "input 1"),
        ("duplicate", b"1 1\n1 1\n", "duplicate input 1"),
        ("extra", b"1 1\n2 2\n", "input 2"),
        ("restored", b"1 1\n", None),
    ]:
        result = subprocess.run(
            [sys.executable, __file__, "--control", case],
            input=b"0 0\n" + data,
            capture_output=True,
            check=False,
        )
        if detail is None:
            result.check_returncode()
        elif (
            result.returncode != 1 or f"{case}: {detail}" not in result.stderr.decode()
        ):
            raise RuntimeError(f"wrong response for {case}: {result}")
        else:
            print("EXPECTED REJECTION", result.stderr.decode().strip())


# Merge commits may have a new identity. Only these exact trees add printed rules.
PRINTED = "e3a6f3bc5bdcd11e0109119c9cb01012344a7dc6"
SEND_BASE = (
    "4f3de5f22944951002d7ed47c5b0878ff4d79bc9",  # production integration
    "9f9ce0315f35acc3fe6055141f1b1ea78f14ff1d",  # publication proof
    "0871288cfe47788da3ead6ecd29582e322573c28",  # entry proof
    "0197d2db06bbbacab359c4b2a60fe6d672c3aec1",  # trial and retry proofs
)
# New gas-price readers require a separate build, including on proof branches.
SEND_GAS = (
    "a1e2acdb4474326448e66e673a0425509f8066aa",  # publication + gas
    "8a527622f09693403303befdb1b68325634ad10c",  # entry + gas
    "d764eeefebae597e0fb91ea112b4181933865e63",  # trial + gas
    "34f79ab6b5543ca335ea04618ac10287127fa6fb",  # storage + gas
    "f0d8dd5583ab289aed2315e185237ea48ae0dfc1",  # composed completion
    "3611ceb80ee3911438c7083275d054d09894b79e",  # layout
    "22dd8f3edee82857dae970fbe34f942a633e4270",  # builder
    "9ee780fede9bba4c040b0465e2815ea07031fc0a",  # bit writer
    "025c8ad4c9f778f3069d13a69f0e5c802a89738a",  # bit copy
    "c8f6d47efd18b12db3c969b1058b53a193876ff2",  # slice view
    "e4ce74cd4d457bffd1f723849679a063f7141ec4",  # data cell
)
# Repeated BOC roots can require wider count and reference fields.
SEND_WIDTH = (
    "5e7e48f7605c25daed88719b37adb541d24f5ee9",  # repeated roots
    "3e0bf77ac0ace1aa6737cc3c06059238460aa6ad",  # repeated roots + storage
    "2e25e3df64df5432dabc6439a25331d1175e870f",  # composed completion
    "9ca381cc00faaec1c6329747703394ea398cb92c",  # layout
    "ab50c29b88edf5ab5c1307e075e23da57a1e1657",  # builder
    "1a9ef15ca91ca13d03af5999e3d8c5a56d6f3ef3",  # bit writer
    "c90c5c1c013491e4ce5e794059b64437fb9c621a",  # bit copy
    "83e603f1f43a57f5422a1fa509edc394eb283f15",  # slice view
    "ab327cbf9c6478889d577bb21e98fe814e69e34e",  # data cell
)
SEND_GROUPS = (SEND_BASE, SEND_GAS, SEND_WIDTH)
SEND_TREES = tuple(key for group in SEND_GROUPS for key in group)
ATTEMPT_TREES = (
    *SEND_TREES,
    "b8a550831dd65ba5530a8a27cbc93077630fefe8",  # isolated attempt
    "91c6c4d8146a1bd887962fb8881625f8808f09e3",  # adapter
    "2d5e6586b4373a160bbb3b58f4219fb7b51dab2e",  # dispatch fixture
)


def tos_tree(repo, rev):
    return run(repo, "git", "rev-parse", rev + "^{tree}").decode().strip()


def transfer_modules(repo, rev):
    imports = source(repo, rev, "formal/lean/Vectors.lean").decode().splitlines()
    if "import Transfer.Printed" in imports:
        key = tos_tree(repo, rev)
        modules = ["Transfer/Rules", "Transfer/Settle"]
        if key in ATTEMPT_TREES:
            modules += ["Transfer/Conservation", "Transfer/Attempt"]
        elif key != PRINTED:
            raise ValueError(f"unreviewed printed rules tree {key}")
        return [*modules, "Transfer/Printed"]
    if "import Transfer.Settle" in imports:
        return ["Transfer/Rules", "Transfer/Settle"]
    if "import Transfer.Rules" in imports:
        return ["Transfer/Rules"]
    return []


def replay(d, args, tos, rtos, pinned):
    print("baseline" if pinned else "main", tos, rtos, flush=True)
    (d / "Vectors.lean").write_bytes(source(args.tos, tos, "formal/lean/Vectors.lean"))
    modules = ["Simplex/Quorum", "Simplex/Vote"]
    modules.extend(transfer_modules(args.tos, tos))
    for mod in modules:
        file = mod + ".lean"
        (d / file).parent.mkdir(exist_ok=True)
        (d / file).write_bytes(source(args.tos, tos, "formal/lean/" + file))
    shutil.copy(ROOT / "check/Contract.lean", d)
    shutil.copy(ROOT / "check/Oracle.lean", d)
    for mod in [*modules, "Contract"]:
        audit = run(
            d, "lean", "-DwarningAsError=true", "-o", mod + ".olean", mod + ".lean"
        )
        if audit:
            print(audit.decode(), end="")
        if b"sorryAx" in audit:
            raise RuntimeError("unproved declaration")
    table = run(d, "lean", "--run", "Vectors.lean", "quorum")
    if pinned and hashlib.sha256(table).hexdigest() != VECTOR_HASH:
        raise ValueError("pinned Lean table changed")
    for repo, rev in [(args.tos, tos), (args.rtos, rtos)]:
        if table != source(repo, rev, "formal/vectors/quorum.txt"):
            raise ValueError(f"vector drift at {repo} {rev}")
    original = parse("Lean table", table)
    cases = set(original) | set(range(7))
    cases.update(2**63 + delta for delta in (-1, 0, 1))
    cases.update(2**64 - delta for delta in (1, 2, 3))
    inputs = [str(t) for t in sorted(cases)]
    oracle = run(d, "lean", "--run", "Oracle.lean", *inputs)
    expected = parse("Lean", oracle)
    if expected.keys() != cases or not original.items() <= expected.items():
        raise ValueError("Lean inputs/table mismatch")
    print(
        f"Lean {len(original)} + {len(cases - original.keys())}; SHA256 {hashlib.sha256(oracle).hexdigest()}"
    )
    (d / "tos").mkdir()
    for file in ["tos/quorum.h", "formal/esbmc/include/tos/tos-types.h"]:
        (d / "tos" / Path(file).name).write_bytes(source(args.tos, tos, file))
    for name, flags in [("cpp128", []), ("portable", ["-DTOS_QUORUM_FORCE_PORTABLE"])]:
        run(
            d,
            "g++",
            "-std=c++17",
            "-O2",
            "-I.",
            *flags,
            ROOT / "check/native.cpp",
            "-o",
            name,
        )
        compare(name, run(d, d / name, *inputs), expected)
        print(name, len(expected), "PASS")
    shutil.copy(ROOT / "check/native.rs", d)
    (d / "quorum.rs").write_bytes(source(args.rtos, rtos, "block/src/quorum.rs"))
    run(d, "rustc", "--edition=2021", "-O", "native.rs")
    compare("Rust", run(d, d / "native", *inputs), expected)
    print("Rust", len(expected), "PASS")
    if args.native_only:
        print("LEANTOS SKIPPED (native-only)")
    else:
        compare("LEANTOS", run(d, args.driver.resolve(), *inputs), expected)
        print("LEANTOS", len(expected), "PASS")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tos", type=Path, default=ROOT.parent / "tos")
    parser.add_argument("--rtos", type=Path, default=ROOT.parent / "rtos")
    parser.add_argument("--driver", type=Path, default=ROOT / "bazel-bin/driver/driver")
    parser.add_argument("--native-only", action="store_true")
    parser.add_argument(
        "--main", action="store_true", help="also compare fetched origin/main"
    )
    args = parser.parse_args()
    controls()
    refs = [(TOS, RTOS, True)]
    if args.main:
        refs.append(
            (
                *[
                    run(repo, "git", "rev-parse", "origin/main").decode().strip()
                    for repo in (args.tos, args.rtos)
                ],
                False,
            )
        )
    for pair in refs:
        with tempfile.TemporaryDirectory() as tmp:
            os.environ["LEAN_PATH"] = tmp
            replay(Path(tmp), args, *pair)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--control":
        try:
            compare(sys.argv[2], sys.stdin.buffer.read(), {0: 0, 1: 1})
        except ValueError as error:
            sys.exit(str(error))
    else:
        main()
