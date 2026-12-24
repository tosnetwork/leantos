"""Compare hidden gas fields on compiled excerpts of both gas state implementations."""

import hashlib
import os
import subprocess
from pathlib import Path

from compare import run, source
from credit_cases import expected, unique
from round2 import TOS

HERE = Path(__file__).parent / "vm"
RUST = "8db0f1bb66b7f867266a2f994a56fef40ca97a48"
RESULT = "PASS gas state excerpts f076bc6d 8db0f1bb 13824 cases per client"
CONTROLS = "PASS gas state excerpts 6 edits rejected and restored"
MARKERS = (RESULT, CONTROLS)
# First changed input and its five observed fields. A compile failure,
# malformed reply or unrelated discrepancy cannot satisfy an edit.
FAILURES = (
    ((0, 0, 0, 26, 26), (0, 26, 26, -26, 52), (1, 26, 26, -26, 52)),
    ((0, 0, 0, 26, 26), (0, 26, 26, -26, 52), (0, 26, 26, 47, -21)),
    ((0, 54, 0, 26, 10000), (0, 52, 52, -26, 78), (0, 10000, 10000, 9948, 52)),
)


def extract(env, rev, path, digest):
    raw = source(os.environ[env], rev, path)
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(("gas source", path))
    lines = raw.decode().splitlines()
    return lambda start, end: "\n".join(lines[start - 1 : end])


def programs():
    h = extract(
        "FEE_TOS",
        TOS,
        "crypto/vm/vm.h",
        "489607649f44a8b833c657f25087b53c44270755eb4e03da2becc132980d9625",
    )
    vm = extract(
        "FEE_TOS",
        TOS,
        "crypto/vm/vm.cpp",
        "7e4be2ba26f2eb58599ea06a8c9298f4f3bee0c2904aff93cc4d714f405f39b9",
    )
    ops = extract(
        "FEE_TOS",
        TOS,
        "crypto/vm/tosops.cpp",
        "a9dba6bc702b55eef0cffc8a7e530c5d70143abbc6f588e84f30df317e002acc",
    )
    state = extract(
        "FEE_RTOS",
        RUST,
        "vm/src/executor/gas/gas_state.rs",
        "b15b603bcc62875ecf43ad5c0c76be2f44875c595867974e60642437dd4a61be",
    )
    gas = extract(
        "FEE_RTOS",
        RUST,
        "vm/src/executor/gas/mod.rs",
        "d3958b6979183da9cea31b945905ee1e5648dd0b28c016844e290d38a6e523b4",
    )
    engine = extract(
        "FEE_RTOS",
        RUST,
        "vm/src/executor/engine/core.rs",
        "be3f4a75e2da67a8024ba62372a0b02a5e05c3805589be899d6f9cfddd020d59",
    )
    cpp = (
        (HERE / "limits.cpp.in")
        .read_text()
        .replace("@LIMITS@", h(36, 64))
        .replace("@CHANGE@", vm(416, 421))
        .replace("@USED@", h(197, 199))
        .replace("@SET@", vm(437, 437))
        .replace("@GENERIC@", ops(71, 75))
        .replace("@ACCEPT@", ops(85, 85))
    )
    rust = (
        (HERE / "limits.rs.in")
        .read_text()
        .replace("@GAS@", state(16, 24))
        .replace(
            "@METHODS@", "\n".join((state(105, 108), state(283, 294), state(338, 340)))
        )
        .replace("@WRAPPERS@", engine(361, 363) + "\n" + engine(1373, 1375))
        .replace("@GATE@", gas(27, 33))
        .replace("@ACCEPT@", gas(39, 39))
    )
    return cpp, rust


def fields(row):
    _, used, (_, credit, base, _) = expected(row)
    return credit, base - credit, base, base - used, used


def check(rows, output):
    if not rows:
        raise ValueError("empty gas result")
    first = None
    for row, line in zip(rows, output.splitlines(), strict=True):
        actual = tuple(map(int, line.split()))
        if len(actual) != 5:
            raise ValueError("gas result arity")
        want = fields(row)
        if actual != want and first is None:
            first = row, want, actual
    return first


def replay(d):
    rows = unique()
    if len(rows) != 13824 or len(set(rows)) != 13824:
        raise ValueError("gas input count")
    data = "".join(" ".join(map(str, r)) + "\n" for r in rows).encode()
    cpp, rust = programs()

    def execute(src, lang):
        name = "limits." + lang
        (d / name).write_text(src)
        if lang == "cpp":
            run(d, "g++", "-std=c++20", "-O2", "-ftrapv", name, "-o", "limits-cpp")
        else:
            run(
                d,
                "rustc",
                "--edition=2021",
                "-C",
                "overflow-checks=yes",
                name,
                "-o",
                "limits-rs",
            )
        return check(
            rows, subprocess.check_output(["./limits-" + lang], input=data, cwd=d)
        )

    for lang, src, edits in (
        (
            "cpp",
            cpp,
            [
                ("gas_credit = 0;", "gas_credit = 1;"),
                ("_base - gas_base", "_base + gas_base"),
                ("new_gas_limit < st", "new_gas_limit <= st"),
            ],
        ),
        (
            "rs",
            rust,
            [
                ("self.gas_credit = 0;", "self.gas_credit = 1;"),
                ("self.gas_limit - self.gas_base", "self.gas_limit + self.gas_base"),
                ("gas_limit < engine", "gas_limit <= engine"),
            ],
        ),
    ):
        if mismatch := execute(src, lang):
            raise ValueError((lang, mismatch))
        for (before, after), witness in zip(edits, FAILURES, strict=True):
            if src.count(before) != 1:
                raise ValueError(("gas edit", before))
            failure = execute(src.replace(before, after), lang)
            if failure != witness:
                raise ValueError(("gas edit witness", before, failure, witness))
            print("Refuted gas edit", lang, before, failure)
        if mismatch := execute(src, lang):
            raise ValueError(("restored gas", lang, mismatch))
    print(RESULT)
    print(CONTROLS)
