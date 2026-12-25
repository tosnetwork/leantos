"""Recheck the restart projection and isolated native storage tests."""

import argparse
import hashlib
import os
import re
import subprocess
import tempfile
from pathlib import Path

from compare import ROOT, compare, controls, parse, run, source
from native_scope import reviewed
from round2 import RTOS, TOS

HERE = ROOT / "check/restart"


def model(d, tos):
    os.environ["LEAN_PATH"] = str(d)
    (d / "Simplex").mkdir()
    for mod in [
        "Simplex/Quorum",
        "Simplex/Vote",
        "Simplex/Protocol",
        "Simplex/Journal",
        "Simplex/Release",
        "Guard",
        "Restart",
    ]:
        file = mod + ".lean"
        if mod == "Guard":
            data = (ROOT / "check/validator/Rules.lean").read_bytes()
        elif mod == "Restart":
            data = (HERE / file).read_bytes()
        else:
            data = source(ROOT.parent / "tos", tos, "formal/lean/" + file)
        (d / file).write_bytes(data)
        log = run(d, "lean", "-DwarningAsError=true", "-o", mod + ".olean", file)
        if b"sorryAx" in log:
            raise ValueError(log)
        if mod == "Restart":
            print(log.decode())
    expected = parse(
        "Lean", run(d, "lean", "-DwarningAsError=true", "--run", HERE / "Oracle.lean")
    )
    if set(expected) != set(range(18)):
        raise ValueError(expected)
    compare(
        "Rattle", run(d, ROOT / "bazel-bin/restart_replay/restart_replay"), expected
    )
    return expected


def execute(d, cmd, code=0, first=False):
    env = {
        k: v for k, v in os.environ.items() if not k.startswith(("RTOS_", "LEANTOS_"))
    }
    env["TMPDIR"] = str(d)
    if first:
        env["LEANTOS_FIRST"] = "1"
    result = subprocess.run(
        cmd,
        check=False,
        cwd=d,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=300,
    )
    if result.returncode != code:
        raise ValueError((cmd, result.returncode, result.stdout[-1500:]))
    print(Path(cmd[0]).name, *cmd[1:], code, hashlib.sha256(result.stdout).hexdigest())
    return result.stdout.decode(errors="replace")


def cpp(d, tools, expected):
    execute(d, [tools["restart"]], 77, True)
    for _ in range(2):
        log = execute(d, [tools["restart"]])
        if (
            "LEANTOS recovered 1 retry 1 refused 1" not in log
            or expected[5] != 3
            or expected[4] != 1
        ):
            raise ValueError("decision recovery")
    for mode in [
        "journal-loss",
        "intact-restart",
        "log-rollback",
        "window-journal-rollback",
        "window-log-rollback",
        "window-log-rollback-without-journal-record",
        "log-rollback-leader",
        "stop-during-window-reservation",
        "production-default",
    ]:
        execute(d, [tools["test-decision-log-restart"], mode])
    for mode in ["crash-restart", "release", "shutdown-waiting"]:
        execute(d, [tools["test-candidate-window-durability"], mode])
    log = execute(
        d,
        [
            tools["test-consensus"],
            "--duration",
            "30",
            "--n-nodes",
            "1",
            "--target-rate-ms",
            "50",
            "--net-ping",
            "0:0",
            "--vote-journal-test",
        ],
    )
    if (
        not re.search(
            r"Vote journal: [1-9]\d* signed records replayed byte-for-byte", log
        )
        or "one intent-only vote re-signed once" not in log
        or expected[12] != 2
        or expected[6] != 1
    ):
        raise ValueError("actor journal")


def rust(d, binary, expected):
    prefix = "session_processor::tests::"
    for name, label, count in [
        ("vote", "VOTE", 7),
        ("crash_cut_matrix::candidate", "CANDIDATE", 8),
        ("crash_cut_matrix::late_vote", "LATE_VOTE", 6),
    ]:
        test = (
            prefix
            + name
            + "_cut_point_matrix_recovers_exact_bytes_and_refuses_conflicts"
        )
        log = execute(
            d, [binary, "--exact", test, "--ignored", "--nocapture", "--test-threads=1"]
        )
        rows = [
            line
            for line in log.splitlines()
            if label + "_CUT cut=" in line
            and (label != "VOTE" or "LATE_VOTE" not in line)
        ]
        if len(rows) != count or "1 passed;" not in log:
            raise ValueError((name, rows))
        for line in rows:
            print(line)
        if label == "LATE_VOTE":
            continue
        for phase, line in zip([0, 2, 3, 4, 4, 5, 6, 6][:count], rows, strict=True):
            fields = dict(re.findall(r"(\w+): (\w+)", line))
            observed = (
                0
                if fields["journal_records"] == "0"
                else 1
                if fields["restart_signatures"] == "1"
                else 2
            )
            conflict = 3 if fields["conflict_refused"] == "true" else 0
            if [observed, conflict] != [expected[2 * phase], expected[2 * phase + 1]]:
                raise ValueError((phase, line))
    log = execute(
        d,
        [binary, "signing_coordinator::journal_write_wait_tests::", "--test-threads=1"],
    )
    if not re.search(r"test result: ok\. [6-9] passed; 0 failed;", log):
        raise ValueError(log[-500:])


def main():
    controls()
    parser = argparse.ArgumentParser()
    parser.add_argument("--main", action="store_true")
    refs = [(TOS, RTOS)]
    if parser.parse_args().main:
        tips = tuple(
            run(ROOT.parent / r, "git", "rev-parse", "origin/main").decode().strip()
            for r in ["tos", "rtos"]
        )
        if tips not in refs:
            if not reviewed(*tips):
                raise ValueError(tips)
            refs.append(tips)
    for tos, rtos in refs:
        with tempfile.TemporaryDirectory() as tmp:
            expected = model(Path(tmp), tos)
        print("PASS restart 18 actions", tos, rtos)
    if "RESTART_TOOLS" not in os.environ:
        print("SKIPPED native restart")
        return
    tools = {}
    for line in (HERE / "tools.sha256").read_text().splitlines():
        digest, name = line.split()
        file = Path(os.environ["RESTART_TOOLS"]).resolve() / name
        if hashlib.sha256(file.read_bytes()).hexdigest() != digest:
            raise ValueError(file)
        tools[name] = file
    with tempfile.TemporaryDirectory() as tmp:
        cpp(Path(tmp), tools, expected)
        rust(Path(tmp), tools["simplex"], expected)
    print("PASS restart native C++ 2 reopens 13 actor cases Rust 21 cuts")


if __name__ == "__main__":
    main()
