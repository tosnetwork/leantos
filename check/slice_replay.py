"""Run one projected slice model against Lean, Rattle and both native VMs."""

import hashlib
import json
import os
import subprocess
from pathlib import Path

from compare import run
from vm_profiles import capture
from window_cases import TREE, VM, check_results


def replay(
    d,
    binary,
    native,
    *,
    cases,
    count,
    model,
    observation,
    request,
    oracle_name,
    name,
    plural,
    check_native=None,
):
    lines = [model(i, r) for i, r in enumerate(cases)]
    if len(cases) != count:
        raise ValueError(f"{name} inventory")
    oracle = Path(__file__).parent / f"vm/{oracle_name}.lean"
    lean = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        input="".join(lines).encode(),
        cwd=d,
    ).splitlines()
    if len(lean) != len(cases):
        raise ValueError(f"{name} oracle row count")
    expected = []
    for start in range(0, len(cases), 64):
        output = run(
            d, binary, *"".join(lines[start : start + 64]).split()
        ).splitlines()
        for i, (a, b) in enumerate(
            zip(lean[start : start + 64], output, strict=True), start
        ):
            key, status, gas, *values = map(int, a.split())
            if key != i or a != b:
                raise ValueError((i, cases[i], a, b))
            expected.append(observation(cases[i], status, gas, values))
    print("PASS slice", plural, len(cases))
    if not native:
        return expected
    rust = Path(os.environ["LEANTOS_MAIN_TOOLS"]) / TREE / "conformance"
    if hashlib.sha256(rust.read_bytes()).hexdigest() != VM:
        raise ValueError(rust)
    for v in (16, 17):
        payload = [request(r, v) for r in cases]
        if len(set(payload)) != count:
            raise ValueError(f"distinct {name} requests")
        data = "".join(payload).encode()
        cpp, rs = (
            [
                json.loads(x)
                for x in subprocess.check_output(
                    [client, "vm"], input=data, cwd=d
                ).splitlines()
            ]
            for client in (os.environ["TRANSFER_CLI"], rust)
        )
        check_results(v, cases, cpp, rs, expected)
        capture(d, request.__module__, v, cases, payload, cpp, rs, opened=False)
        if check_native is not None:
            # The generic comparison already requires identical native records.
            for row, obs, receipt in zip(cases, expected, cpp, strict=True):
                check_native(row, obs, receipt)
    print(f"PASS slice {name} calls per client", len(cases) * 2, TREE, VM)


def reproduce(d, all_rows, known, expected, request, check_gap):
    """Replay open differences separately from strict equality comparisons."""
    rust = Path(os.environ["LEANTOS_MAIN_TOOLS"]) / TREE / "conformance"
    if hashlib.sha256(rust.read_bytes()).hexdigest() != VM:
        raise ValueError(rust)
    for v in (16, 17):
        if len({request(row, v) for row in all_rows}) != len(all_rows):
            raise ValueError("distinct requests including open differences")
        data = "".join(request(r, v) for r in known).encode()
        cpp, rs = (
            [
                json.loads(x)
                for x in subprocess.check_output(
                    [client, "vm"], input=data, cwd=d
                ).splitlines()
            ]
            for client in (os.environ["TRANSFER_CLI"], rust)
        )
        for row, c, r, obs in zip(known, cpp, rs, expected, strict=True):
            check_gap(v, row, c, r, obs)
        capture(
            d,
            request.__module__,
            v,
            known,
            data.decode().splitlines(keepends=True),
            cpp,
            rs,
            opened=True,
        )
