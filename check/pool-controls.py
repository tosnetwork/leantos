"""Require bad driver output to fail the real path check in a subprocess."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

from compare import ROOT

with tempfile.TemporaryDirectory() as d:
    directory = Path(d)
    driver = directory / "bazel-bin/pool_replay/pool_replay"
    driver.parent.mkdir(parents=True)
    payments = directory / "bazel-bin/payments"
    payments.symlink_to(ROOT / "bazel-bin/payments", target_is_directory=True)
    binary = ROOT / "bazel-bin/pool_replay/pool_replay"
    for kind, edit in [
        ("changed", "1s/ 1 / 0 /"),
        ("missing", "1d"),
        ("duplicate", "1p"),
        ("extra", "$a 4 0 0 0 0 0 0 0 0"),
        ("restored", ""),
    ]:
        if edit:
            driver.write_text(
                f'#!/bin/bash\nset -eo pipefail\n"{binary}" "$@" | sed \'{edit}\'\n'
            )
            driver.chmod(0o700)
        else:
            driver.unlink()
            driver.symlink_to(binary)
        result = subprocess.run(
            [
                sys.executable,
                "-c",
                "import round5 as r,sys; r.ROOT=r.Path(sys.argv[1]); r.check(r.ROOT,False)",
                directory,
            ],
            cwd=ROOT / "check",
            env={
                k: v
                for k, v in os.environ.items()
                if k not in ("POOL_SOURCE", "POOL_LOG", "ADMISSION_LOG", "PAYMENTS_LOG")
            },
            text=True,
            capture_output=True,
            check=False,
        )
        if edit:
            if (
                result.returncode == 0
                or "ValueError: 16/transfer/repeat: expected" not in result.stderr
            ):
                raise RuntimeError(result.stderr)
        elif result.returncode != 0:
            raise RuntimeError(result.stderr)
        print(
            f"{kind} exit={result.returncode}",
            [s for s in result.stderr.splitlines() if s.startswith("ValueError:")]
            or result.stdout.splitlines()[-1:],
        )
