"""Exercise fail-closed decisions without the private corpus."""

import tempfile
from pathlib import Path

from full_evidence import GROUPS, TARGETS, count_rows, validate


def fails(fn, *args):
    try:
        fn(*args)
    except (ValueError, FileNotFoundError) as e:
        print("EXPECTED REJECTION", e)
        return
    raise RuntimeError("unexpected success")


with tempfile.TemporaryDirectory() as d:
    p = Path(d) / "inputs"
    fails(count_rows, p, 1)
    p.write_text("")
    fails(count_rows, p, 1)
    p.write_text('{"key":1}\n')
    count_rows(p, 1)
for group, markers in GROUPS.items():
    data = "Exit status: 0\n" + "\n".join(markers) + "\n" + "Rejected edit\n" * 30
    data += "".join("0" * 64 + f"  bazel-bin/{n}/{n}.theorem\n" for n in TARGETS)
    for bad in (
        data.replace(markers[0], "WRONG"),
        data + "SKIPPED",
        data.replace("Exit status: 0", "Exit status: 1"),
    ):
        fails(validate, group, bad)
    validate(group, data)
print("PASS evidence checks restored")
