"""Exercise fail-closed decisions without the private corpus."""

import tempfile
from pathlib import Path

from full_evidence import (
    GROUPS,
    TARGETS,
    check_controls,
    check_main,
    count_rows,
    validate,
)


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
    data = "Exit status: 0\n" + "\n".join(markers) + "\n" + "Rejected edit\n" * 58
    data += "".join("0" * 64 + f"  bazel-bin/{n}/{n}.theorem\n" for n in TARGETS)
    for bad in (
        data.replace(markers[0], "WRONG"),
        data + "SKIPPED",
        data + "Exit status: 1",
        data + "Exit status: 0",
        data.replace("Exit status: 0", "Exit status: 01"),
        data.replace("Exit status: 0", "Exit status: 1"),
    ):
        fails(validate, group, bad)
    validate(group, data)
    if group == "controls":
        fails(validate, group, data.replace("Rejected edit\n", "", 1))
        fails(validate, group, data + "Rejected edit\n")
        scripts = Path(__file__).parent.glob("*-negative.sh")
        if (
            sum(
                line.startswith("mutate ")
                for script in scripts
                for line in script.read_text().splitlines()
            )
            != 58
        ):
            raise ValueError("update mutation evidence count and documentation")
records = (
    "changed exit=1\nmissing exit=1\nduplicate exit=1\nextra exit=1\nrestored exit=0"
)
fails(check_controls, records + "\nchanged exit=0")
fails(check_controls, records.replace("exit=1", "exit=10"))
check_controls(records)
print("PASS evidence checks restored")

revs = ["a" * 40, "b" * 40, "c" * 40, "d" * 40]
tips = " ".join(revs[2:])
markers = [
    "Pool baseline followed by reviewed main replay " + tips,
    "Main transfer executor selected " + revs[3],
    "PASS reviewed executor pool and block replays " + tips,
]
for marker in markers:
    fails(check_main, "\n".join(markers).replace(marker, ""), revs)
check_main("\n".join(markers), revs)
