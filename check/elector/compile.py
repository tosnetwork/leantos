"""Build a TVM probe with the original election and settlement functions."""

import subprocess
import sys
from pathlib import Path

repo, build, out = (Path(x).resolve() for x in sys.argv[1:])
smart = repo / "crypto/smartcont"
text = (smart / "elector-code.fc").read_text()


def body(name):
    start = text.index(name)
    return text[start : text.index("\n}", start) + 2]


names = [
    "(cell, cell, cell, int, int, int) load_data",
    "() store_data",
    "_ unpack_past_election",
    "builder pack_past_election",
    "_ ~credit_to",
    "(cell, int) unfreeze_without_bonuses",
    "(cell, int) unfreeze_with_bonuses",
    "_ unfreeze_all",
    "_ compute_total_stake",
    "(cell, cell, int, cell, int, int) try_elect",
    "int check_unfreeze()",
]
code = "\n".join(map(body, names))
code = code.replace(
    "min_total_stake, max_stake_factor) {",
    "min_total_stake, max_stake_factor, int maximum) {",
).replace(
    "16.config_param()",
    "begin_cell().store_uint(maximum, 16).store_uint(1, 16).store_uint(1, 16).end_cell()",
)
code = code.replace("check_unfreeze()", "check_unfreeze(int clock)").replace(
    "now()", "clock"
)
probe = out / "probe.fc"
probe.write_text(code + "\n" + Path(__file__).with_name("probe.fc").read_text())
asm = out / "probe.fif"
subprocess.run(
    [
        build / "crypto/func",
        "-SPA",
        "-o",
        asm,
        "stdlib.fc",
        "pq.fc",
        "pq-validator.fc",
        probe,
    ],
    cwd=smart,
    check=True,
)
asm.write_text(
    '"PQ.fif" include\n'
    + asm.read_text()
    + '\nconstant code\n<{ code PUSHREFCONT c3 POP code JMPREF }>c\n2 boc+>B "probe.boc" B>file\n'
)
subprocess.run(
    [build / "crypto/fift", "-I", repo / "crypto/fift/lib", "-s", asm],
    cwd=out,
    check=True,
)
