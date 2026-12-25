"""Compare the seekable reader's extracted reverse pass with immutable slices."""

import subprocess
from pathlib import Path

from cells.visit import pack
from compare import run

from cells import payload

HERE = Path(__file__).parent


def program():
    boc = payload.load(
        "FEE_RTOS",
        payload.RUST,
        "block/src/boc.rs",
        "e0ed2a8177c0657e84764102315b33fdfecb809ec00b250f49897eb6b0c3845a",
    )
    return (
        (HERE / "window.rs.in")
        .read_text()
        .replace("@CAPACITY@", boc(35, 35))
        .replace("@WINDOW@", boc(2113, 2115))
        .replace("@LOOP@", boc(2119, 2119))
        .replace("@READ@", boc(2121, 2130))
    )


def samples():
    for start in (0, 13, 65539):
        for n in (2, 128, 282):
            yield [start, n]
        for total in (65535, 65536, 65537, 131072, 131073, 196610):
            n, tail = divmod(total - 2, 130)
            yield [start, tail + 2, *([130] * n)]
        yield [start, *range(2, 283), *range(282, 1, -1)]
        yield [start, *([128] * 1024)]


def replay(d, oracle):
    cases = list(samples())
    data = pack(cases)
    expected = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        cwd=d,
        input=data,
        timeout=60,
    )
    rows = expected.splitlines()
    fills = 0
    for line in rows:
        a, b, lo, hi, left, right = map(int, line.split())
        if not (
            lo <= a < b <= hi and hi - lo <= 65536 and (left, right) == (a - lo, b - lo)
        ):
            raise ValueError("window bounds")
        fills += b == hi
    if (len(cases), len(rows), fills) != (33, 19905, 63):
        raise ValueError("reverse inventory")

    def build(src):
        (d / "window.rs").write_text(src)
        run(
            d,
            "rustc",
            "--edition=2021",
            "-C",
            "overflow-checks=yes",
            "window.rs",
            "-o",
            "window-rust",
        )
        return subprocess.check_output(["./window-rust"], cwd=d, input=data, timeout=60)

    code = program()
    for old, new in (
        ("64 * 1024", "64 * 1024 - 1"),
        ("cell_start < window_start", "cell_start <= window_start"),
        ("max(cells_start)", "max(0)"),
    ):
        if code.count(old) != 1 or build(code.replace(old, new)) == expected:
            raise ValueError(("window control", old))
    if build(code) != expected:
        raise ValueError("reverse span disagreement")
