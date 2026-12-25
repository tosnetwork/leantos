"""Validate the file preflight bitmap against graph traversal and Lean."""

import subprocess
from itertools import combinations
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
        (HERE / "reached.rs.in")
        .read_text()
        .replace("@MARK@", boc(2178, 2190))
        .replace("@CHECK@", boc(2210, 2215))
    )


def samples():
    # Every subset of forward edges on up to five vertices fits the arity limit.
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        for links in range(1 << len(edges)):
            children = [[] for _ in range(n)]
            for k, (i, j) in enumerate(edges):
                if links & (1 << k):
                    children[i].append(j)
            for roots in range(1, 1 << n):
                yield [j for j in range(n) if roots & (1 << j)], children
    for n in (63, 64, 65, 127, 128, 129, 193):
        children = [[i + 1, i + 1] for i in range(n - 1)] + [[]]
        yield [0, 0], children
        for split in (1, n // 2, n - 1):
            cut = children.copy()
            cut[split - 1] = []
            yield [0, 0], cut
            yield [split, 0, split], cut
        yield list(reversed(range(n))), [[] for _ in range(n)]


def traverse(roots, children):
    todo = roots.copy()
    visited = set()
    while todo:
        pos = todo.pop()
        if pos not in visited:
            visited.add(pos)
            todo.extend(children[pos])
    return next((j for j in range(len(children)) if j not in visited), len(children))


def replay(d, oracle):
    requests = []
    expected = []
    good = 0
    for roots, children in samples():
        n = len(children)
        row = [n, len(roots), *roots]
        for refs in children:
            row.extend((len(refs), *refs))
        requests.append(row)
        expected.append(traverse(roots, children))
        good += n == expected[-1]
    if (len(expected), good) != (32823, 10140):
        raise ValueError("reach inventory")
    data = pack(requests)

    def execute(command):
        return list(
            map(
                int,
                subprocess.check_output(
                    command, input=data, cwd=d, timeout=90
                ).splitlines(),
            )
        )

    if execute(["lean", "-DwarningAsError=true", "--run", oracle]) != expected:
        raise ValueError("Lean reachability")

    def build(src):
        (d / "reached.rs").write_text(src)
        run(
            d,
            "rustc",
            "--edition=2021",
            "-C",
            "overflow-checks=yes",
            "reached.rs",
            "-o",
            "reached-rust",
        )
        return execute(["./reached-rust"])

    code = program()
    for a, b, changes in (
        ("index % 64", "index % 63", 3),
        ("*word |=", "*word ^=", 10264),
        ("for child in children", "for child in children.into_iter().take(1)", 3462),
        ("in &header.roots_indexes", "in header.roots_indexes.iter().take(1)", 5883),
    ):
        if a not in code:
            raise ValueError(a)
        actual = build(code.replace(a, b))
        if sum(x != y for x, y in zip(actual, expected, strict=True)) != changes:
            raise ValueError(("reach edit", a))
    if build(code) != expected:
        raise ValueError("Rust reachability")
