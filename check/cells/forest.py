"""Crossed sharing in two ordered graphs with no direct reindexing in either direction."""

import itertools
import subprocess

from cells.frames import MODES, encode
from cells.imports import wire
from cells.visit import pack


def samples():
    for roots, odd, n in itertools.product(
        ((0,), (0, 0), (0, 1), (0, 2)), (0, 1), range(12)
    ):
        leaf = (odd, 4 * n + 2, [])
        parents = [(0, 61, [3]), (0, 61, [4])]
        a = [(0, 71, [1, 1, 2]), *parents, leaf, leaf]
        b = [(0, 71, [1, 2, 2]), *parents, leaf, leaf]
        normal = wire(
            tuple(min(i, 1) for i in roots), [(0, 71, [1, 1, 1]), (0, 61, [2]), leaf]
        )
        yield (
            wire(roots, a),
            wire(roots, b),
            normal,
            [
                wire(roots, [*b[:-1], (odd, 4 * n + 6, [])]),
                wire(roots, [*b[:-1], (1 - odd, 4 * n + 2, [])]),
                wire(roots, [(0, 71, [1, 2]), *b[1:]]),
                wire((1, *roots[1:]), b),
            ],
        )


def replay(d, oracle):
    pairs = []
    expected = []
    inputs = []
    for left, right, normal, changed in samples():
        inputs.append([1, len(left), *left, *right])
        expected.append(" ".join(map(str, normal)))
        for negative in changed:
            inputs.append([0, len(left), *left, *negative])
            expected.append("different")
        for mode in MODES:
            pairs.append(
                (
                    mode,
                    encode(left, 1, 1, mode),
                    normal,
                    encode(right, 1, 1, mode),
                    encode(normal, 1, 1, mode),
                )
            )
    if (
        len(inputs) != 480
        or len(set(map(bytes, inputs))) != 480
        or len(set(pairs)) != 576
    ):
        raise ValueError("forest cases")
    actual = (
        subprocess.check_output(
            ["lean", "-DwarningAsError=true", "--run", oracle],
            cwd=d,
            input=pack(inputs),
        )
        .decode()
        .splitlines()
    )
    if actual != expected:
        raise ValueError("forest normalization")
    return pairs
