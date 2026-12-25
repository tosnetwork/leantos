"""Verify every stored proof against the serialization of its observed state tree."""

import base64
import hashlib
import subprocess

from compare import ROOT

GRAPH = "69b57ca22279f84fea59b444ac9c5cd932e8642dea436d0abf65e24380aaaae0"
FRAMES = "aa31cf7e7f10dc375951ae204462c867599e6d433ac7b31c6e6ba98a2138b844"
READ = "59d81b81e287f1f613275134476e89428caab447ef22036a34d9309a067a97ea"
PREFIX = "State frame transcript"


def project(table, slots, trees, orders):
    lines = [*table, str(len(slots))]
    frames = []
    expected = []
    count = 0
    for i, tree, order in zip(slots, trees, orders, strict=True):
        data = base64.b64decode(tree, validate=True)
        frames.append(data)
        n = order[0]
        count += n + 1
        lines.append(" ".join(map(str, [len(data), i, data[4], data[5], *order])))
        expected.append(f"{i} {len(data)} {n}")
    graph = ("\n".join(lines) + "\n").encode()
    blob = b"".join(frames)
    result = ("\n".join(expected) + "\n").encode()
    if (
        (len(frames), count, len(blob)) != (366, 245516, 10099523)
        or hashlib.sha256(graph).hexdigest() != GRAPH
        or hashlib.sha256(blob).hexdigest() != FRAMES
        or hashlib.sha256(result).hexdigest() != READ
    ):
        raise ValueError("stored frame inventory")
    return graph, blob, result


def check(d, packet, previous):
    # Check identical frame bytes and witnesses once. Each later executor
    # must match the first database readback byte for byte before use.
    if previous is not None:
        if packet != previous:
            raise ValueError("different stored frame readback")
        return
    graph, blob, result = packet
    path = d / "state-frames.boc"
    path.write_bytes(blob)
    actual = subprocess.check_output(
        [
            "lean",
            "-DwarningAsError=true",
            "--run",
            ROOT / "check/recovery/SuccessorOracle.lean",
            "state-frames",
            path,
        ],
        cwd=d,
        input=graph,
    )
    if actual != result:
        raise ValueError("stored frame verification")


def marker(label, digest):
    return f"{PREFIX} {label} {digest} 366 frames 245516 cells 10099523 bytes 1470 edits {GRAPH} {FRAMES} {READ}"


def validate(log, engines):
    expected = [marker(*engine) for engine in engines]
    if (
        not expected
        or [line for line in log.splitlines() if line.startswith(PREFIX)] != expected
    ):
        raise ValueError("missing, out-of-order or changed state frame transcripts")
