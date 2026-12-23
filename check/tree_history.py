"""Replay the durable cursor transcript with structurally rebuilt state trees."""

import hashlib
import subprocess

import composition
from compare import ROOT

PREFIX = "Tree history transcript"
TRANSCRIPT = "4de731f2bcc07048a7f6f5725f26e55ae29e93c8f626ed1e71d78d30fd562929"


def project(rows, updates, actions, snapshots):
    records = []
    expected = []
    links = restores = blocks = claims = 0
    cursor = 0
    for action, snapshot in zip(actions, snapshots, strict=True):
        if action[0] in (2, 4):
            # Native validation refusals have no accepted state update.
            continue
        code, _, done, *fields = snapshot
        if code or not 0 < done <= len(rows):
            raise ValueError("history cursor")
        if action[0] == 0:
            blocks += 1
            if done != cursor:
                if done != cursor + 1 or action[1:] != [cursor, 1]:
                    raise ValueError("nonconsecutive history")
                links += int(cursor > 0 and rows[cursor][0] == rows[cursor - 1][0])
                cursor = done
        elif action[0] == 1:
            claims += 1
        elif action == [3]:
            action = [2]
            restores += 1
        else:
            raise ValueError("unknown history action")
        post, depth = map(int, updates[done - 1].split()[4:6])
        if done != cursor or f"{post:064X}" != rows[done - 1][4]["new_state_hash"]:
            raise ValueError("history state")
        records.append(" ".join(map(str, action)))
        expected.append([post, depth, done, *fields])
    if (cursor, links, blocks, claims, restores) != (366, 319, 370, 126, 10):
        raise ValueError(("history coverage", cursor, links, blocks, claims, restores))
    return ("\n".join(records) + "\n").encode(), expected


def replay(d, rows, updates, wire, actions, snapshots, stored, joint):
    records, expected = project(rows, updates, actions, snapshots)
    data = wire + records
    actual = subprocess.check_output(
        [
            "lean",
            "-DwarningAsError=true",
            "--run",
            ROOT / "check/recovery/SuccessorOracle.lean",
            "history",
        ],
        cwd=d,
        input=wire + stored + joint + records,
    )
    actual = composition.verify(joint, actual, actions, snapshots, rows)
    for i, (line, want) in enumerate(zip(actual.splitlines(), expected, strict=True)):
        if list(map(int, line.split())) != want:
            raise ValueError(("tree history", i, line[:150], want[:7]))
    digest = hashlib.sha256(data + actual).hexdigest()
    if digest != TRANSCRIPT:
        raise ValueError(("tree history transcript", digest))


def marker(label, digest):
    return f"{PREFIX} {label} {digest} 370 blocks 126 claims 10 restores 319 edits {TRANSCRIPT}"


def validate(log, engines):
    expected = [marker(*engine) for engine in engines]
    if (
        not expected
        or [s for s in log.splitlines() if s.startswith(PREFIX)] != expected
    ):
        raise ValueError("missing, out-of-order or changed tree history transcripts")
