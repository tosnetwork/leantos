"""Link full state roots to ordered transaction, settlement and delivery inputs."""

import hashlib

PREFIX = "Composition transcript"
FIELDS = "10164a6437bf04a4078b9f73f416e1ad8e4233914de6a7bca688f36d7fb546f6"
TRANSCRIPT = "fcf6d9468c31690e7d2b367addeae90dc669ef0f74fea28efbbed90b90630794"


def project(rows, updates, settlement, local, refusals):
    expected, *entries = settlement.splitlines()
    observed, *imports = local.splitlines()
    if (
        len(rows) != 366
        or expected != b"366"
        or observed != expected
        or len(refusals) != 26
    ):
        raise ValueError("joint transaction inventory")
    lines = [expected.decode()]
    for row, update, cash, events in zip(rows, updates, entries, imports, strict=True):
        fields = list(map(int, cash.split()))
        details = list(map(int, events.split()))
        # Translate only the old and new root labels. Keep every transaction
        # operand unchanged, including the order of outputs and account IDs.
        size = 2 + details[1] * 11
        start = size + 1 + details[size] * 5
        if details[start:] != fields[16 : 1 + fields[0]] or fields[17:19] != list(
            row[1:3]
        ):
            raise ValueError("different transaction order or candidate")
        previous, _, _, _, post, *_ = map(int, update.split())
        fields[17:19] = previous, post
        details[start + 1 : start + 3] = previous, post
        lines.extend([" ".join(map(str, fields)), " ".join(map(str, details))])
    lines.append(" ".join(map(str, refusals)))
    data = ("\n".join(lines) + "\n").encode()
    if hashlib.sha256(data).hexdigest() != FIELDS:
        raise ValueError("composition fields")
    return data


def verify(data, actual, actions, snapshots, rows):
    # At the second reopen the clients have applied 226 entries and
    # acknowledged 14 of 64 publications. Match all 26 native refusals
    # before removing them from the existing successful history.
    lines = actual.splitlines(keepends=True)
    cut = 246
    end = cut + 26
    if len(lines) != 532 or actions[cut - 1] != [3] or len(actions) < end:
        raise ValueError("composition checkpoint")
    root = int(rows[225][4]["new_state_hash"], 16)
    for action, snapshot, line in zip(
        actions[cut:end], snapshots[cut:end], lines[cut:end], strict=True
    ):
        code, label, done, *fields = snapshot
        if (
            action != [2, 1, 0, 0, code, 0]
            or code not in range(1, 8)
            or done != 226
            or label != rows[225][2]
            or fields[2:4] != [64, 14]
            or not line.startswith(b"deny ")
            or list(map(int, line[5:].split())) != [code, root, done, *fields]
        ):
            raise ValueError("composition refusal")
    if hashlib.sha256(data + actual).hexdigest() != TRANSCRIPT:
        raise ValueError("composition transcript")
    return b"".join(lines[:cut] + lines[end:])


def marker(label, digest):
    return (
        f"{PREFIX} {label} {digest} 366 blocks 576 transactions 112 reimports "
        f"26 refusals 10 restores 2117 edits {FIELDS} {TRANSCRIPT}"
    )


def validate(log, engines):
    expected = [marker(*engine) for engine in engines]
    if (
        not expected
        or [s for s in log.splitlines() if s.startswith(PREFIX)] != expected
    ):
        raise ValueError("missing, out-of-order or changed composition transcripts")
