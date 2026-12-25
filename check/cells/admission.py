"""Whole level-zero special graphs with independently reconstructed observations."""

import base64
import hashlib
import json
import os
import subprocess
from collections import Counter
from pathlib import Path

from cells.frames import MODES, checksum
from cells.visit import pack
from compare import ROOT, run

from cells import readers


def graph(depth, update, damage):
    # A library, an ordinary suffix, a proof and a proof or shared update.
    refs = [1, 1] if update else [1]
    suffix = [(b"\x01\x00", [i + 1]) for i in range(2, depth)]
    suffix.append((bytes([8, 66, 2]) + bytes(range(32)), []))
    observations = {}
    for i in range(depth, -1, -1):
        if i >= 2:
            head, children = suffix[i - 2]
        else:
            children = refs if i == 0 else [2]
            digests = b"".join(observations[j][:32] for j in children)
            depths = b"".join(observations[j][32:] for j in children)
            payload = bytearray([2 + len(children)]) + digests + depths
            if damage and damage[0] == i:
                payload[damage[1]] ^= 1
            head = bytes([8 + len(children), 2 * len(payload)]) + payload
            suffix.insert(0, (head, children))
        preimage = (
            head
            + b"".join(observations[j][32:] for j in children)
            + b"".join(observations[j][:32] for j in children)
        )
        observations[i] = hashlib.sha256(preimage).digest() + (depth - i).to_bytes(
            2, "big"
        )
    return suffix, b"".join(observations[i] for i in range(depth + 1))


def field_width(value, limit):
    size = max(1, (value.bit_length() + 7) // 8)
    if value < 0 or size > limit:
        raise ValueError("BOC fixture field width")
    return size


def wire(rows, mode, roots=(0,)):
    n = len(rows)
    w = field_width(max(n, len(roots)), 4)
    body = bytearray()
    index = []
    uses = Counter(roots)
    for head, refs in rows:
        body.extend(head)
        for j in refs:
            body.extend(j.to_bytes(w, "big"))
        index.append(len(body))
        uses.update(refs)
    z = field_width(len(body) * (2 if mode & 16 else 1), 8)
    flags = w + 128 * (mode & 1) + 32 * (mode & 2) + 2 * (mode & 16)
    header = (
        bytes.fromhex("b5ee9c72")
        + bytes([flags, z])
        + b"".join(i.to_bytes(w, "big") for i in (n, len(roots), 0))
        + len(body).to_bytes(z, "big")
        + b"".join(i.to_bytes(w, "big") for i in roots)
    )
    if mode & 1:
        header += b"".join(
            (2 * x + (uses[i] > 1) if mode & 16 else x).to_bytes(z, "big")
            for i, x in enumerate(index)
        )
    raw = header + body
    return raw + (checksum(raw) if mode & 2 else b"")


def samples():
    for update in (False, True):
        for depth in (2, 3, 7, 254, 255, 256, 1023, 1024, 1025):
            for damage in (
                (None, (0, 1), (0, -1), (1, 1), (1, -1)) if depth < 8 else (None,)
            ):
                rows, aux = graph(depth, update, damage)
                for mode in MODES if depth < 8 else (0,):
                    yield (
                        mode,
                        wire(rows, mode),
                        aux,
                        depth <= 1024 and damage is None,
                        damage is not None,
                    )


def verify(line, aux, ok):
    status, length, *fields = map(int, line.split())
    expected = aux[:34] if ok else b""
    if ok and len(aux) <= 8 * 34:
        expected += aux[-34:] + aux[:34] * 2
    if (
        status != int(ok)
        or length != len(expected)
        or bytes(fields[:length]) != expected
    ):
        raise ValueError("admission")
    at = length
    for i in range(0, len(aux), 34):
        h, n = fields[at : at + 2]
        at += 2
        rep = bytes(fields[at : at + n])
        if (
            len(rep) != n
            or hashlib.sha256(rep).digest() + h.to_bytes(2, "big") != aux[i : i + 34]
        ):
            raise ValueError("representation")
        at += n
    if at != len(fields):
        raise ValueError("trailing transcript")


def check_rows(d, oracle, roots, rows):
    data = pack(
        ([m, raw[4] & 7, raw[5], len(raw), *raw, *aux] for m, raw, aux, *_ in rows)
    )
    out = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle], input=data, cwd=d
    ).splitlines()
    total = 0
    for (_, raw, aux, ok, _), line in zip(rows, out, strict=True):
        if roots(raw, observations=True) != aux:
            raise ValueError("observation source")
        verify(line, aux, ok)
        total += len(aux) // 34
        actual = run(
            d,
            ROOT / "bazel-bin/cells_replay/cells_replay",
            *map(str, [*raw, 257, *aux]),
        )
        if list(map(int, actual.split())) != (list(raw) if ok else [256]):
            raise ValueError("Rattle admission")
    for pos in (0, 32, len(rows[0][2]) - 1):
        changed = bytearray(rows[0][2])
        changed[pos] ^= 1
        try:
            verify(out[0], changed, True)
        except ValueError:
            continue
        raise ValueError("admission control")
    return total


def replay(d, oracle, roots):
    rows = list(samples())
    inventory = (
        len(rows),
        len({raw for _, raw, *_ in rows}),
        sum(x[3] for x in rows),
        sum(x[4] for x in rows),
    )
    if inventory != (192, 192, 46, 144):
        raise ValueError(inventory)
    total = check_rows(d, oracle, roots, rows)
    if total != 8586:
        raise ValueError(("admission count", total))
    counts = sum(ok and len(aux) <= 8 * 34 for _, _, aux, ok, _ in rows)
    if counts != 36:
        raise ValueError("computed roots")
    print(
        "PASS computed observations 192 frames 36 repeated root lists 36 truncations 36 missing digests"
    )
    return rows


def native(d, binary, rows, legacy):
    check_native(
        d,
        binary,
        [(m, raw, aux, ok, bad, raw) for m, raw, aux, ok, bad in rows],
        legacy,
    )


def check_native(d, binary, rows, legacy):
    data = b"".join(
        (
            json.dumps(
                {"type": "cell", "mode": m, "boc": base64.b64encode(raw).decode()}
            )
            + "\n"
        ).encode()
        for m, raw, *_ in rows
    )
    effect = subprocess.check_output([binary, "codec"], input=data, cwd=d).splitlines()
    for (mode, raw, aux, ok, bad, normal), line in zip(rows, effect, strict=True):
        expected = {
            "outcome": "rejected",
            "reason": "boc",
            "root_hashes": [],
            "facts": {},
        }
        if ok or legacy and bad:
            expected = {
                "outcome": "accepted",
                "root_hashes": [aux[:32].hex().upper()],
                "facts": {"roots": 1, "canonical": raw == normal},
                "reserialized_sha256": hashlib.sha256(normal).hexdigest(),
            }
        if json.loads(line) != expected:
            raise ValueError(("special native", binary, mode, line))


def storage(d, rows):
    folder = Path(os.environ["CODEC_TOOLS"]) / "readers"
    readers.verify(folder, readers.TOOLS)
    inputs = [base64.b64encode(raw) for _, raw, _, ok, _ in rows if ok]
    expected = [
        f"{int.from_bytes(aux[32:34], 'big')}/{aux[:32].hex().upper()},".encode()
        for _, _, aux, ok, _ in rows
        if ok
    ]
    bins = [folder / t for t in readers.TOOLS]
    encoded = [
        readers.packets(expected, readers.invoke(d, exe, "pack", inputs))
        for exe in bins
    ]
    readers.same_structure(*encoded)
    for lines in encoded:
        for binary in bins:
            readers.decoded(expected, readers.invoke(d, binary, "unpack", lines))
