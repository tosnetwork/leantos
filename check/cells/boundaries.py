"""Resolve the first frame, the whole buffer and strict storage independently."""

import base64
import hashlib
import json
import os
import subprocess
from collections import Counter
from pathlib import Path

from cells.frames import MODES, checksum
from cells.visit import pack

from cells import admission, layered_graph, readers

STREAM = layered_graph.OLD_PRUNED | {
    "487f46f3d3e2b9cb532dc5ed7f11dc60e720040479f6f5980918775ffe5be4d0"
}


def cases():
    for a, b in [(0, 1), (170, 85), (255, 255)]:
        raw = bytes([0, 4, a, b])
        digest = hashlib.sha256(raw).digest()
        for m in MODES:
            first = admission.wire([(raw, [])], m)
            second = admission.wire([(b"\0\0", [])], m)
            crc = bool(m & 2)
            for tail in (
                b"",
                b"\x00",
                b"\xff",
                second,
                checksum(first),
                second + checksum(first + second),
            ):
                buf = first + tail
                valid = not crc or checksum(buf[:-4]) == buf[-4:]
                yield m, buf, first, digest, [len(first), int(valid), 1, int(not tail)]
            for p in (6, 10, len(first) - 1) if not a else (len(first) - 1,):
                yield (
                    m,
                    first[:p],
                    first,
                    digest,
                    [0 if p == 6 else len(first), 0, 0, 0],
                )
            if crc:
                altered = first[:-1] + bytes([first[-1] ^ 1])
                yield m, altered, first, digest, [len(first), 0, 0, 0]
                yield (
                    m,
                    altered + checksum(altered),
                    first,
                    digest,
                    [len(first), 1, 0, 0],
                )


def replay(d, oracle):
    rows = list(cases())
    data = pack(
        [*normal[(14 if mode & 1 else 13) :][:2], *digest, *buf]
        for mode, buf, normal, digest, _ in rows
    )
    lines = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        input=data,
        cwd=d,
        timeout=60,
    ).splitlines()
    for line, r in zip(lines, rows, strict=True):
        if list(map(int, line.split())) != r[-1]:
            raise ValueError((r, line))
    votes = Counter(tuple(r[-1][1:]) for r in rows)
    if (
        len(rows) != 156
        or len({r[1] for r in rows}) != 156
        or votes
        != {(1, 1, 1): 18, (1, 1, 0): 63, (1, 0, 0): 9, (0, 1, 0): 27, (0, 0, 0): 39}
    ):
        raise ValueError(("reader boundaries", votes))
    return rows


def native(d, tool, pin, rows):
    stream = pin in STREAM
    requests = "".join(
        json.dumps(
            {"type": "cell", "mode": mode, "boc": base64.b64encode(buf).decode()}
        )
        + "\n"
        for mode, buf, *_ in rows
    )
    out = subprocess.check_output(
        [tool, "codec"], input=requests.encode(), cwd=d, timeout=60
    )
    for line, (_, buf, normal, digest, verdicts) in zip(
        out.splitlines(), rows, strict=True
    ):
        if verdicts[1 + stream]:
            expected = {
                "outcome": "accepted",
                "root_hashes": [digest.hex().upper()],
                "facts": {"canonical": buf == normal, "roots": 1},
                "reserialized_sha256": hashlib.sha256(normal).hexdigest(),
            }
        else:
            expected = {
                "outcome": "rejected",
                "reason": "boc",
                "root_hashes": [],
                "facts": {},
            }
        if json.loads(line) != expected:
            raise ValueError((tool, line, buf.hex(), verdicts))


def check_readers(d, rows):
    folder = Path(os.environ["CODEC_TOOLS"]) / "readers"
    readers.verify(folder, readers.TOOLS)
    for _, buf, normal, digest, (_, memory, stream, strict) in rows:
        data = base64.b64encode(buf) + b"\n"
        for name in readers.TOOLS:
            result = subprocess.run(
                [folder / name, "pack"],
                check=False,
                input=data,
                cwd=d,
                capture_output=True,
                timeout=15,
            )
            cpp = name == "reader-cpp"
            success = memory if cpp else strict
            if success:
                if result.returncode or result.stderr:
                    raise ValueError((name, buf.hex(), result.stderr))
                readers.packets(
                    [b"0/" + digest.hex().upper().encode() + b","],
                    result.stdout.splitlines(),
                )
                continue
            if result.stdout or result.returncode != (5 if cpp else 1):
                raise ValueError(("reject", name, buf.hex(), result))
            if cpp:
                continue
            if stream and memory:
                expect = f"Error: Actual boc length {len(buf)} in not equal calculated one {len(normal)}\n".encode()
                if result.stderr != expect:
                    raise ValueError(("storage", buf.hex(), result.stderr))
            elif stream:
                if not result.stderr.startswith(b"Error: crc not the same, values: "):
                    raise ValueError(("memory", buf.hex(), result.stderr))
            elif len(buf) in (6, 10):
                if result.stderr != b"Error: failed to fill whole buffer\n":
                    raise ValueError(("header", result.stderr))
            elif len(buf) < len(normal):
                expect = f"Error: Actual boc length {len(buf)} is smaller than calculated one {len(normal)}\n".encode()
                if result.stderr != expect:
                    raise ValueError(("short", result.stderr))
            elif not result.stderr.startswith(b"Error: crc not the same, values: "):
                raise ValueError(("stream", result.stderr))


def lengths():
    maximum = 2**64 - 1
    for i in (0, 1):
        for c in (0, 1):
            for k in (0, 1):
                for n in (1, 255, 256, 2**32 - 1):
                    for z in (1, 2, 4, 8):
                        start = 10 + z
                        index = i * n * z
                        edge = maximum - start - index - 4 * c
                        for body in sorted(
                            {2 * n, edge, edge + 1, maximum - start, maximum}
                        ):
                            total = start + index + body + 4 * c
                            for actual in sorted(
                                {
                                    min(maximum, total - 1),
                                    min(maximum, total),
                                    min(maximum, total + 1),
                                }
                            ):
                                yield (
                                    [i, c, k, n, z, start, body, actual],
                                    int(actual == total if k else actual >= total),
                                )
                        yield [i, c, k, n, z, maximum, 0, maximum], int(not i and not c)


def preflight(d, oracle):
    from cells.payload import RUST, load
    from compare import run

    src = load(
        "FEE_RTOS",
        RUST,
        "block/src/boc.rs",
        "e0ed2a8177c0657e84764102315b33fdfecb809ec00b250f49897eb6b0c3845a",
    )
    code = (
        oracle.with_name("limits.rs.in").read_text().replace("@CHECK@", src(2674, 2696))
    )
    pairs = list(lengths())
    data = pack([r for r, _ in pairs])
    want = [v for _, v in pairs]

    def execute(cmd):
        return list(
            map(
                int,
                subprocess.check_output(
                    cmd, input=data, cwd=d, timeout=60
                ).splitlines(),
            )
        )

    if execute(["lean", "-DwarningAsError=true", "--run", oracle]) != want:
        raise ValueError("size model")

    def build(text):
        (d / "limits.rs").write_text(text)
        run(
            d,
            "rustc",
            "--edition=2021",
            "-C",
            "overflow-checks=yes",
            "limits.rs",
            "-o",
            "length-probe",
        )
        return execute(["./length-probe"])

    if (len(want), len({tuple(r) for r, _ in pairs}), sum(want)) != (1118, 1118, 352):
        raise ValueError("size inventory")
    for before, after, changes in (
        ("actual_len < len", "actual_len <= len", 144),
        ("actual_len != len", "actual_len < len", 64),
        (" * 4", " * 3", 256),
        ("index_included as u64", "has_crc as u64", 225),
    ):
        out = build(code.replace(before, after))
        if sum(a != b for a, b in zip(out, want, strict=True)) != changes:
            raise ValueError(("size mutation", before))
    if build(code) != want:
        raise ValueError("size extraction")
