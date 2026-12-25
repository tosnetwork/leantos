"""Compare a reverse-pass observation check with real storage guard expressions."""

import base64
import hashlib
import os
import subprocess
from pathlib import Path

from cells.visit import pack
from compare import run

from cells import admission, payload, readers

HERE = Path(__file__).parent


def program():
    boc = payload.load(
        "FEE_RTOS",
        payload.RUST,
        "block/src/boc.rs",
        "e0ed2a8177c0657e84764102315b33fdfecb809ec00b250f49897eb6b0c3845a",
    )
    cell = payload.load(
        "FEE_RTOS",
        payload.RUST,
        "block/src/cell/mod.rs",
        "4750d31dd36f14b26c6e4bfa181e1b34a2b9d7ec4fa6c05afeae7d94b5b90dbf",
    )
    excerpts = [
        (44, 45),
        (49, 49),
        (198, 211),
        (278, 280),
        (284, 284),
        (288, 298),
        (308, 357),
        (370, 380),
        (383, 396),
        (450, 452),
        (464, 469),
        (472, 474),
        (493, 498),
    ]
    return (
        (HERE / "recompute.rs.in")
        .read_text()
        .replace("@TYPES@", cell(88, 99))
        .replace("@MASK@", cell(142, 144))
        .replace("@PARTS@", "\n".join(cell(a, b) for a, b in excerpts))
        .replace("@UNHASH@", boc(2336, 2346))
        .replace("@CHECK@", boc(2353, 2358))
    )


def samples():
    for update in (False, True):
        for depth in (2, 5, 8):
            for damage in (None, (0, 1), (0, 33 if not update else 65)):
                cells, obs = admission.graph(depth, update, damage)
                table = [obs[i : i + 34] for i in range(0, len(obs), 34)]
                yield cells, table, {}, damage is None
                yield cells, table, dict(enumerate(table)), damage is None
                if damage and not update:
                    changed = bytearray(table[1])
                    changed[damage[1] - 1] ^= 1
                    yield cells, table, {1: bytes(changed)}, False
                if not damage:
                    for i in range(len(table)):
                        for j in (0, 31, 32, 33):
                            claim = bytearray(table[i])
                            claim[j] ^= 1
                            yield cells, table, {i: bytes(claim)}, False


def replay(d, oracle):
    inputs = []
    expected = []
    guards = []
    verdict = []
    valid = 0
    real = []
    roots = []
    for cells, table, marks, ok in samples():
        parts = []
        saved = []
        trace = []
        for i, (head, refs) in enumerate(cells):
            key = (
                head
                + b"".join(table[j][32:] for j in refs)
                + b"".join(table[j][:32] for j in refs)
            )
            if hashlib.sha256(key).digest() != table[i][:32]:
                raise ValueError("representation input")
            trace.extend((len(key), *key))
            claim = marks.get(i, b"")
            raw = bytes([head[0] + 16, head[1]]) + claim + head[2:] if claim else head
            parts.append((raw, refs))
            saved.append(int(not claim or claim == table[i]))
            guards.append([*table[i], len(raw), *raw, *head])
            verdict.append(saved[-1])
        for mode in range(4):
            body = admission.wire(parts, mode)
            inputs.append([mode, len(body), *body, *b"".join(table)])
            expected.append(
                [int(all(saved)), int(ok), *saved, *(table[0] if ok else b""), *trace]
            )
            valid += int(ok)
            if ok:
                real.append(base64.b64encode(body))
                roots.append(
                    f"{int.from_bytes(table[0][32:], 'big')}/{table[0][:32].hex().upper()},".encode()
                )
    if (
        len(inputs),
        valid,
        len(guards),
        sum(verdict),
        len(set(map(tuple, inputs))),
    ) != (744, 48, 1260, 1110, 744):
        raise ValueError("metadata inventory")
    actual = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle],
        cwd=d,
        input=pack(inputs),
        timeout=90,
    )
    for i, (line, want) in enumerate(zip(actual.splitlines(), expected, strict=True)):
        if list(map(int, line.split())) != want:
            raise ValueError(("recomputed", i, line[:80], want[:30]))

    def build(src):
        (d / "recompute.rs").write_text(src)
        run(
            d,
            "rustc",
            "--edition=2021",
            "-C",
            "overflow-checks=yes",
            "recompute.rs",
            "-o",
            "recompute-rust",
        )
        return list(
            map(
                int,
                subprocess.check_output(
                    ["./recompute-rust"], cwd=d, input=pack(guards), timeout=60
                ).splitlines(),
            )
        )

    code = program()

    tools = Path(os.environ["CODEC_TOOLS"]) / "readers"
    readers.verify(readers.HERE, readers.SOURCES)
    readers.verify(tools, readers.TOOLS)
    for binary in readers.TOOLS:
        readers.packets(
            roots, readers.invoke(d, (tools / binary).resolve(), "pack", real)
        )
    for a, b, changes in (
        ("cell.repr_hash().as_slice() != cell::hash(raw, 0)", "false", 75),
        ("cell.repr_depth() != cell::depth(raw, 0)", "false", 75),
        ("|| cell.repr_depth()", "&& cell.repr_depth()", 150),
        (
            "((d[0] as u16) << 8) | (d[1] as u16)",
            "((d[1] as u16) << 8) | (d[0] as u16)",
            90,
        ),
    ):
        if code.count(a) != 1:
            raise ValueError(a)
        outcomes = build("#![allow(dead_code)]\n" + code.replace(a, b))
        if sum(x != y for x, y in zip(outcomes, verdict, strict=True)) != changes:
            raise ValueError(("metadata mutation", a))
    if build(code) != verdict:
        raise ValueError("storage guard")
