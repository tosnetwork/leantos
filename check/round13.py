"""Byte-level variable-width BOC round trips and native parser boundaries."""

import argparse
import base64
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path

from cells.cases import (
    cached,
    caches,
    chain_graphs,
    envelopes,
    examples,
    framed,
    frames,
    legacy_flags,
    library_plain,
    marked_flags,
    marked_frames,
    marked_plain,
    merkle_children,
    ordered_graphs,
    outside_chains,
    outside_order,
    outside_sharing,
    shared_graphs,
    special_layouts,
    stored_roots,
    wide,
    wider,
)
from compare import ROOT, controls, run
from native_scope import reviewed, tree
from round2 import RTOS, TOS
from round5 import BINARIES

from cells import (
    admission,
    boundaries,
    compressed,
    counter,
    deltas,
    direct,
    forest,
    imports,
    layered_graph,
    levels,
    lz_blocks,
    minimum,
    mixed,
    normalize,
    payload,
    reached,
    readback,
    readers,
    recompute,
    reindex,
    segments,
    special,
    states,
    unions,
    visit,
    weight,
    width,
    window,
)
from cells import frames as frame_check

HERE = ROOT / "check/cells"
ORDER = ordered_graphs()
SHARED = shared_graphs()
CHAINS = chain_graphs()
REINDEXED = list(frame_check.pairs(ORDER, SHARED, CHAINS))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def roots(raw, *, observations=False, with_depth=False):
    # Independent projection for these level-zero DAGs.
    if raw[:4] in (bytes.fromhex("68ff65f3"), bytes.fromhex("acc3a728")):
        w, z = raw[4] & 7, raw[5]
        pos = 6 + 3 * w + z
        crc = raw[0] == 172
        raw = (
            bytes.fromhex("b5ee9c72")
            + bytes([128 + 64 * crc + w])
            + raw[5:pos]
            + bytes(w)
            + raw[pos:]
        )
    w, z = raw[4] & 7, raw[5]
    indexed = bool(raw[4] & 128)
    if raw[4] & 64:
        raw = raw[:-4]

    def word(at):
        return int.from_bytes(raw[at : at + w], "big")

    pos = 6 + 3 * w + z
    targets = [word(pos + i * w) for i in range(word(6 + w))]
    pos += len(targets) * w
    if indexed:
        pos += word(6) * z
    rows = []
    for _ in range(word(6)):
        count = raw[pos] % 8
        end = pos + 2 + (raw[pos + 1] + 1) // 2
        rows.append((raw[pos:end], [word(end + i * w) for i in range(count)]))
        pos = end + count * w
    if pos != len(raw):
        raise ValueError("size")
    cells = {}
    for i in reversed(range(len(rows))):
        head, refs = rows[i]
        children = [cells[x] for x in refs]
        depths = b"".join(n.to_bytes(2, "big") for n, _ in children)
        hashes = b"".join(d for _, d in children)
        cells[i] = (
            max((n for n, _ in children), default=-1) + 1,
            hashlib.sha256(head + depths + hashes).digest(),
        )
    if observations:
        return b"".join(
            cells[i][1] + cells[i][0].to_bytes(2, "big") for i in range(len(rows))
        )
    if with_depth:
        return "".join(
            f"{cells[t][0]}/{cells[t][1].hex().upper()}," for t in targets
        ).encode()
    return [cells[t][1].hex().upper() for t in targets]


def canonical(key, raw):
    if key.startswith("chains-"):
        return CHAINS[raw]
    if key.startswith("sharing-"):
        return SHARED[raw]
    if key.startswith("order-"):
        return ORDER[raw]
    if key.startswith("marked-"):
        if "-library-" in key:
            return library_plain(5 if "-library-5-" in key else 2)
        return marked_plain()
    if key.startswith("stored-"):
        return raw[:9] + bytes([raw[9] - 34, 0, raw[11] - 16, raw[12]]) + raw[47:]
    if key.startswith("reserved-cache-"):
        return wide(1, 1, [0, 0], [(b"", [1, 1]), (b"+", [])])
    if key.startswith(("legacy-", "reserved-")):
        return framed(1, 1, 0)
    if key.startswith("preserve-"):
        return cached(1, 1, int(key[-3]), int(key[-1]))
    if key.startswith("cache-"):
        return wide(
            1, 1, [0, 0] if key.endswith("-1") else [0], [(b"", [1, 1]), (b"+", [])]
        )
    if key.startswith("frame-"):
        return framed(1, 1, int(key[-1]))
    if key.startswith("width-"):
        return wide(1, 1, [0], [(b"*", [])])
    if key.startswith("roots-"):
        # Distinct leaf roots are stored in reverse first-occurrence order.
        order = list(key.removeprefix("roots-"))
        unique = list(reversed(dict.fromkeys(order)))
        return wide(
            1,
            1,
            [unique.index(i) for i in order],
            [(b"AB"[int(i) : int(i) + 1], []) for i in unique],
        )
    return raw


def model_input(key, raw):
    if key.startswith(("stored-", "marked-")):
        return [*raw, 257, *roots(canonical(key, raw), observations=True)]
    if key.startswith("merkle-") or key in ("special-3-1", "special-4-2"):
        return [*raw, 257, *roots(raw, observations=True)]
    return list(raw)


def model(d, rows):
    os.environ["LEAN_PATH"] = str(d)
    (d / "Cells.lean").write_bytes((HERE / "Cells.lean").read_bytes())
    audit = run(d, "lean", "-DwarningAsError=true", "-o", "Cells.olean", "Cells.lean")
    if b"sorryAx" in audit or audit.count(b"'Cells.") != 1098:
        raise ValueError(audit)
    print(audit.decode())
    (d / "Overlay.lean").write_bytes((HERE / "Overlay.lean").read_bytes())
    overlay = run(
        d, "lean", "-DwarningAsError=true", "-o", "Overlay.olean", "Overlay.lean"
    )
    if (
        b"sorryAx" in overlay
        or overlay.count(b"'Cells.Overlay.") != 23
        or overlay.count(b"'Cells.Classes.") != 20
    ):
        raise ValueError(overlay)
    print(overlay.decode())
    prefixes = run(d, "lean", "-DwarningAsError=true", HERE / "Prefixes.lean")
    if (
        b"sorryAx" in prefixes
        or prefixes.count(b"'Cells.Prefixes.") != 82
        or prefixes.count(b"'Cells.StoredGraph.") != 14
        or prefixes.count(b"'Cells.Weighed.") != 14
        or prefixes.count(b"'Cells.Census.") != 16
        or prefixes.count(b"'Cells.Physical.") != 9
        or prefixes.count(b"'Cells.Replay.") != 10
        or prefixes.count(b"'Cells.Stages.") != 12
        or prefixes.count(b"'Cells.Output.") != 11
        or prefixes.count(b"'Cells.Generate.") != 15
        or prefixes.count(b"'Cells.Entry.") != 12
        or prefixes.count(b"'Cells.Whole.") != 13
        or prefixes.count(b"'Cells.FramesRun.") != 16
        or prefixes.count(b"'Cells.Octets.") != 16
        or prefixes.count(b"'Cells.Windows.") != 15
        or prefixes.count(b"'Cells.Charges.") != 19
        or prefixes.count(b"'Cells.History.") != 13
        or prefixes.count(b"'Cells.Traversal.") != 10
        or prefixes.count(b"'Cells.Counters.") != 10
    ):
        raise ValueError(prefixes)
    print(prefixes.decode())
    total = len(rows)
    inputs = [model_input(k, b) for k, b, _ in rows]
    controls = []
    for (key, raw, good), args in zip(rows, inputs, strict=True):
        if good and 257 in args:
            changed = args.copy()
            target = 0 if key.startswith("stored-") else 1
            if key.startswith("marked-") and key.endswith("-1"):
                target = 0
            changed[len(raw) + 1 + 34 * target] ^= 1
            controls.extend([list(raw), args[:-1], args + [0], changed])
    if len(controls) != 3408:
        raise ValueError("cell observation controls")
    inputs.extend(controls)
    rows = rows + [("observation-control", b"", False)] * len(controls)
    partial = list(payload.frames())
    if (
        len({raw for _, raw, _ in partial}) != 768
        or sum(not ok for _, _, ok in partial) != 4
    ):
        raise ValueError("payload frames")
    inputs.extend(list(raw) for _, raw, _ in partial)
    rows.extend(partial)
    for _, left, _, right, _ in REINDEXED:
        for raw in (left, right):
            inputs.append(list(raw))
            rows.append(("reindexed", raw, True))
    inputs.extend([258, *raw] for raw in ORDER)
    rows.extend(("project", raw, True) for raw in ORDER)
    excluded = list(outside_order())
    if len(set(excluded)) != 15 or set(excluded).intersection(ORDER):
        raise ValueError("ordering scope")
    inputs.extend([258, *raw] for raw in excluded)
    rows.extend(("outside-order", raw, False) for raw in excluded)
    inputs.extend([259, *raw] for raw in SHARED)
    rows.extend(("deduplicate", raw, True) for raw in SHARED)
    outside = list(outside_sharing())
    if len(set(outside)) != 16 or set(outside).intersection(SHARED):
        raise ValueError("sharing scope")
    inputs.extend([259, *raw] for raw in outside)
    rows.extend(("outside-sharing", raw, False) for raw in outside)
    inputs.extend([260, *raw] for raw in CHAINS)
    rows.extend(("weighted", raw, True) for raw in CHAINS)
    invalid = list(outside_chains())
    if len(set(invalid)) != 17 or set(invalid).intersection(CHAINS):
        raise ValueError("chains scope")
    inputs.extend([260, *raw] for raw in invalid)
    rows.extend(("outside-chains", raw, False) for raw in invalid)
    data = "".join(" ".join(map(str, b)) + "\n" for b in inputs).encode()
    results = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", HERE / "Oracle.lean"],
        input=data,
        cwd=d,
    )
    binary = ROOT / "bazel-bin/cells_replay/cells_replay"
    for (key, raw, good), args, line in zip(
        rows, inputs, results.splitlines(), strict=True
    ):
        expected = list(raw) if good else [256]
        if key == "project":
            expected = list(ORDER[raw])
        if key == "deduplicate":
            expected = list(SHARED[raw])
        if key == "weighted":
            expected = list(CHAINS[raw])
        actual = run(d, binary, *map(str, args))
        if expected != list(map(int, line.split())) or expected != list(
            map(int, actual.split())
        ):
            raise ValueError((key, line, actual))
    minimum.replay(d, HERE / "Oracle.lean", binary)
    readback.replay(d, HERE, binary)
    frame_check.replay(d, HERE / "Frames.lean", REINDEXED)
    payload.rattle(d, binary)
    reindex.admission(d, HERE / "Graph.lean")
    reindex.replay(d, HERE / "Reindex.lean", (ORDER, SHARED, CHAINS))
    print("PASS cell observation controls", len(controls))
    print("PASS weighted chains", len(CHAINS), "domain refusals", len(invalid))
    print("PASS shared content", len(SHARED), "domain refusals", len(outside))
    print("PASS shared graph order", len(ORDER), "domain refusals", len(excluded))
    print(
        f"PASS cells {total} structural rows",
        sha(data + results),
    )


# These specific historical Rust builds consumed the complete width byte.
# Pin their observed rejection separately. New builds must agree with C++.
OLD_WIDTH_READERS = {
    "4488bde3cf8b2d65a7de322797964468455d969666fec56d7f4c7f6eb56095c0",
    "219162a32e8afd0dd05092f63fbeef2d47ba84c29a47e12047eae34ff1647993",
    "7a911117f22b4806141d750e435e6cbd9c69ec16dbb8e76ce1caad8a28ea5a4c",
    "664bc1423a1fc0bc34a7f551bdc5bb5f3729414a090568d98a766813b7a4cb41",
}


# The width correction alone does not change Merkle child checks.
OLD_MERKLE_READERS = OLD_WIDTH_READERS | {
    "a171f9987497121f59012645be38a3ac2abb7c891c4fc29b991dcba671216d22",
}


def native(d, rows, refs, weighted, imported, crossed, extra_graphs, shared_special):
    # Additionally round-trip all valid cache inputs with cache mode enabled.
    extra = [
        ("preserve-" + k, raw, ok)
        for k, raw, ok in rows
        if k.startswith("cache-") and ok
    ]
    if len(extra) != 128:
        raise ValueError("cache mode coverage")
    complete = layered_graph.replay(d, HERE / "Combined.lean")
    sorted_rows = normalize.replay(d, HERE / "Sorted.lean")
    buffers = boundaries.replay(d, HERE / "BoundaryRead.lean")
    boundaries.preflight(d, HERE / "Limits.lean")
    joined = unions.replay(d, HERE / "Masks.lean")
    layered = levels.replay(d, HERE / "Layers.lean")
    snapshots = None
    if "BLOCK_LOG" in os.environ:
        import state_roots

        snapshots = states.replay(
            d, HERE / "StateGraphs.lean", roots, state_roots.inventory()[0]
        )
    else:
        print("SKIPPED state subgraphs")
    trials = rows + extra
    config = json.loads((HERE / "tools.json").read_text())
    tools = Path(os.environ["CODEC_TOOLS"])
    binaries = [(Path(os.environ["TRANSFER_CLI"]), BINARIES["TRANSFER_CLI"])]
    for revision in dict.fromkeys(refs):
        key = tree(revision)
        binaries.append((tools / key / "codec_conformance", config[key]))
    data = "".join(
        json.dumps(
            {
                "type": "cell",
                "mode": 17 + 2 * int(k[-3])
                if k.startswith("preserve-")
                else int(k[-1])
                if k.startswith("frame-")
                else 0,
                "boc": base64.b64encode(b).decode(),
            }
        )
        + "\n"
        for k, b, _ in trials
    ).encode()
    tos = Path(os.environ["FEE_TOS"])
    folder = tos / "test/conformance/vectors/codec/fixtures"
    if (
        sha(
            "".join(
                f.name + sha(f.read_bytes()) for f in sorted(folder.glob("*.json*"))
            ).encode()
        )
        != "f24028d59d253ce26bf52e91299f86db3df3dd9a599ea874da5a7b89b9ce4024"
    ):
        raise ValueError("corpus drift")
    baseline = None
    for binary, pin in binaries:
        if sha(binary.read_bytes()) != pin:
            raise ValueError(binary)
        out = subprocess.check_output([binary, "codec"], input=data, cwd=d)
        effects = [json.loads(line) for line in out.splitlines()]
        if baseline is None:
            baseline = effects
        differences = 0
        merkle = 0
        for (key, raw, ok), row, expected in zip(
            trials, effects, baseline, strict=True
        ):
            if pin in OLD_WIDTH_READERS and key.startswith("legacy-high-"):
                if (
                    not ok
                    or expected["outcome"] != "accepted"
                    or row
                    != {
                        "outcome": "rejected",
                        "reason": "boc",
                        "root_hashes": [],
                        "facts": {},
                    }
                ):
                    raise ValueError(("historical width", key, row))
                differences += 1
                continue
            if pin in OLD_MERKLE_READERS and key.startswith("merkle-") and not ok:
                if expected["outcome"] != "rejected" or row != {
                    "outcome": "accepted",
                    "root_hashes": roots(raw),
                    "reserialized_sha256": sha(raw),
                    "facts": {"roots": 1, "canonical": True},
                }:
                    raise ValueError(("historical Merkle child", key, row))
                merkle += 1
                continue
            if row != expected or row["outcome"] != ("accepted" if ok else "rejected"):
                raise ValueError((key, row))
            if ok:
                normalized = canonical(key, raw)
                hashes = roots(
                    normalized if key.startswith(("stored-", "marked-")) else raw
                )
                if (
                    row["facts"]
                    != {"canonical": normalized == raw, "roots": len(hashes)}
                    or row["reserialized_sha256"] != sha(normalized)
                    or row["root_hashes"] != hashes
                ):
                    raise ValueError((key, row))
            elif row["reason"] != "boc":
                raise ValueError(key)
        if differences != (1984 if pin in OLD_WIDTH_READERS else 0):
            raise ValueError(("width differences", differences))
        if merkle != (104 if pin in OLD_MERKLE_READERS else 0):
            raise ValueError(("Merkle differences", merkle))
        print("Merkle child differences vs C++", pin, merkle)
        print("Legacy width differences vs C++", pin, differences)
        result = run(
            d,
            "python3",
            tos / "test/conformance/runner/conformance.py",
            "run",
            "--target",
            binary,
            "--harness",
            "codec",
            *sorted(folder.glob("*.jsonl")),
        )
        if (
            result.decode().strip()
            != "compared 5040, equal 5040, mismatched 0, refused 0, skipped 0"
        ):
            raise ValueError(result[:160])
        frame_check.native(d, binary, REINDEXED, roots, sha)
        frame_check.native(d, binary, weighted, roots, sha)
        frame_check.native(d, binary, imported, roots, sha)
        frame_check.native(d, binary, crossed, roots, sha)
        admission.native(d, binary, extra_graphs, pin in OLD_MERKLE_READERS)
        mixed.native(d, binary, shared_special, pin in OLD_MERKLE_READERS)
        if snapshots is not None:
            admission.check_native(d, binary, snapshots, False)
        layered_graph.native(d, binary, pin, complete)
        normalize.native(d, binary, pin, sorted_rows)
        boundaries.native(d, binary, pin, buffers)
        minimum.native(d, binary, pin)
        readback.native(d, binary, pin, roots)
        admission.native(d, binary, joined, False)
        admission.native(d, binary, layered, False)
        print("PASS codec", binary, pin)
    print(minimum.NATIVE)
    print(readback.NATIVE)
    direct.replay(d, HERE / "Compressed.lean", tools / "readers")
    print(
        "PASS compressed Merkle 716 direct packets 244 ordered roots 1188 native refusals"
    )
    compressed.replay(d, HERE / "Packets.lean", roots, tools / "readers")
    print(
        "PASS stateless envelopes 67 packets 52 native root checks 82 native refusals"
    )
    admission.storage(d, [row[:5] for row in complete])
    print(
        "PASS layered graphs 518 frames 336 accepted 182 damaged fields 2688 compressed decodes"
    )
    normalize.storage(d, sorted_rows)
    print(
        "PASS mixed order 560 frames 140 canonical outputs 1680 ordered roots 4480 compressed decodes"
    )
    boundaries.check_readers(d, buffers)
    print(
        "PASS input boundaries 156 frames 90 memory 108 stream 18 strict 1118 size checks 4 edits restored"
    )
    admission.storage(d, joined)
    print(
        "PASS mask unions 357 graphs 2142 frames 1386 refusals 6048 compressed decodes"
    )
    admission.storage(d, layered)
    print(
        "PASS pruned levels 47 chains 282 frames 96 depth refusals 1488 compressed decodes 3 controls"
    )
    if snapshots is not None:
        print(
            "PASS state graphs 1403 shared subgraphs 247171 rows 67096 repeated references 1391 reordered"
        )
    print(
        "PASS weight 384 graphs 106 reordered 768 native calls per engine 4 edits rejected and restored"
    )
    print(
        "PASS import 384 graphs 240 shortened 4608 native calls per engine 4 edits rejected and restored"
    )
    print("PASS forest 96 crossed pairs 384 differences 1152 native calls per engine")
    print("PASS reindexed frames 2304 native calls per engine")
    print(f"PASS cache reserialization {len(extra)} per engine")
    print(
        f"PASS cells native {len(rows)} cases and 5040 fixtures per engine",
        len(binaries),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--main", action="store_true")
    controls()
    refs = [RTOS]
    if parser.parse_args().main:
        tips = tuple(
            run(ROOT.parent / r, "git", "rev-parse", "origin/main").decode().strip()
            for r in ["tos", "rtos"]
        )
        if tips != (TOS, RTOS) and not reviewed(*tips):
            raise ValueError(tips)
        refs.append(tips[1])
    rows = (
        list(examples())
        + list(wider())
        + list(frames())
        + list(caches())
        + list(envelopes())
        + list(legacy_flags())
        + list(special_layouts())
        + list(merkle_children())
        + list(stored_roots())
        + list(marked_frames())
        + list(marked_flags())
        + list(marked_frames(library=2))
        + list(marked_frames(library=5))
        + [(f"order-{i}", raw, True) for i, raw in enumerate(ORDER)]
        + [(f"chains-{i}", raw, True) for i, raw in enumerate(CHAINS)]
        + [(f"sharing-{i}", raw, True) for i, raw in enumerate(SHARED)]
    )
    if (
        len({k for k, _, _ in rows}) != 24153
        or len({raw for _, raw, _ in rows}) != 24153
        or len(rows) != 24153
    ):
        raise ValueError("coverage")
    if (
        len(ORDER) != 6332
        or len(set(ORDER.values())) != 3600
        or any(roots(b) != roots(c) or ORDER[c] != c for b, c in ORDER.items())
    ):
        raise ValueError("canonical graph order")
    if (
        len(SHARED) != 4011
        or len(set(SHARED.values())) != 1140
        or any(roots(b) != roots(c) or SHARED[c] != c for b, c in SHARED.items())
    ):
        raise ValueError("canonical content")
    if (
        len(CHAINS) != 1692
        or len(set(CHAINS.values())) != 564
        or any(roots(b) != roots(c) or CHAINS[c] != c for b, c in CHAINS.items())
    ):
        raise ValueError("canonical chains")
    with tempfile.TemporaryDirectory() as tmp:
        model(Path(tmp), rows)
        if "CODEC_TOOLS" in os.environ:
            counter.verify(Path(tmp), refs)
            extra_graphs = admission.replay(Path(tmp), HERE / "Admission.lean", roots)
            shared_special = mixed.replay(Path(tmp), HERE / "Pairs.lean", roots)
            payload.replay(Path(tmp))
            recompute.replay(Path(tmp), HERE / "Rebuilt.lean")
            print(
                "PASS stored recomputation 744 frames 48 accepted 1260 Rust rows 150 mismatches 4 edits restored"
            )
            reached.replay(Path(tmp), HERE / "Reach.lean")
            print(
                "PASS reach bitmap 32823 graphs 10140 fully reached 22683 first misses 4 edits restored"
            )
            window.replay(Path(tmp), HERE / "Seek.lean")
            print(
                "PASS storage windows 33 layouts 19905 spans 63 fills 132 preflight refusals 3 edits restored"
            )
            special.replay(Path(tmp), HERE / "Fields.lean")
            imported = imports.replay(Path(tmp), HERE / "Import.lean")
            crossed = forest.replay(Path(tmp), HERE / "Terms.lean")
            weighted = weight.replay(Path(tmp), HERE / "Weight.lean")
            visit.replay(Path(tmp), HERE / "Visit.lean")
            width.replay(Path(tmp), HERE / "Width.lean")
            native(
                Path(tmp),
                rows,
                refs,
                weighted,
                imported,
                crossed,
                extra_graphs,
                shared_special,
            )
            encoded = readers.replay(
                Path(tmp),
                Path(os.environ["CODEC_TOOLS"]) / "readers",
                rows,
                canonical,
                roots,
            )
            tools = Path(os.environ["CODEC_TOOLS"]) / "readers"
            lz_blocks.replay(Path(tmp), HERE / "BlockRead.lean", tools, encoded, roots)
            lz_blocks.proofs(Path(tmp), HERE / "Deep.lean", tools)
            segments.replay(Path(tmp), HERE / "Parts.lean", tools, roots)
            print(
                "PASS improved payloads 1024 lengths 64 branching cases 1088 accepted 42 refused per reader"
            )
            deltas.replay(Path(tmp), HERE / "Edges.lean", tools, roots)
            print(
                "PASS improved edges 1732 field and packet checks 89 ordered graphs 99 refusals per reader"
            )
            print(
                "PASS LZ4 blocks 4680 emitted 2316 matches 2308 overlaps 136 baseline and 10 improved successes 104 refusals per reader"
            )
            print(
                "PASS mixed sharing 72 triples 936 observations 144 field refusals 576 compressed decodes"
            )
            admission.storage(Path(tmp), extra_graphs)
            print(
                "PASS special admission 192 frames 8586 observations 144 field refusals 2 depth refusals 368 compressed decodes"
            )
        else:
            print("SKIPPED native codec")
