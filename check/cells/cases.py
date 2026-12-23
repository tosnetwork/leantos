"""Canonical examples, envelope errors and out-of-profile native boundary cases."""


def bag(records):
    data = b"".join(records)
    return (
        bytes.fromhex("b5ee9c720101") + bytes([len(records), 1, 0, len(data), 0]) + data
    )


def examples():
    for bits in [
        0,
        1,
        2,
        3,
        4,
        5,
        6,
        7,
        8,
        9,
        15,
        16,
        255,
        256,
        257,
        511,
        512,
        1000,
        1016,
        1017,
        1023,
    ]:
        whole, odd = divmod(bits, 8)
        payload = bytes([170]) * whole + (bytes([128 >> (odd)]) if odd else b"")
        yield f"bits-{bits}", bag([bytes([0, 2 * whole + bool(odd)]) + payload]), True
    for n in range(1, 5):
        yield (
            f"shared-{n}",
            bag([bytes([n, 0]) + bytes([1]) * n, bytes([0, 2, 42])]),
            True,
        )
    yield "library", bag([bytes([8, 66, 2]) + bytes(32)]), True
    raw = bag([bytes([1, 0, 1]), bytes([0, 2, 42])])
    for n in range(1, len(raw)):
        yield f"short-{n}", raw[:n], False
    for name, row in [
        ("self", [1, 0, 0]),
        ("past", [1, 0, 1]),
        ("many", [5, 0, 1, 1, 1, 1, 1]),
        ("bad-pad", [0, 1, 0]),
        ("missing-ref", [1, 0]),
        ("missing-byte", [0, 2]),
    ]:
        yield name, bag([bytes(row)]), False
    yield "magic", bytes(1) + raw[1:], False


def chain(depth):
    def two(n):
        return n.to_bytes(2, "big")

    data = b"".join(b"\x01\x00" + two(i + 1) for i in range(depth)) + bytes(2)
    return (
        bytes.fromhex("b5ee9c720202")
        + two(depth + 1)
        + two(1)
        + two(0)
        + two(len(data))
        + two(0)
        + data
    )


def wide(w, z, roots, records):
    def put(n):
        return n.to_bytes(w, "big")

    body = b"".join(
        bytes([len(refs), len(data) * 2]) + data + b"".join(map(put, refs))
        for data, refs in records
    )
    return (
        bytes.fromhex("b5ee9c72")
        + bytes([w, z])
        + put(len(records))
        + put(len(roots))
        + put(0)
        + len(body).to_bytes(z, "big")
        + b"".join(map(put, roots))
        + body
    )


def wider():
    for w in range(1, 5):
        for z in range(1, 9):
            yield f"width-{w}-{z}", wide(w, z, [0], [(b"*", [])]), True
    for roots in [[0, 1], [1, 0], [0, 0], [0, 1, 0]]:
        yield (
            "roots-" + "".join(map(str, roots)),
            wide(1, 1, roots, [(b"A", []), (b"B", [])]),
            True,
        )
    for depth in [255, 256, 1023, 1024, 1025]:
        yield f"depth-{depth}", chain(depth), depth <= 1024
    # One long chain and a shortcut into its suffix. A late arrival at
    # the join must replace the shorter path, even with repeated edges.
    for depth in (1023, 1024, 1025):
        tail = [(b"", [i + 1]) for i in range(1, depth)] + [(b"", [])]
        for j in (2, 3, 64, 1023):
            for k, refs in enumerate(([1, j], [j, 1], [1, 1, j, j], [j, j, j, 1])):
                raw = wide(2, 2, [0], [(b"", refs)] + tail)
                yield f"joined-{depth}-{j}-{k}", raw, depth <= 1024
    raw = wide(4, 8, [0], [(b"", [1]), (b"*", [])])
    for end in range(11, len(raw)):
        yield f"short-wide-{end}", raw[:end], False
    yield "invalid-root", wide(2, 2, [1], [(b"*", [])]), False
    yield "invalid-target", wide(2, 2, [0], [(b"", [256])]), False
    yield "invalid-size", raw[:18] + bytes([255]) * 8 + raw[26:], False


def checksum(data):
    crc = 0xFFFFFFFF
    for byte in data:
        crc ^= byte
        for _ in range(8):
            crc = (crc >> 1) ^ (0x82F63B78 if crc & 1 else 0)
    return (crc ^ 0xFFFFFFFF).to_bytes(4, "little")


def framed(w, z, mode):
    data = wide(w, z, [0], [(b"", [1]), (b"+", [])])
    header = 6 + 4 * w + z
    index = (
        ((2 + w).to_bytes(z, "big") + (5 + w).to_bytes(z, "big")) if mode & 1 else b""
    )
    raw = (
        data[:4]
        + bytes([w + (128 if mode & 1 else 0) + (64 if mode & 2 else 0)])
        + data[5:header]
        + index
        + data[header:]
    )
    return raw + (checksum(raw) if mode & 2 else b"")


def frames():
    if checksum(b"123456789") != bytes.fromhex("839206e3"):
        raise ValueError("CRC32C check")
    for w in range(1, 5):
        for z in range(1, 9):
            for m in range(4):
                yield f"frame-{w}-{z}-{m}", framed(w, z, m), True
    for m in [2, 3]:
        raw = framed(1, 1, m)
        for i in range(4):
            b = bytearray(raw)
            b[-1 - i] ^= 1
            yield f"crc-{m}-{i}", bytes(b), False
    for i in [11, 12]:
        raw = bytearray(framed(1, 1, 1))
        raw[i] -= 1
        yield f"index-{i}", bytes(raw), False
    # Actual body length 259 cannot be represented by this one-byte size.
    yield (
        "wrapped-size",
        bytes([181, 238, 156, 114, 1, 1, 2, 1, 0, 3, 0, 1, 254])
        + bytes([42]) * 127
        + bytes([1, 0, 254])
        + bytes([43]) * 127,
        False,
    )


def cached(w, z, crc, duplicate_root, flipped=None):
    roots = [0, 0] if duplicate_root else [0]
    data = wide(w, z, roots, [(b"", [1, 1]), (b"+", [])])
    start = 6 + (3 + len(roots)) * w + z
    # Cell zero appears in roots only. The leaf has two incoming edges.
    entries = [2 * (2 + 2 * w) + int(duplicate_root), 2 * (5 + 2 * w) + 1]
    if flipped is not None:
        entries[flipped] ^= 1
    raw = (
        data[:4]
        + bytes([w + 160 + 64 * crc])
        + data[5:start]
        + b"".join(n.to_bytes(z, "big") for n in entries)
        + data[start:]
    )
    return raw + (checksum(raw) if crc else b"")


def caches():
    for w in range(1, 5):
        for z in range(1, 9):
            for crc in [0, 1]:
                for repeated in [0, 1]:
                    yield (
                        f"cache-{w}-{z}-{crc}-{repeated}",
                        cached(w, z, crc, repeated),
                        True,
                    )
    for crc in [0, 1]:
        for repeated in [0, 1]:
            for flip in [0, 1]:
                yield (
                    f"flip-{crc}-{repeated}-{flip}",
                    cached(1, 1, crc, repeated, flip),
                    False,
                )
    raw = framed(1, 1, 0)
    yield "cache-without-index", raw[:4] + bytes([33]) + raw[5:], False
    # The body's length is representable, but its doubled offset is not.
    raw = wide(1, 1, [0], [(bytes(126), [])])
    yield (
        "wrapped-cache",
        raw[:4] + bytes([161]) + raw[5:11] + bytes([0]) + raw[11:],
        False,
    )


def legacy(w, z, crc):
    raw = framed(w, z, 1)
    pos = 6 + 3 * w + z
    raw = (
        bytes.fromhex("acc3a728" if crc else "68ff65f3")
        + bytes([w])
        + raw[5:pos]
        + raw[pos + w :]
    )
    return raw + (checksum(raw) if crc else b"")


def envelopes():
    for w in range(1, 5):
        for z in range(1, 9):
            for crc in [0, 1]:
                yield f"legacy-{w}-{z}-{crc}", legacy(w, z, crc), True
    for mask in (8, 16, 24):
        for mode in range(4):
            raw = bytearray(framed(1, 1, mode))
            raw[4] |= mask
            if mode & 2:
                raw[-4:] = checksum(raw[:-4])
            yield f"reserved-{mask}-{mode}", bytes(raw), True
    for crc in (0, 1):
        for position in (7, 10, 11):
            raw = bytearray(legacy(1, 1, crc))
            raw[position] += 1
            if crc:
                raw[-4:] = checksum(raw[:-4])
            yield f"legacy-bad-{crc}-{position}", bytes(raw), False
    raw = legacy(1, 1, 1)
    yield "legacy-bad-crc", raw[:-1] + bytes([raw[-1] ^ 1]), False
    for mask in (8, 16, 24):
        for mode in (2, 3):
            raw = bytearray(framed(1, 1, mode))
            raw[4] |= mask
            yield f"stale-{mask}-{mode}", bytes(raw), False
        for crc in (0, 1):
            raw = bytearray(cached(1, 1, crc, 1))
            raw[4] |= mask
            if crc:
                raw[-4:] = checksum(raw[:-4])
            yield f"reserved-cache-{mask}-{crc}", bytes(raw), True


def legacy_flags():
    for crc in (0, 1):
        for w in range(1, 5):
            for z in range(1, 9):
                for high in range(1, 32):
                    raw = bytearray(legacy(w, z, crc))
                    raw[4] |= high << 3
                    if crc:
                        yield f"stale-old-{w}-{z}-{high}", bytes(raw), False
                        raw[-4:] = checksum(raw[:-4])
                    yield f"legacy-high-{crc}-{w}-{z}-{high}", bytes(raw), True
        for low in (0, 5, 6, 7):
            for high in range(32):
                raw = bytearray(legacy(1, 1, crc))
                raw[4] = high * 8 + low
                if crc:
                    raw[-4:] = checksum(raw[:-4])
                yield f"invalid-old-{crc}-{low}-{high}", bytes(raw), False


def special_layouts():
    from hashlib import sha256

    def record(tag, body, count, odd=False):
        data = bytes([tag]) + body
        return bag(
            [bytes([8 + count, 2 * len(data) - odd]) + data + bytes([1]) * count]
            + ([leaf] if count else [])
        )

    leaf = bytes([0, 2, 42])
    digest = sha256(leaf).digest()
    yield "empty-special", bag([bytes([8, 0])]), False
    for tag in range(256):
        if tag not in (2, 3, 4):
            yield f"special-tag-{tag}", record(tag, digest, 0), False
    for tag, count in [(2, 0), (3, 1), (4, 2)]:
        body = digest * max(1, count) + bytes(count * 2)
        for refs in range(5):
            yield f"special-{tag}-{refs}", record(tag, body, refs), refs == count
        for name, data in [("short", body[:-1]), ("long", body + b"x")]:
            yield f"special-{tag}-{name}", record(tag, data, count), False
        for i in range(7):
            yield (
                f"special-{tag}-partial-{i}",
                record(tag, body[:-1] + bytes([1 << i]), count, True),
                False,
            )


def merkle_children():
    from hashlib import sha256

    leaf = bytes([0, 2, 42])
    digest = sha256(leaf).digest()
    parent = bytes([1, 0, 2])
    nested = sha256(parent[:2] + bytes(2) + digest).digest()
    for tag, hashes, depths, refs in [
        (3, nested, bytes([0, 1]), bytes([1])),
        (4, nested + digest, bytes([0, 1, 0, 0]), bytes([1, 2])),
    ]:

        def envelope(fields, refs=refs, tag=tag):
            head = bytes([8 + len(refs), 2 * (len(fields) + 1), tag])
            return bag([head + fields + refs, parent, leaf])

        payload = hashes + depths
        yield f"merkle-{tag}", envelope(payload), True
        for i in range(len(payload)):
            bad = bytearray(payload)
            bad[i] ^= 1
            yield f"merkle-{tag}-byte-{i}", envelope(bad), False
        if tag == 4:
            yield "merkle-swap-hashes", envelope(digest + nested + depths), False
            yield "merkle-swap-depths", envelope(hashes + bytes([0, 0, 0, 1])), False


def stored_roots():
    """Compact root descriptor with independently calculated metadata."""
    from hashlib import sha256

    for key, raw, good in examples():
        if not good or not key.startswith(("bits-", "shared-", "library")):
            continue
        tag = raw[11]
        children = tag % 8
        if children:
            leaf = bytes([0, 2, 42])
            material = (
                raw[11:13] + bytes(2 * children) + sha256(leaf).digest() * children
            )
        else:
            material = raw[11:]
        stored = sha256(material).digest() + bytes([0, int(bool(children))])
        header = raw[:9] + bytes([raw[9] + 34, 0, tag + 16, raw[12]])
        encoded = header + stored + raw[13:]
        yield f"stored-{key}", encoded, True
        for i in range(34):
            bad = bytearray(encoded)
            bad[13 + i] ^= 1
            yield f"stored-{key}-byte-{i}", bytes(bad), False


def marked_plain():
    return wide(1, 1, [0], [(b"Z", [1, 1]), (b"X", [])])


def library_leaf(tag):
    return bytes([8, 66, tag]) + bytes(range(32))


def library_plain(tag):
    return bag([b"\x02\x02Z\x01\x01", library_leaf(tag)])


def marked_frames(*, cache=False, reserved=0, library=None):
    """Shared leaf, with the root, the child or both carrying metadata."""
    from hashlib import sha256

    legacy = library is not None
    leaf = library_leaf(library) if legacy else b"\x00\x02X"
    child = sha256(leaf).digest()
    root = sha256(b"\x02\x02Z" + bytes(4) + child * 2).digest()
    for w in range(1, 5):
        for z in range(1, 9):
            if reserved and (w, z) != (1, 1):
                continue
            for mode in (1, 3) if cache or legacy else range(4):
                for mask in (1, 2, 3):
                    prefix = f"marked-{w}-{z}-{mode}"
                    if cache or reserved:
                        prefix += f"-flags-{32 * cache + reserved}"
                    if legacy:
                        prefix += f"-library-{library}"
                    key = f"{prefix}-{mask}"
                    records = []
                    edits = []
                    for i, (data, digest) in enumerate(
                        [
                            (b"\x02\x02Z" + (1).to_bytes(w, "big") * 2, root),
                            (leaf, child),
                        ]
                    ):
                        if mask & (1 << i):
                            start = sum(map(len, records)) + 2
                            edits.extend([start, start + 31, start + 32, start + 33])
                            data = (
                                bytes([data[0] + 16, data[1]])
                                + digest
                                + bytes([0, 1 - i])
                                + data[2:]
                            )
                        records.append(data)
                    body = b"".join(records)
                    index = b""
                    if mode & 1:
                        # The sole root occurs once. Both edges refer to the leaf.
                        first, last = len(records[0]), len(body)
                        if cache:
                            first, last = 2 * first, 2 * last + 1
                        index = first.to_bytes(z, "big") + last.to_bytes(z, "big")
                    header = (
                        bytes.fromhex("b5ee9c72")
                        + bytes(
                            [
                                w
                                + (mode & 1) * 128
                                + (mode >> 1) * 64
                                + 32 * cache
                                + reserved,
                                z,
                            ]
                        )
                        + (2).to_bytes(w, "big")
                        + (1).to_bytes(w, "big")
                        + bytes(w)
                        + len(body).to_bytes(z, "big")
                        + bytes(w)
                        + index
                    )
                    crc = bool(mode & 2)
                    if legacy:
                        # Both legacy magics imply an index and omit the root list.
                        magic = "acc3a728" if crc else "68ff65f3"
                        header = (
                            bytes.fromhex(magic)
                            + bytes([w])
                            + header[5 : 6 + 3 * w + z]
                            + index
                        )
                    core = header + body
                    if legacy and library != 2:
                        # Correct metadata for an unknown exotic tag isolates layout.
                        yield key, core + (checksum(core) if crc else b""), False
                        continue
                    if legacy:
                        wrong = bytearray(core)
                        wrong[6 + 2 * w - 1] = 2
                        yield (
                            key + "-roots",
                            bytes(wrong) + (checksum(wrong) if crc else b""),
                            False,
                        )
                    raw = core + (checksum(core) if crc else b"")
                    yield key, raw, True
                    for pos in edits:
                        changed = bytearray(core)
                        changed[len(header) + pos] ^= 1
                        yield (
                            f"{key}-byte-{pos}",
                            bytes(changed) + (checksum(changed) if crc else b""),
                            False,
                        )
                    if index:
                        wrong = bytearray(core)
                        wrong[len(header) - z - 1] ^= 2 if cache else 1
                        yield (
                            key + "-offset",
                            bytes(wrong) + (checksum(wrong) if crc else b""),
                            False,
                        )
                    if cache:
                        for j in (0, 1):
                            wrong = bytearray(core)
                            wrong[len(header) - 1 - j * z] ^= 1
                            yield (
                                f"{key}-cache-{j}",
                                bytes(wrong) + (checksum(wrong) if crc else b""),
                                False,
                            )
                    if crc:
                        yield key + "-crc", raw[:-1] + bytes([raw[-1] ^ 1]), False


def marked_flags():
    yield from marked_frames(cache=True)
    for reserved in (8, 16, 24):
        for cache in (False, True):
            yield from marked_frames(cache=cache, reserved=reserved)


def ordered_graphs():
    """Reference projection by reverse traversal, followed by reverse allocation."""
    from itertools import product

    def encode(roots, edges, table):
        return wide(
            1,
            1,
            [table.index(r) for r in roots],
            [(bytes([65 + i]), [table.index(j) for j in edges[i]]) for i in table],
        )

    out = {}
    choices = [a for n in range(1, 5) for a in product([2, 3], repeat=n)]
    for roots in [(0, 1), (1, 0), (0, 1, 0), (1, 0, 1)]:
        for a, b in product(choices, repeat=2):
            edges = (a, b, (), ())
            raw = encode(roots, edges, [0, 1, 2, 3])
            # Children are allocated before their parents. A repeated visit
            # does not allocate another slot. Wire order reverses allocation.
            visited = [j for r in roots for j in reversed(edges[r])]
            table = list(reversed(dict.fromkeys(visited + list(roots))))
            out[raw] = encode(roots, edges, table)
    if len(out) != 3600:
        raise ValueError("shared graph inventory")
    for output in sorted(set(out.values())):
        if out.setdefault(output, output) != output:
            raise ValueError("unstable graph projection")
    return out


def outside_order():
    # These are model domain controls. Some are valid BOCs.
    parents = [(b"A", [2]), (b"B", [2])]
    leaves = [(b"C", []), (b"D", [])]
    for roots in ([0], [0, 0], [0, 1, 1], [0, 1, 0, 1]):
        yield wide(1, 1, roots, parents + leaves)
    for w, z in ((1, 2), (2, 1)):
        yield wide(w, z, [0, 1], parents + leaves)
    for records in [
        parents + leaves * 2,
        parents + [leaves[0]] * 2,
        [parents[0]] * 2 + leaves,
        [(b"A", []), parents[1]] + leaves,
        [(b"A", [1]), parents[1]] + leaves,
        [(b"A", [4]), parents[1]] + leaves,
        parents + [(b"C", [3]), leaves[1]],
        parents + [(b"E", []), leaves[1]],
        parents + [(b"CC", []), leaves[1]],
    ]:
        yield wide(1, 1, [0, 1], records)


def shared_graphs():
    """Mode-zero graphs. Nested tuples define equality without digest comparisons."""
    from itertools import product

    def lists(a, b, limit):
        return [w for n in range(1, limit + 1) for w in product((a, b), repeat=n)]

    def project(labels, refs):
        def record(i):
            return labels[i], tuple(record(j) for j in refs[i])

        root = record(0)
        branches = list(dict.fromkeys(reversed(root[1])))
        leaves = list(dict.fromkeys(t for b in branches for t in reversed(b[1])))
        order = [root] + branches[::-1] + leaves[::-1]
        return wide(
            1,
            1,
            [0],
            [(bytes([t]), [order.index(j) for j in edges]) for t, edges in order],
        )

    out = {}
    top = [r for r in lists(1, 2, 4) if len(set(r)) == 2]
    edges = lists(3, 4, 2)
    for branches, leaves in product((b"AB", b"AA"), (b"CD", b"CC")):
        labels = b"R" + branches + leaves
        for root, x, y in product(top, edges, edges):
            refs = (root, x, y, (), ())
            raw = wide(
                1,
                1,
                [0],
                [(bytes([k]), e) for k, e in zip(labels, refs, strict=True)],
            )
            out[raw] = project(labels, refs)
    if len(out) != 3168 or [
        sum(b[6] == n for b in out.values()) for n in (3, 4, 5)
    ] != [528, 1452, 1188]:
        raise ValueError("shared content inventory")
    for output in sorted(set(out.values())):
        if out.setdefault(output, output) != output:
            raise ValueError("unstable sharing projection")
    return out


def outside_sharing():
    # Profile failures include otherwise valid BOCs.
    base = [(b"R", [1, 2]), (b"A", [3]), (b"B", [4]), (b"C", []), (b"D", [])]
    for w, z in ((2, 1), (1, 2)):
        yield wide(w, z, [0], base)
    for roots in ([0, 0], [1]):
        yield wide(1, 1, roots, base)
    for index, entry in [
        (0, (b"S", [1, 2])),
        (0, (b"R", [1])),
        (0, (b"R", [2, 2])),
        (0, (b"R", [1, 3])),
        (1, (b"A", [])),
        (1, (b"A", [2])),
        (1, (b"A", [3, 4, 3])),
        (1, (b"E", [3])),
        (2, (b"BB", [4])),
        (2, (b"B", [5])),
        (3, (b"C", [4])),
        (4, (b"F", [])),
    ]:
        rows = base.copy()
        rows[index] = entry
        yield wide(1, 1, [0], rows)


def chain_graphs():
    """Allocate descendants of zero-weight nodes before ordinary descendants."""
    out = {}
    for a in range(2, 96):
        for b in (2, 3, 8, 15, 31, 32):
            # Node indices grow from root to leaf in each chain.
            left = list(range(a))
            right = list(range(a, a + b))
            allocated = []
            for branch, top in ((right, b), (left, min(a, 63 - b))):
                weight = 0
                for j in reversed(range(len(branch))):
                    limit = top if j == 0 else min(63, len(branch) - j)
                    weight += 1
                    if weight > limit:
                        weight = 0
                        allocated.extend(reversed(branch[j + 1 :]))
            for branch in (right, left):
                for node in reversed(branch[1:]):
                    if node not in allocated:
                        allocated.append(node)
            allocated.extend([right[0], left[0]])

            def pack(order, a=a, b=b):
                refs = [order.index(i) + 1 for i in (0, a)]
                rows = [(b"R", refs)]
                for i in order:
                    children = (
                        [] if i in (a - 1, a + b - 1) else [order.index(i + 1) + 1]
                    )
                    rows.append((b"A" if i < a else b"B", children))
                return wide(1, 1 if 3 + 4 * (a + b) < 256 else 2, [0], rows)

            normalized = pack(allocated[::-1])
            for order in (left + right, right + left, allocated[::-1]):
                out[pack(order)] = normalized
    return out


def outside_chains():
    base = [(b"R", [1, 3]), (b"A", [2]), (b"A", []), (b"B", [4]), (b"B", [])]
    for w, z in ((1, 2), (2, 1)):
        yield wide(w, z, [0], base)
    for roots in ([1], [0, 0]):
        yield wide(1, 1, roots, base)
    for i, item in [
        (0, (b"R", [3, 1])),
        (0, (b"R", [1])),
        (0, (b"S", [1, 3])),
        (0, (b"R", [1, 1])),
        (1, (b"A", [])),
        (1, (b"A", [2, 2])),
        (1, (b"A", [3])),
        (2, (b"B", [])),
        (3, (b"B", [])),
        (4, (b"BB", [])),
    ]:
        yield wide(1, 1, [0], base[:i] + [item] + base[i + 1 :])
    yield wide(1, 1, [0], base + [(b"A", [])])
    for a, b in ((96, 2), (2, 33)):
        chain = [(b"R", [1, a + 1])]
        for i in range(1, a + b + 1):
            chain.append((b"A" if i <= a else b"B", [] if i in (a, a + b) else [i + 1]))
        yield wide(1, 1 if a + b < 64 else 2, [0], chain)
