"""Independent decoding of the fixed one-root candidate and state-proof profile."""

from dataclasses import dataclass
from hashlib import sha256

from cells.cases import checksum


def require(test, label):
    if not test:
        raise ValueError(label)


def number(s):
    return int.from_bytes(s, "big")


@dataclass(frozen=True)
class Cell:
    kind: int
    body: bytes
    children: tuple
    levels: tuple

    @property
    def key(self):
        return self.levels[0][0]


def join(desc, size, body, levels):
    depth = 1 + max((d for _, d in levels), default=-1)
    require(depth <= 1024, "depth")
    tail = b"".join(d.to_bytes(2, "big") for _, d in levels) + b"".join(
        h for h, _ in levels
    )
    return sha256(bytes((desc, size)) + body + tail).digest(), depth


def pack(levels):
    return b"".join(h for h, _ in levels) + b"".join(
        d.to_bytes(2, "big") for _, d in levels
    )


def make(desc, size, body, kids, stored):
    require(
        len(body) == (size + 1) // 2 and (not size % 2 or body[-1] & 127), "payload"
    )
    mask = desc >> 5
    kind = body[0] if desc & 8 and body else 0
    require(not desc & 8 or kind in (1, 3, 4), "special type")
    if kind == 1:
        require(
            not stored and desc == 0x28 and size == 72 and body[:2] == b"\x01\x01",
            "pruned branch",
        )
        levels = ((body[2:34], number(body[34:])), join(desc, size, body, ()))
    elif kind in (3, 4):
        require(
            desc == kind + 6 and len(kids) == kind - 2 and size == 2 + 68 * len(kids),
            "wrapper",
        )
        require(pack([c.levels[0] for c in kids]) == body[1:], "child commitment")
        levels = (join(desc, size, body, [c.levels[-1] for c in kids]),)
    else:
        require(mask == int(any(len(c.levels) == 2 for c in kids)), "mask")
        low = join(len(kids), size, body, [c.levels[0] for c in kids])
        levels = (low,)
        if mask:
            levels += (join(desc, size, low[0], [c.levels[-1] for c in kids]),)
    require(not stored or stored == pack(levels), "stored levels")
    return Cell(kind, body, kids, levels)


def decode(raw):
    require(
        raw[:4] == bytes.fromhex("b5ee9c72") and 10 <= len(raw) <= 4_000_000, "header"
    )
    flags, z = raw[4:6]
    w = flags & 7
    require(flags in (1, 2, 225, 226) and z in (2, 3), "profile")
    p = 6

    def take(n):
        nonlocal p
        require(p + n <= len(raw), "truncated")
        p += n
        return raw[p - n : p]

    n = number(take(w))
    require(n and number(take(w)) == 1 and number(take(w)) == 0, "counts")
    span = number(take(z))
    require(number(take(w)) == 0, "root")
    index = [number(take(z)) for _ in range(n)] if flags & 128 else []
    start = p
    require(p + span + (4 if flags & 64 else 0) == len(raw), "frame length")
    records = []
    counts = [1] + [0] * (n - 1)
    for i in range(n):
        desc, size = take(2)
        arity = desc & 7
        require(arity <= 4 and desc >> 5 <= 1, "descriptor")
        stored = take(34 * (1 + (desc >> 5))) if desc & 16 else b""
        body = take((size + 1) // 2)
        refs = tuple(number(take(w)) for _ in range(arity))
        for ref in refs:
            require(i < ref < n, "reference")
            counts[ref] += 1
        records.append((desc & ~16, size, body, refs, stored))
        require(not index or index[i] // 2 == p - start, "cell end")
    require(p == start + span and all(counts), "coverage")
    require(
        not index
        or all((x & 1) == (c > 1) for x, c in zip(index, counts, strict=True)),
        "cache bits",
    )
    require(not flags & 64 or checksum(raw[:-4]) == raw[-4:], "CRC")
    nodes = {}
    for i in reversed(range(n)):
        desc, size, body, refs, stored = records[i]
        nodes[i] = make(desc, size, body, tuple(nodes[j] for j in refs), stored)
    return nodes[0]


def expand(root):
    # Only ordinary nodes are memoized by the loader. A shared pruned
    # reference contributes a call on each occurrence in an expanded parent.
    stack = [root]
    seen = set()
    while stack:
        c = stack.pop()
        require(c.kind in (0, 1), "nested outside profile")
        if c.kind:
            yield c
        elif c.key not in seen:
            yield c
            seen.add(c.key)
            stack.extend(reversed(c.children))


def inspect(raw, ctx, states):
    block = decode(raw)
    require(
        len(block.children) == 4 and block.body[:4] == bytes.fromhex("11ef55aa"),
        "block",
    )
    info, _, update, _ = block.children
    require(
        info.body[:4] == bytes.fromhex("9bc7a987") and update.kind == 4,
        "info or update",
    )
    old, new = update.children
    require(block.key.hex() == ctx["block_id"]["root_hash"].lower(), "candidate root")
    known = {c.key for c in expand(old)}
    cuts = [c.key for c in expand(new) if c.kind]
    require(set(cuts) <= known, "unknown cut")
    same = old.key == new.key
    calls = [] if same else cuts
    previous = []
    for state in states:
        c = decode(state)
        previous.append(c.children[0] if c.kind == 3 else c)
    flags = [True] * 4
    if sha256(raw).hexdigest() != ctx["block_id"]["file_hash"].lower():
        flags[0] = False
    else:
        require(len(previous) == len(ctx["prev"]) in (1, 2), "parents")
        before = (
            previous[0].key
            if len(previous) == 1
            else join(2, 8, bytes.fromhex("5f327da5"), [p.levels[0] for p in previous])[
                0
            ]
        )
        if before != old.key:
            flags[1] = False
        else:
            state = previous[0].body if same else new.body
            require(
                state[:4] == bytes.fromhex("9023afe2")
                and len(state) >= 41
                and len(info.body) >= 51,
                "state header",
            )
            flags[2:] = [
                info.body[43:51] == state[33:41],
                info.body[31:35] == state[29:33],
            ]
    supplied = {c.key: c for root in previous for c in expand(root)}
    virtualized = sum(k in supplied and len(supplied[k].levels) > 1 for k in calls)
    pruned = sum(k in supplied and supplied[k].kind == 1 for k in calls)
    if all(flags[:2]):
        require(set(calls) <= supplied.keys(), "missing prior key")
    return flags, len(set(cuts)), calls, new.key.hex(), same, virtualized, pruned


def controls(raw):
    # The first pinned candidate has a checksummed index and an ordinary block root.
    width, z = raw[4] & 7, raw[5]
    index = 6 + 4 * width + z
    start = index + number(raw[6 : 6 + width]) * z
    require(raw[start : start + 2] == bytes((4, 16)), "control root")
    pos = start + 2 + 8
    # Locate the update by reference and a stored levelled cell by descriptor.
    ends = [number(raw[i : i + z]) // 2 for i in range(index, start, z)]
    offsets = [start] + [start + end for end in ends[:-1]]
    update = offsets[number(raw[pos + 2 * width : pos + 3 * width])]
    require(raw[update : update + 3] == bytes((10, 138, 4)), "control update")
    stored = next(i for i in offsets if raw[i] & 0x30 == 0x30)

    def flip(at, bit=1):
        # Preserve CRC so a failure has to come from the targeted field.
        body = raw[:at] + bytes([raw[at] ^ bit]) + raw[at + 1 : -4]
        return body + checksum(body)

    bad_ref = raw[:pos] + bytes(width) + raw[pos + width :]
    for changed, label in (
        (raw[:-1], "frame length"),
        (raw + b"X", "frame length"),
        (bad_ref, "reference"),
        (raw[:index] + bytes(z) + raw[index + z :], "cell end"),
        (raw[:-1] + bytes([raw[-1] ^ 1]), "CRC"),
        (flip(index + z - 1), "cache bits"),
        (flip(start, 32), "mask"),
        (flip(update + 3), "child commitment"),
        (flip(update + 3 + 64), "child commitment"),
        (flip(stored + 2), "stored levels"),
        (flip(stored + 2 + 64), "stored levels"),
    ):
        try:
            decode(changed)
        except ValueError as e:
            if str(e) != label:
                raise
        else:
            raise RuntimeError("missed BOC control " + label)
