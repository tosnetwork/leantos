"""Project every fully ordinary shared subgraph from the pinned state table."""

import hashlib
import subprocess

from cells import admission


def graphs(records):
    clean = []
    cases = []
    total = repeated = widest = 0
    for i, (obs, special, _, _, refs) in enumerate(records):
        if any(not 0 <= j < i for j in refs):
            raise ValueError("non-postorder state record")
        clean.append(not special and all(clean[j] for j in refs))
        if not clean[-1]:
            continue
        seen = set()
        stack = [i]
        extra = 0
        while stack:
            j = stack.pop()
            if j in seen:
                extra += 1
                continue
            seen.add(j)
            stack.extend(records[j][-1])
        if not extra:
            continue
        total += len(seen)
        repeated += extra
        widest = max(widest, len(seen))
        # Original ids are child-first. Reverse only the physical order.
        ids = {j: k for k, j in enumerate(sorted(seen, reverse=True))}
        rows = []
        for j in ids:
            _, _, odd, payload, children = records[j]
            head = bytes([len(children), 2 * len(payload) - odd] + payload)
            rows.append((head, [ids[k] for k in children]))
        raw = admission.wire(rows, 0)
        expected = obs[0].to_bytes(32, "big") + obs[1].to_bytes(2, "big")
        cases.append((raw, expected))
    inventory = (
        sum(clean),
        len(cases),
        len({raw for raw, _ in cases}),
        total,
        repeated,
        widest,
    )
    if inventory != (9153, 1403, 1403, 247171, 67096, 288):
        raise ValueError(("state graph inventory", inventory))
    return cases


def compare(cases, lines, root):
    digest = hashlib.sha256()
    changed = 0
    results = []
    for (raw, expected), line in zip(cases, lines, strict=True):
        normal = bytes(map(int, line.split()))
        if any(
            root(wire, observations=True)[:34] != expected for wire in (raw, normal)
        ):
            raise ValueError("state graph observation")
        for blob in (raw, normal, expected):
            digest.update(len(blob).to_bytes(4, "big"))
            digest.update(blob)
        changed += normal != raw
        results.append((0, raw, expected, True, False, normal))
    if (
        changed != 1391
        or digest.hexdigest()
        != "52864fc07d8531d42764ed8a7f01093ddc38cb998fb26ec960302eb590ee6dcd"
    ):
        raise ValueError("state graph transcript")
    return results


def replay(d, oracle, root, records):
    cases = graphs(records)
    data = b"".join((" ".join(map(str, raw)) + "\n").encode() for raw, _ in cases)
    lines = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", oracle], cwd=d, input=data
    ).splitlines()
    return compare(cases, lines, root)
