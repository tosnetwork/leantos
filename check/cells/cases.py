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
