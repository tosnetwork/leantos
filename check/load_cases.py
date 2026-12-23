"""D6, D718–D71B and D71C–D71F. Fixed lengths are encoded as width minus one."""

import base64
import json

from slice_cases import bag, item
from slice_replay import replay
from window_cases import cell_hash, pattern


def rows():
    for k in (0xD6, *range(0x18, 0x20)):
        dyn = 0x18 <= k < 0x1C
        for g in (0, 25, 26, 30, 31, 33, 34, 38, 39, 75, 76, 83, 84, 1000):
            if g == 1000:
                sizes = range(1024) if dyn else range(1, 257)
                for x in sizes:
                    for n in (max(0, x - 1), x, min(1023, x + 1)):
                        yield k, g, 2, n, x % 5, x + 3
            for a, n, r in [(0, 0, 0), (1, 0, 0), (2, 0, 0), (2, 1, 4), (2, 1023, 3)]:
                for t in (
                    [0, 1, 2, 3, 4, 5, 258, 259, 260, 1026, 1027] if dyn and a else [4]
                ):
                    yield k, g, a, n, r, t if a or not dyn else 0

        if not dyn:
            for g in (0, 25, 26, 33, 34, 75, 76, 83, 84, 1000):
                for a, n, r in [(0, 0, 0), (1, 0, 0), (2, 1023, 4)]:
                    yield k, g, a, n, r, 260


def request(row, v):
    k, g, a, n, r, t = row
    if t == 260 and not 0x18 <= k < 0x1C:
        code = bytes([k]) if k == 0xD6 else bytes([0xD7, k])
    elif k == 0xD6:
        code = bytes([k, t - 4])
    elif k >= 0x1C:
        code = bytes([0xD7, k, t - 4])
    else:
        code = bytes([0xD7, k])
    stack = [item((pattern(n), r) if a == 2 else False)] if a else []
    if 0x18 <= k < 0x1C and t:
        stack.append(
            {"type": "null"} if t == 1 else {"type": "int", "value": str(t - 3)}
        )
    return (
        json.dumps(
            {
                "code": base64.b64encode(
                    bag([bytes([0, 2 * len(code)]) + code])
                ).decode(),
                "gas": {"limit": g, "max": g},
                "stack": stack,
                "global_version": v,
            }
        )
        + "\n"
    )


def model(i, row):
    k, g, a, n, r, t = row
    # 256 represents the missing immediate. Dynamic tags use the same
    # null and integer convention as the slice capacity checks.
    arg = t if 0x18 <= k < 0x1C else t - 4
    return " ".join(map(str, [i, 2007, k, g, a, n, r, arg])) + "\n"


def observation(row, status, gas, values):
    if status:
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    k, _, _, n, r, _ = row
    quiet = k in (0x1A, 0x1B, 0x1E, 0x1F)
    pre = k in (0x19, 0x1B, 0x1D, 0x1F)
    flag = values[-1:] if quiet else []
    if quiet and flag not in ([-1], [0]):
        raise ValueError((row, values))
    count = int(not pre) + int(flag != [0])
    if len(values) != 4 * count + len(flag):
        raise ValueError((row, values))
    result = []
    for i in range(0, 4 * count, 4):
        lo, hi, start, end = values[i : i + 4]
        if not (0 <= lo <= hi <= n and 0 <= start <= end <= r):
            raise ValueError((row, values))
        result.append(f"slice:{cell_hash(n, r)}:{lo}-{hi}:{start}-{end}")
    return 0, gas, True, result + list(map(str, flag))


def loads(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(dict.fromkeys(rows())),
        count=19132,
        model=model,
        observation=observation,
        request=request,
        oracle_name="Loads",
        name="load",
        plural="loads",
    )
