"""Referenced continuations and residual code with ordinary, cold child cells."""

import base64
import json

from cells.cases import bag
from reference_chain import reference_chains
from slice_replay import replay
from store_cases import digest, leaves

OPS = [
    0xDB35,
    0xDB3C,
    0xDB3D,
    0xDB3E,
    0xDB3F,
    0xE300,
    0xE301,
    0xE302,
    0xE303,
    0xE30D,
    0xE30E,
    0xE30F,
    0xE380,
    0xE3C0,
]


def rows():
    for k in range(14):
        for sub in range(64 if k >= 12 else 1):
            mask = 1 << (sub % 32)
            for refs in range(1 + (2 if k == 11 else int(k not in (0, 4, 12)))):
                for cont in range(1 + int(k in (0, 9, 10, 12))):
                    xs = [0, 1, -1, None]
                    if k >= 12:
                        xs += [
                            mask,
                            mask - 1,
                            -mask,
                            -mask - 1,
                            0xFFFFFFFF,
                            -0xFFFFFFFF,
                        ]
                    stacks = [
                        (),
                        (42, None),
                        (42, 1),
                        *((x,) for x in dict.fromkeys(xs)),
                    ]
                    for args in stacks:
                        edges = [26, 76, 126, 144, 149, 167, 172, 44, 49, 67, 72]
                        if cont:
                            edges = [18, *[e + 18 for e in edges]]
                        if k >= 12 and sub % 32 not in (0, 31):
                            budgets = [1000]
                        else:
                            budgets = sorted(
                                {0, 1000, *(e - d for e in edges for d in (0, 1))}
                            )
                        for gas in budgets:
                            yield k, sub, refs, cont, args, gas


def program(row):
    k, sub, _, cont, *_ = row
    return b"\x91\x76" * cont + (OPS[k] + sub).to_bytes(2, "big") + b"\x79"


def request(row, version):
    _, _, refs, _, args, gas = row
    code = program(row)
    head = bytes([refs, 2 * len(code)]) + code + bytes(range(1, refs + 1))
    data = bag([head, *[bytes([0, 2, 0x77 + i]) for i in range(refs)]])
    return (
        json.dumps(
            {
                "stack": [
                    {"type": "null"} if x is None else {"type": "int", "value": str(x)}
                    for x in args
                ],
                "gas": {"max": gas, "limit": gas},
                "global_version": version,
                "code": base64.b64encode(data).decode(),
            }
        )
        + "\n"
    )


def model(i, row):
    k, sub, r, c, args, g = row
    x = args[-1] if args else 0
    tag = 2 if x is None else int(x < 0)
    return (
        " ".join(map(str, [i, 2018, g, k, sub, r, c, len(args), tag, abs(x or 0)]))
        + "\n"
    )


def observation(row, status, gas, values):
    k, _, refs, cont, args, budget = row
    if status == 14 and gas > budget and values == [gas]:
        return -14, gas, False, [str(gas)]
    if status in (2, 6, 7) and gas <= budget and values == [0]:
        return status, gas, False, ["0"]
    if status or gas > budget or len(values) < 3:
        raise ValueError("reference flow result")
    keep, offset, cursor, *markers = values
    if (
        not 0 <= keep <= len(args)
        or len(markers) > 2
        or any(x not in (6, 7, 8, 9) for x in markers)
    ):
        raise ValueError("reference flow stack")
    stack = ["null" if x is None else str(x) for x in args[:keep]]
    if k in (0, 3, 4):
        code = program(row)
        if offset != 16 + 16 * cont or cursor != refs:
            raise ValueError("residual code range")
        root = (
            digest("".join(f"{b:08b}" for b in code), leaves(0x77, refs)).hex().upper()
        )
        stack.append(f"slice:{root}:{offset}-{len(code) * 8}:{cursor}-{refs}")
    elif offset or cursor:
        raise ValueError("unexpected code slice")
    return 0, gas, True, stack + list(map(str, markers))


def ref_flows(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=list(rows()),
        count=12394,
        model=model,
        request=request,
        observation=observation,
        oracle_name="RefFlow",
        name="reference flow",
        plural="reference flow rows",
    )
    if native:
        reference_chains(d)
