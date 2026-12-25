"""CP0 BLS API receipts on public fixtures; cryptographic outputs are inputs to this check."""

import base64
import json

from cells.cases import bag
from config_cases import NULL, sl
from param_cases import integer
from slice_replay import replay
from store_cases import digest

# Public min_pk fixtures produced with blst 0.3.16 and the VM POP domain.
# Preserve the signed fixture bytes across project renames. OTHER uses
# b"client" for its second signer. The negative control changes the first message.
SIGNED_MESSAGE = bytes.fromhex("7261746f73")
COMBINED = bytes.fromhex(
    "9094bf66400cdd99308ab4bf4400b4543c369dc5eb183a891d2499eae280a92bdea3c039acf4a0e1dcd7f8161649a741"
)
PK = bytes.fromhex(
    "922d3faa698133761f4bb76a260733e7b02668b31d2928d07ca0bd9969cf3b09f0ce1686f476fce819901d9721c8931b"
)
Q = bytes.fromhex(
    "a174828c962f89278d0f1238407209b334d46e568e6b556278da43e830049f8ab5be58069565786981dd24bb8fa4fdfb"
)
SIG = bytes.fromhex(
    "b1f5f80ab51a6b6a11f250e0ab5a60b0b827ac4f255fae57eaaf835f5676fc118dfd818a5d48916e7d267756ad79df420a022ee23af110dd77c0eac952c9bb255b80fd1d3e0adeacf10e5dd211d64f0d23b4a1e42a7b1c2732629a0f93dd9af8"
)
U = bytes.fromhex(
    "a7be8dc031954b443baed0a26e7c978983000123d62d3a48ef8891b2e9b84b7064ccff67aba5d7b177f1e16948aa9cbd106f3898de08438a364c6c00c95920a21558f549914abd7d9312343f2e5423a3d1fbf1148305c222ce4b53a7019eab9d"
)
AGG = bytes.fromhex(
    "afab738074e9fefc693ecc54a8fd160092856b9f7243c000e2fd64e2abb2b6033a7dd0a6a7a6eab04bba80ffd06ebf421623406812b93330755bc4a1e76d954ebe7b950234b6425e92be7a8820e109e6eaba5883cb761245f63b266c63bed9eb"
)
OTHER = bytes.fromhex(
    "81e1361441837a3179fe0eb4e161f46c9e640d41d69b9454061e09363e47b567cb480ed15eedbffac779aa02f7eaeeec14a4cdf4a802bdf7afdf2fcfc164fe25a9983b49b7d19bd5409d3eeea916d7e50bbc043efb18ce7d715a4412cf81fa30"
)
# ce2b5d61 vm/tests/test_bls.rs G1 and G2 map fixtures, without the test slice terminator.
FIELD1 = bytes.fromhex(
    "7abd13983c76661a98659da83066c71bd6581baf20c82c825b007bf8057a258dc53f7a6d44fb6fdecb63d9586e845d92"
)
MAP1 = bytes.fromhex(
    "b1902667aa48b8acfe31802ace1774abad7d0328be2224f5d239b9f8b82172d5077dd56f779db47666d94405bf740d6c"
)
FIELD2 = bytes.fromhex(
    "cce34c6322b8f3b455617a975aff8b6eaedf04fbae74a8890db6bc3fab0475b94cd8fbde0e1182ce6993afd56ed6e71919cae59c891923b4014ed9e42d9f0e1a779d9a7edb64f5e2fd600012805fc773b5092af5d2f0c6c0946ee9ad8394bf19"
)
MAP2 = bytes.fromhex(
    "8daf02bb3b3dca16883b251cb1a2eda65d10a29de23d06908a0e3c383b16a525242725a24900c973f1990d4a50de980500c0ede436577136c4c4e810e8308e1894b17a3ec112084cb3b6768e2d52b09da007f2071ec650776e0e0d27e2627e94"
)

ORDER = 52435875175126190479447740508185965837690552500527637822603658699938581184513
ZERO = (bytes([192]) + bytes(47), bytes([192]) + bytes(95))


def request(row, v):
    k, t, g = row
    j = (k - 4) % 9
    a, b = (PK, Q) if k < 13 else (SIG, U)
    zero = ZERO[int(k >= 13)]
    op = (0, 1, 2, 3, *range(16, 25), *range(32, 41), 48, 49)[k]
    raw = bytes([249, 48, op])
    data = []
    msg = sl(SIGNED_MESSAGE if t != 1 else b"client!")
    if k == 0:
        data = [sl(PK), msg, sl(SIG)]
    elif k == 1:
        data = [sl(SIG), integer(1)] if t == 1 else [sl(SIG), sl(U), integer(2)]
    elif k == 2:
        data = [sl(PK), sl(Q), integer(2), msg, sl(AGG)]
    elif k == 3:
        data = [sl(PK), msg, sl(Q), sl(b"client"), integer(2), sl(OTHER)]
    elif k == 22:
        data = [sl(PK), sl(ZERO[1] if t == 1 else SIG), integer(1)]
    elif k < 22:
        if j == 0:
            data = [sl(a), sl(zero if t == 1 else b)]
        if j == 1:
            data = [sl(a), sl(zero if t == 1 else a)]
        if j == 2:
            data = [sl(zero)]
        if j == 3:
            data = [sl(a), integer(0 if t == 1 else 1)]
        if j == 4:
            data = (
                [sl(a), integer(1), integer(1)]
                if t == 1
                else [sl(a), integer(1), sl(b), integer(1), integer(2)]
            )
        if j == 6:
            data = [sl(FIELD1 if k < 13 else FIELD2)]
        if j in (7, 8):
            data = [sl(zero if t == 1 else a)]
    if t == 2:
        data = []
    if t == 3:
        data[-1] = NULL
    return (
        json.dumps(
            {
                "code": base64.b64encode(bag([bytes([0, 6]) + raw])).decode(),
                "global_version": v,
                "stack": data,
                "gas": {"max": 100000, "limit": g},
            }
        )
        + "\n"
    )


def price(k, t):
    if (
        t == 2
        and k not in (6, 10, 11, 15, 19, 20)
        or t == 3
        and k in (1, 2, 3, 8, 17, 22)
    ):
        return 0
    n = 1 if t == 1 else 2
    if k == 1:
        return n * 4350 - 2650
    if k == 8:
        return 11375 + 630 * n + 8820 * n // 4
    if k == 17:
        return 30388 + 1280 * n + 22840 * n // 4
    return (
        61000,
        0,
        64000,
        83500,
        3900,
        3900,
        750,
        5200,
        0,
        0,
        2350,
        2950,
        0,
        6100,
        6100,
        1550,
        10550,
        0,
        0,
        7950,
        4250,
        0,
        31800,
        0,
    )[k]


def unique():
    rows = []
    for k in range(24):
        for t in (
            (0,)
            if k in (9, 18, 23)
            else (0, 2, 3)
            if k in (6, 10, 15, 19)
            else range(4)
        ):
            c = 34 + price(k, t)
            for g in sorted(
                {0, 33, 34, c - 1, c, c + 4, c + 5, c + 49, c + 50, 100000}
            ):
                rows.append((k, t, g))
    return rows


def model(index, row):
    return " ".join(map(str, [index, 2043, *row])) + "\n"


def expected(row):
    k, t, g = row
    err = 2 if t == 2 else 7 if t == 3 else 0
    used = 0
    for c in [34, price(k, t), 50 if err else 5]:
        used += c
        if used > g:
            return 14, used, [used]
    if err:
        return err, used, [0]
    if k in (0, 2, 3):
        kind = 1 - t
    elif k == 1:
        kind = 6 if t == 1 else 7
    elif k == 22:
        kind = t
    elif k == 23:
        kind = 2
    else:
        j = (k - 4) % 9
        base = 3 if k < 13 else 6
        if j == 6:
            kind = 9 if k < 13 else 10
        elif j == 7:
            kind = 1
        elif j == 8:
            kind = t
        else:
            kind = base + ((1, 2, 2, 0, 1, 2)[j] if t == 0 else (0, 0, 2, 2, 0, 2)[j])
    return 0, used, [kind, price(k, t)]


def observation(row, status, gas, values):
    if (status, gas, values) != expected(row):
        raise ValueError(("BLS API", row, status, gas, values, expected(row)))
    if status:
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    kind = values[0]
    if kind < 3:
        return 0, gas, True, [str((0, -1, ORDER)[kind])]
    raw = (PK, COMBINED, ZERO[0], SIG, AGG, ZERO[1], MAP1, MAP2)[kind - 3]
    h = digest("".join(f"{v:08b}" for v in raw), []).hex().upper()
    return 0, gas, True, [f"slice:{h}:0-{len(raw) * 8}:0-0"]


def bls_calls(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=unique(),
        count=770,
        model=model,
        observation=observation,
        request=request,
        oracle_name="PairingOps",
        name="BLS API",
        plural="BLS API rows",
    )
