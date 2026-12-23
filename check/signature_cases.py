"""Public VM signature fixtures. Verification is external to the decision model."""

import base64
import json

from cells.cases import bag
from config_cases import NULL, sl
from param_cases import integer
from slice_replay import replay

# Public outputs of fresh signing fixtures generated with cryptography.
# Input for both algorithms is bytes(range(32)), ECDSA uses SHA-256.
ED = bytes.fromhex("4ecf5a148c9d017d43367ee8ad37e88f362f5b2cfd68c725952a158274dde33e")
EDSIG = bytes.fromhex(
    "195ea552e6d1d922443a51d27f1dbae8eda83a4072b37f4e69eabff1789305c71611519a003957cb1d55aa3b4cf1aa7d4f8f7efa86a2d6e98f19823509498206"
)
P = bytes.fromhex("02280e27464a89658e7db1137626e1e3197313206e07bce0f46377733c46bdd2c1")
PSIG = bytes.fromhex(
    "edf7f0ed27e0099a7b295be9816bbe8fa26712df4e2b0d2945c9056ea4c024dfaa961b4ce897e7865c0f23476f9c4caf9fb68437dcc485bbe28660417aba0a31"
)

# Existing public vectors at ce2b5d61 vm/tests/test_app_specific.rs.
REC = (
    22331814027392488307105736075480205742348666473969333634173732071459215699411,
    28,
    72188030107017171866617227647805629756021428596569046199967415849707266278927,
    13282575217854591023620411938469150084981210273956175544447397945087449567053,
)
TWEAK = (
    67440697529755357170833902638082027757174990339341203083254101640286959872673,
    74924293035910479391722402064445116846233519489532129672590201416884966237605,
)
OUT = (
    (
        21072357408343070128712378251742180313787053800286652796374427952533996402375,
        90884071343725393946073044816555309859522368395601566415999734440459367428202,
    ),
    (
        64413765334373615256431619272192145611940832188761109400357366900816717656493,
        38413212773925975206491627475824297433573791488541950698576399555806511550725,
    ),
)


# Public libsodium outputs. Multiples 1, 2, 3 and FROMHASH(bytes(range(64))).
POINTS = (
    102651481954198948695408991041606107487729423467545670950322577403614277217654,
    48074487330273963923922157365918574336273011965350013600919792151764305951001,
    67147472321077473189428879560314373476680856981175513785379918034979692282457,
    21025986620576422163260046090350875479317563816184114713510786832431323468117,
)
ORDER = 2**252 + 27742317777372353535851937790883648493


def request(row, v):
    k, t, g = row
    q = k >= 13
    op = k - 6 if q else k
    raw = (bytes([183]) if q else b"") + bytes([249, 16 + k if k < 6 else 32 + op - 6])
    if k >= 6:
        bad = 2**256 - 1
        p, j, _, _ = POINTS
        vals = (
            [
                int.from_bytes(bytes(range(32)), "big"),
                int.from_bytes(bytes(range(32, 64)), "big"),
            ],
            [p],
            [p, j],
            [j, p],
            [p, 2],
            [3],
            [],
        )[op - 6]
        if t == 1:
            vals[0] = -1 if op == 6 else 0 if op == 11 else bad
        if t == 2:
            vals[1] = 0
        data = list(map(integer, vals))
    elif k == 2:
        data = list(map(integer, REC))
        if t == 1:
            data[1] = integer(4)
        if t == 2:
            data[1] = integer(1)
        if t == 3:
            data[1] = integer(256)
    elif k == 3:
        data = list(map(integer, TWEAK))
        if t == 1:
            data[1] = integer(2**256 - 1)
        if t == 3:
            data[1] = integer(-1)
    else:
        msg = bytes(range(32)) if t != 1 else bytes(32)
        sig = EDSIG if k < 2 else PSIG
        key = integer(int.from_bytes(ED, "big")) if k < 2 else sl(P)
        data = [
            sl(msg) if k % 2 else integer(int.from_bytes(msg, "big")),
            sl(sig[:-1] if t == 2 else sig),
            key,
        ]
        if t == 3:
            data[-1] = integer(-1) if k < 2 else sl(P[:-1])
    if t == 4:
        data = []
    if t == 5:
        data[-1] = NULL
    return (
        json.dumps(
            {
                "code": base64.b64encode(
                    bag([bytes([0, 2 * len(raw)]) + raw])
                ).decode(),
                "global_version": v,
                "stack": data,
                "gas": {"max": 4000, "limit": g},
            }
        )
        + "\n"
    )


def unique():
    return [
        (k, t, g)
        for k in range(18)
        for t in (
            range(6)
            if k < 6
            else (0,)
            if k == 12
            else (0, 1, 2, 4, 5)
            if k in (10, 16)
            else (0, 1, 4, 5)
        )
        if (k, t) != (3, 2)
        for g in (
            0,
            25,
            26,
            30,
            31,
            33,
            34,
            38,
            39,
            75,
            76,
            83,
            84,
            225,
            226,
            230,
            231,
            233,
            234,
            238,
            239,
            275,
            276,
            625,
            626,
            630,
            631,
            633,
            634,
            638,
            639,
            675,
            676,
            775,
            776,
            780,
            781,
            783,
            784,
            788,
            789,
            1275,
            1276,
            1280,
            1281,
            1525,
            1526,
            1530,
            1531,
            2025,
            2026,
            2030,
            2031,
            2033,
            2034,
            2038,
            2039,
            2075,
            2076,
            3525,
            3526,
            3530,
            3531,
            4000,
        )
    ]


def model(index, row):
    return " ".join(map(str, [index, 2042, *row])) + "\n"


def expected(row):
    k, t, g = row
    q = k >= 13
    op = k - 6 if q else k
    fault = 2 if t == 4 else 7 if t == 5 else 0
    if k < 6:
        fault = (0, 0, 0 if k == 2 else 9, 9 if k >= 4 else 5, 2, 7)[t]
    price = (0, 0, 1500, 1250, 3500, 3500, 600, 200, 600, 600, 2000, 750, 0)[op]
    charges = [34 if q else 26]
    if not fault:
        charges.append(price)
    bad = t == 1 and 6 <= op <= 10
    if bad and not q:
        fault = 5
    charges.append(50 if fault else 5)
    used = 0
    for c in charges:
        used += c
        if used > g:
            return 14, used, [used]
    if fault:
        return fault, used, [0]
    if k < 6:
        kind = k - 1 if k in (2, 3) and t != 1 else 0
        flag = 1 if t == 1 else 2
    else:
        kind = (
            0
            if bad
            else 7
            if (op == 11 and t == 1) or t == 2
            else (6, 0, 5, 3, 4, 5, 8)[op - 6]
        )
        flag = 0 if not q else 1 if bad else 2
    return 0, used, [kind, flag]


def observation(row, status, gas, values):
    if (status, gas, values) != expected(row):
        raise ValueError(("signature API", row, status, gas, values, expected(row)))
    if status:
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    kind, flag = values
    out = []
    if kind in (1, 2):
        out = ["4", *map(str, OUT[kind - 1])]
    elif 3 <= kind <= 6:
        out = [str(POINTS[kind - 3])]
    elif kind == 7:
        out = ["0"]
    elif kind == 8:
        out = [str(ORDER)]
    if flag:
        out.append(str(1 - flag))
    return 0, gas, True, out


def public_ops(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=unique(),
        count=5248,
        model=model,
        observation=observation,
        request=request,
        oracle_name="PublicOps",
        name="public operations",
        plural="public operations rows",
    )
