"""Public interoperability vectors for PQ verification and Poseidon2.

Only the terminal tariff and the instruction fetch are observed for complete
inputs. No partial tariff claims are made about the individual cell reads.
"""

import base64
import functools
import hashlib
import json
import os
import subprocess

from cells.cases import bag
from round2 import TOS
from slice_replay import replay

SOURCES = (
    ("pq-v16-parity", 0, 3),
    ("pq-falcon512-parity", 0, 8),
    ("pq-suite-parity", 0, 1),
    ("rtos-lms-fee", 0, 9),
    ("rtos-poseidon2", 1764, 1778),
    ("rtos-poseidon2", 1812, 1813),
    ("rtos-poseidon2", 2003, 2014),
)


@functools.cache
def inputs(family):
    def load(suffix):
        return subprocess.check_output(
            [
                "git",
                "-C",
                os.environ["FEE_TOS"],
                "show",
                f"{TOS}:test/conformance/vectors/vm/fixtures/{family}.{suffix}",
            ]
        )

    blobs = json.loads(load("blobs.json"))

    def resolve(o):
        return blobs[o["blob"]] if o.keys() == {"blob"} else o

    return [
        json.loads(row, object_hook=resolve)["context"]
        for row in load("jsonl").splitlines()
    ]


def request(row, version):
    k, t, g = row
    opcode = bytes([249, 49 + k // 4, k % 4])
    code = base64.b64encode(bag([bytes([0, 6]) + opcode])).decode()
    stack = []
    if t < 2:
        family, *ids = SOURCES[k]
        ctx = inputs(family)[ids[t]]
        stack = ctx["stack"]
        if (
            ctx["code"] != code
            or hashlib.sha256(json.dumps(stack, sort_keys=True).encode()).hexdigest()
            != PINS[2 * k + t]
        ):
            raise ValueError(("public vector", k, t))
    return (
        json.dumps(
            {
                "code": code,
                "global_version": version,
                "stack": stack,
                "gas": {"max": 100000, "limit": g},
            }
        )
        + "\n"
    )


def unique():
    return [(k, t, g) for k in range(7) for t in range(3) for g in budgets(k, t)]


def budgets(k, t):
    if t == 2:
        return [0, 33, 34, 83, 84, 100000]
    done = (
        (3339, 9139),
        (23102, 23199),
        (3339, 3339),
        (6140, 6140),
        (2839, 2839),
        (2839, 2839),
        (3739, 3739),
    )[k][t]
    return [0, 33, done - 5, done - 1, done, 100000]


def model(index, row):
    return " ".join(map(str, [index, 2044, *row])) + "\n"


def expected(row):
    k, t, g = row
    if g < 34:
        return 14, 34, [34]
    if t < 2 and g < budgets(k, t)[2]:
        raise ValueError("partial body tariff")
    used = budgets(k, t)[4]
    if g < used:
        return 14, used, [used]
    if t == 2:
        return 2, 84, [0]
    return 0, used, [1 - t if k < 4 else 2 + (k - 4) * 2 + t, 8 if k == 4 else 1]


def observation(row, status, gas, values):
    if (status, gas, values) != expected(row):
        raise ValueError(("extension API", row, status, gas, values, expected(row)))
    if status:
        return -14 if status == 14 else status, gas, False, list(map(str, values))
    stack = OUTPUTS[values[0]]
    if len(stack) != values[1]:
        raise ValueError("extension output width")
    return 0, gas, True, stack


def extension_calls(d, binary, native):
    replay(
        d,
        binary,
        native,
        cases=unique(),
        count=126,
        model=model,
        observation=observation,
        request=request,
        oracle_name="VMExtensions",
        name="extension API",
        plural="extension API rows",
    )


PINS = [
    "ad84b3d6bb68026115ad0d0cdbe5e68fbfbfe43457d2ea72b1585fab0f7ea31c",
    "303df38d07e617dd1a3cf723d2eaa3f4795ce73a3e50890dcdcd4e9384efcd54",
    "51f9acbe1c53442cc157f38627819650ab2dd05fdc7153528f7a5b69c2bd3280",
    "606ddfb4ce8d4bb8f80b2cec76b109d2ae2229e5c486a9bf917ed6add22cd15f",
    "427e494b6785bfb9142b5ef364fb12a2fcdc8a3f5d06760d73913b3a7a174a6d",
    "75d3c331166934b1dd4466c535621509b774e1e4238289e1c9ae588907ae91ce",
    "7ea2c602b071f00fdec0d428e7935d8caa0fdea114937a7e6f0af1adf58ea4c8",
    "8be8e6eb57ad1183174501ee06f436970366ecae47c90faac5dbc6439be1d17a",
    "bb978c66929f245f70081381bd8893fee001bd677c979f9559a98b140f7b91d2",
    "0db1e3328135bee662baae53aff564d500d31cbfd3480dcb6433a17231ae43d8",
    "7ad2f0a3dc1da49a74633a9f7900432e5b12ec7705911bc9b33e7ad76139360f",
    "8d8ced51720ec71d5ab63ded9f50b1d1f1e26b0c64d1480645fc86ddd3a5f7c9",
    "b209a3cc64969bf3067bce76fb3b70eca1eeab7e8f0549d75d25dd5efa0f61ed",
    "3f7dbb409d36896b4dc55c918a87a17aedda6e43b9926cd92dfb3cf3809e6781",
]
OUTPUTS = [
    ["0"],
    ["-1"],
    [
        "45023576091328930800798472733118116775397224859590160517291143669552562830660",
        "23440990877543270467889245981909238918797393890596681905773899867045702389585",
        "4253772904182762458846944718801225675217997117576903101220328402884827340195",
        "18785979536072156189661134564269179724487600154606720590929686423104929946685",
        "13585808216633178065246031152750530659238187730277389096501483116290828311109",
        "49440349395358120058298788034860058979842571536605159980229696481333058913682",
        "28875863919461740205785716118566321556317398482656623216017887749633053082913",
        "22506582438218737418455347866460246044145728256488319668840350925811225860680",
    ],
    [
        "39092721469968593971860760753430516102109443414005007405751698247932088890172",
        "27922314191185947769934651002125953069967772234141005513537301624552258791966",
        "27500985694622615456622263525658439619840784961333807997257156806025964835239",
        "32637069916748455363753851442127338140808894853269778901994027240973960262915",
        "13137169938406985958165577993334465106201706562850769363033581131806221599648",
        "29107610273609377441702703560927290438122990767945745762170366386400061243608",
        "20462555718657412683806439277694889418511653750751317472305706821817617550545",
        "25412402907751524509016660789832195520986802962988502665732401956536327064349",
    ],
    ["30862573393423953902879421730138580207371045405423151712996303375772615898720"],
    ["28308328384317043857678675119204446165884667039653589523675161565481266315494"],
    ["10372171300171507252767985214733950399151898031009273240285544999646587141353"],
    ["39231913396649301325127447011550199070590478070252514639459020514337490036425"],
]
