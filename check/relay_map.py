"""Render the extension pair contracts with the shared decision parser."""

import hashlib
import json
import subprocess

from bridge import ANTT, LIB
from compare import ROOT
from decision_map import render_maps

FACTS = ["arity", "width", "immediate", "price", "phase", "advance", "finish"]
TERMS = [
    "arity",
    "width",
    "packed",
    "price",
    "advance",
    "marker",
    "charge",
    "status",
    "steps",
]
PINS = {
    "relay_replay/src/main.rt": "e892e33bb7817255ef92e2b208aac15c7bfcf33de3bad52af544cfbd71750d0b",
    "relay/src/lib.rt": "4aefca92b12e4ab42d9241f30921fa5b1ff0255c8b10a1dd0665b850eda0e55b",
    "relay/specs/Lib.antt": "b66d94605b671d5fe06a46b93e2ae6ba3a0df012453bb2cd38eb22afe10e62b9",
}


def programs():
    for path, pin in PINS.items():
        if hashlib.sha256((ROOT / path).read_bytes()).hexdigest() != pin:
            raise ValueError(f"review extension pairs source {path}")
    spec = (ROOT / "relay/specs/Lib.antt").read_text()
    return render_maps("relay", spec, spec, TERMS)


def check_antt(folder, text):
    src = folder / "src"
    src.mkdir()
    (folder / "antt-project.json").write_text(
        json.dumps(
            {
                "name": "relay",
                "mounts": {"std": str(LIB), "native": str(LIB / "native")},
                "native-extensions": ["nat"],
            }
        )
    )
    (src / "Lib.antt").write_text(text)
    p = subprocess.run(
        [ANTT, "check", "-j", "1", "--no-cache", "src"],
        cwd=folder,
        check=False,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=90,
    )
    if (
        p.returncode
        or "27 declaration(s) admitted, 0 rejected, 0 with holes" not in p.stdout
    ):
        raise ValueError(p.stdout[-1600:])
    print("PASS nine extension pair AnTT maps")
