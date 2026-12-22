"""Construct Lean and AnTT equality obligations from common natural terms."""

import json
import re
import subprocess

from bridge import ANTT, LIB
from compare import ROOT, run

# Positional arguments follow the actual Rattle declarations. A choice compares
# naturals by strict order. The two kernels use different conditional syntax.
rate = "((bit * bits) + (cell * cells))"


def up(x):
    return f"(({x} + 65535) / 65536)"


cap = "18446744073709551616"
# name: parameters, shared term, Lean target, AnTT target, proof
TERMS = {
    "ceil": ("x", up("x"), "shiftUp x", "up x", "rfl"),
    "weighted": (
        "bit cell bits cells",
        rate,
        "bit * bits + cell * cells",
        "bit * bits + cell * cells",
        "rfl",
    ),
    "first": (
        "fee fraction",
        "((fee * fraction) / 65536)",
        "MsgPrices.first ⟨0,0,0,fraction⟩ fee",
        "fee * fraction / 65536",
        "rfl",
    ),
    "narrow": ("x", ("x", cap, "x", cap), "min x (2^64)", "cap x", "split <;> omega"),
    "forward": (
        "lump bit cell cells bits",
        f"(lump + {up(rate)})",
        "MsgPrices.forward ⟨lump,bit,cell,0⟩ ⟨cells,bits⟩",
        "forward lump bit cell cells bits",
        "rfl",
    ),
    "gas": (
        "limit flat price used",
        ("limit", "used", f"(flat + {up('(price * (used - limit))')})", "flat"),
        "GasPrices.fee ⟨limit,flat,price⟩ used",
        "gas limit flat price used",
        "simp only [GasPrices.fee]; split <;> split <;> first | rfl | omega",
    ),
    "rent": (
        "bit cell cells bits seconds owed",
        f"({up(f'({rate} * seconds)')} + owed)",
        "RentPrices.due ⟨bit,cell⟩ ⟨cells,bits⟩ seconds owed",
        "due bit cell cells bits seconds owed",
        "rfl",
    ),
}


def programs(mutant):
    lean = ["import Transfer.Rules", "open Transfer", "namespace FeeMap"]
    antt = [
        (ROOT / "fees/specs/Lib.antt")
        .read_text()
        .replace("from std.Path use ◌≡◌", "from std.Path use ◌≡◌, refl")
    ]
    impl = (ROOT / "fees/src/lib.rt").read_text()
    if re.findall(r"^pub fn (\w+)", impl, re.MULTILINE) != list(TERMS):
        raise ValueError("fee function inventory")
    for name, (params, term, target, contract, proof) in TERMS.items():
        decl = impl.split("pub fn " + name + "(", 1)[1].split("\n{", 1)[0]
        args = re.findall(r"(\w+): u\d+", decl)
        rhs = contract if name in ("weighted", "first") else "specs." + contract
        clauses = re.findall(
            r"^    ensures \w+ \{ result ≡ (.+) \}$", decl, re.MULTILINE
        )
        if args != params.split() or clauses != [rhs]:
            raise ValueError(decl)
        if isinstance(term, tuple):
            a, b, x, y = term
            le = f"(if {a} < {b} then {x} else {y})"
            ant = f"cond (ltb {a} {b}) {x} {y}"
        else:
            le = ant = term
        if mutant and name == "forward":
            le = le.replace("65535", "65534")
            ant = ant.replace("65535", "65534")
        lean.extend(
            [
                f"theorem map_{name} ({params} : Nat) : {target} = {le} := by {proof}",
                f"#print axioms map_{name}",
            ]
        )
        antt.extend(
            [
                f"pub map_{name} : ({params} : ℕ) → {contract} ≡ {ant}",
                f"map_{name} {params} = refl",
            ]
        )
    return "\n".join(lean + ["end FeeMap", ""]), "\n\n".join(antt) + "\n"


def check(d):
    src = d / "src"
    src.mkdir()
    (d / "antt-project.json").write_text(
        json.dumps(
            {
                "name": "fee_map",
                "mounts": {"std": str(LIB), "native": str(LIB / "native")},
                "native-extensions": ["nat"],
            }
        )
    )
    lc = ["lean", "-DwarningAsError=true", "FeeMap.lean"]
    ac = [ANTT, "check", "--no-cache", "src"]
    for mutant in (False, True, False):
        lean, antt = programs(mutant)
        (d / "FeeMap.lean").write_text(lean)
        (src / "Lib.antt").write_text(antt)
        if mutant:
            for cmd, needle in [(lc, "rfl"), (ac, "TypeMismatch: in `map_forward`")]:
                result = subprocess.run(
                    cmd, check=False, cwd=d, capture_output=True, text=True
                )
                out = result.stdout + result.stderr
                if result.returncode != 1 or needle not in out or "65534" not in out:
                    raise ValueError(out)
        else:
            log = run(d, *lc)
            if log.count(b"'FeeMap.map_") != 7 or b"sorryAx" in log:
                raise ValueError(log)
            print(log.decode(), end="")
            log = subprocess.check_output(ac, cwd=d, stderr=subprocess.STDOUT)
            if b"17 declaration(s) admitted, 0 rejected, 0 with holes" not in log:
                raise ValueError(log)
    print("PASS seven fee terms, both rounding mutants rejected and restored")
