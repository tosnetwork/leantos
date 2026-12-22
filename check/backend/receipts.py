"""Check observable CLI behavior and bind an independently rebuilt artifact."""

import hashlib
import json
import subprocess
import sys
from pathlib import Path


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(data, wanted):
    if digest(data) != wanted:
        raise ValueError("receipt mismatch")


def main(out, default):
    rebuilt = out / "rechecked"
    inputs = sorted(
        set(range(256))
        | {
            (1 << power) + delta
            for power in range(8, 65)
            for delta in range(-3, 4)
            if (1 << power) + delta < 1 << 64
        }
    )
    expected = "".join(f"{n} {(2 * n + 2) // 3}\n" for n in inputs).encode()
    for program in (rebuilt, default):
        result = subprocess.run(
            [program, *map(str, inputs)], capture_output=True, check=True, timeout=60
        )
        if result.stdout != expected or result.stderr:
            raise ValueError(f"unexpected threshold output from {program}")
    files = {
        "reassembled": rebuilt,
        "bazel": default,
        "verdict": default.with_suffix(".verdict"),
        "claim": Path(__file__).with_name("driver.antt"),
        "listing": out / "work/final.listing",
        "inputs": out / "inputs",
        "tools": out / "tools",
        "comparison": out / "compare.log",
        "recheck": out / "recheck.log",
    }
    hashes = {name: digest(path.read_bytes()) for name, path in files.items()}
    if hashes["bazel"] != hashes["verdict"]:
        raise ValueError("Bazel verdict mismatch")
    for name in ("claim", "reassembled", "verdict"):
        data = files[name].read_bytes()
        try:
            require(data + b"!", hashes[name])
        except ValueError:
            print("EXPECTED REJECTION changed receipt", name)
        else:
            raise ValueError("accepted changed evidence")
        require(files[name].read_bytes(), hashes[name])
    report = {"sha256": hashes, "cases": len(inputs), "stdout": digest(expected)}
    with (out / "receipt.json").open("x") as f:
        json.dump(report, f, sort_keys=True, indent=2)
        f.write("\n")
    print(f"PASS both CLI outputs on {len(inputs)} inputs")


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
