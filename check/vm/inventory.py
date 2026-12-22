"""Render the exact CP0 intervals with the current body-proof status."""

from pathlib import Path

base = Path(__file__).parent
rows = [s.split() for s in (base / "ranges.tsv").read_text().splitlines()]
for i, (start, assigned, bits, version) in enumerate(rows):
    end = rows[i + 1][0] if i + 1 < len(rows) else "1000000"
    status = {"a00000": "ADD u16", "a80000": "MUL u16"}.get(start, "open")
    if assigned == "0":
        status = "unassigned"
    print(start, end, version, bits, "dispatch", status, sep="\t")
