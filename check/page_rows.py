"""Generate the Lean lookup data from the checked CP0 interval starts."""

import re


def render(text):
    rows = text.splitlines()
    if len(rows) != 756 or not all(
        re.fullmatch(r"[0-9a-f]{6}\t[01]\t[0-9]{1,2}\t[0-9]{1,2}", row) for row in rows
    ):
        raise ValueError("CP0 row format")
    starts = [int(row[:6], 16) for row in rows]
    if starts[0] or starts != sorted(set(starts)):
        raise ValueError("CP0 coverage or order")
    entries = []
    for row, end in zip(rows, starts[1:] + [1 << 24], strict=True):
        s, a, b, v = row.split()
        if int(b) > 24:
            raise ValueError("CP0 width")
        assigned = "true" if a == "1" else "false"
        entries.append(f"⟨0x{s},0x{end:x},{assigned},{int(b)},{int(v)}⟩")

    # Keep individual declarations small enough for default elaboration limits.
    body = """namespace PrefixTable
structure Entry where
  start : Nat
  stop : Nat
  assigned : Bool
  bits : Nat
  since : Nat
  deriving DecidableEq, BEq, Repr

"""
    names = []
    for offset in range(0, len(entries), 32):
        name = f"block{len(names)}"
        names.append(name)
        body += f"def {name} : List Entry := [\n  "
        body += ",\n  ".join(entries[offset : offset + 32]) + "]\n"
    return (
        body + "def rows : List Entry := " + " ++ ".join(names) + "\nend PrefixTable\n"
    )
