import Contract
open Simplex

def main (args : List String) : IO Unit := do
  for input in args do
    let some t := input.toNat? | throw (IO.userError "invalid weight")
    if t ≥ 2^64 then throw (IO.userError "outside UInt64")
    IO.println s!"{t} {threshold t}"
