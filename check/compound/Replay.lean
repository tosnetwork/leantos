import Mutable
open Compound

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some [k,index,n,arg,0,0,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "bad schema")
    let op := index-512
    if index < 512 || n > 256 || g ≥ 2^32 || 1000*k+271 ≥ 2^64 || !accepts op arg then
      throw (IO.userError "unassigned or out of range")
    let expected := Machine.compound op arg n g
    if driver op arg n g != expected then throw (IO.userError "driver projection")
    let actual := Mutable.receipt op arg n g
    if actual != expected then throw (IO.userError "mutable stack projection")
    for (key,value) in wire k actual do
      IO.println s!"{key} {value}"
