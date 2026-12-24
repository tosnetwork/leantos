import Cells
open Cells

-- Exercise the plain frame reader and distinguish disagreement from rejection.
def admitted (b : Nat) (raw : List Nat) : IO Bool := do
  if raw.length > 8192 || raw.any (· > 255) then throw (IO.userError "graph size")
  let some (rs,cs) := Wide.unpack raw | throw (IO.userError "wire control")
  let some ok := Graph.judge rs cs b | throw (IO.userError "graph disagreement")
  let expected := if ok then some (rs,cs) else none
  unless Graph.read b raw = expected do throw (IO.userError "graph reader")
  return ok

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (b::fields) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "graph pair")
    let left := fields.takeWhile (· != 256)
    let right := fields.drop (left.length+1)
    let src ← admitted b left
    let dst ← admitted b right
    let valid := Reindex.accepts left right
    if valid && src && !dst then throw (IO.userError "graph transfer")
    IO.println s!"{valid.toNat}{src.toNat}{dst.toNat}"
