import Cells
open Cells

def readMixed (raw : List Nat) : IO (List Nat × List Record) := do
  let flags := raw[4]!
  let mode := if flags.testBit 5 then Frames.Kind.cache else .basic (flags.testBit 7)
  let some (rs,cs) := Frames.read mode (flags.testBit 6) (flags%8) raw[5]! raw
    | throw (IO.userError "mixed frame")
  unless cs.length ≤ 5 && rs == [0] && Mixed.links cs do
    throw (IO.userError "mixed domain")
  return (rs,cs)

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (a::b::rest) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "mixed triple")
    let (rs,cs) ← readMixed (rest.take a)
    let (ss,ds) ← readMixed ((rest.drop a).take b)
    let (ts,es) ← readMixed (rest.drop (a+b))
    unless Mixed.compatible cs ds rs ss && Mixed.compatible ds es ss ts &&
        Mixed.compatible es cs ts rs do throw (IO.userError "mixed agreement")
    -- The two lists still have equal expanded roots, but the unused
    -- trailing library has a malformed tag and no matching row.
    let dead := es ++ [⟨true,false,[0],[]⟩]
    unless Forest.roots dead ts == Forest.roots es ts &&
        !Mixed.compatible es dead ts ts && !Mixed.compatible dead es ts ts do
      throw (IO.userError "unmatched row")
    if Mixed.compatible cs ds rs [1] then throw (IO.userError "changed root")
    IO.println "checked"
