import Cells
open Cells

def modeOf (xs : List Nat) :=
  let flags := xs[4]?.getD 0
  let k := if flags % 64 ≥ 32 then Frames.Kind.cache else .basic (decide (flags ≥ 128))
  (k,decide (flags%128 ≥ 64),flags%8,xs[5]?.getD 0)

def retry (raw : List Nat) :=
  let (k,crc,w,z) := modeOf raw
  Dense.step k crc w z raw

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some raw := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "input")
    let (k,crc,w,z) := modeOf raw
    let some (rs,cs) := Frames.read k crc w z raw | throw (IO.userError "structural")
    unless Reindex.plain cs && Graph.rooted rs cs && Graph.judge rs cs 1024 == some true do
      throw (IO.userError "graph")
    let some normal := Dense.replay k crc w z raw k crc | throw (IO.userError "encode")
    unless (retry raw) == (if Minimum.header raw then some normal else none) do
      throw (IO.userError "guard")
    let again := retry normal
    unless Predict.after cs rs == again.isSome do throw (IO.userError "prediction")
    if again.isSome && again != some normal then throw (IO.userError "unstable")
    IO.println (String.intercalate " " (([ (Minimum.header raw).toNat, again.isSome.toNat ]
      ++ normal).map toString))
