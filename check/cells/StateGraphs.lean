import Cells
open Cells

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some raw := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "state bytes")
    unless raw.length ≥ 6 && raw.all (· < 256) do throw (IO.userError "state frame")
    let some (rs,cs) := Frames.read (.basic false) false raw[4]! raw[5]! raw
      | throw (IO.userError "state layout")
    unless rs == [0] && cs.length ≤ 288 && Graph.rooted rs cs && Reindex.plain cs do
      throw (IO.userError "state graph")
    unless (Import.post cs rs).2.Nodup do throw (IO.userError "expected interned records")
    let out := Index.encode cs rs (.basic false) false
    IO.println (String.intercalate " " (out.map toString))
