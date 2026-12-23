import Cells

-- The caller supplies a controlled set of small, unindexed BOCs.
def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some fields := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "layout pair")
    let left := fields.takeWhile (· != 256)
    let right := fields.drop (left.length+1)
    for raw in [left,right] do
      if raw.length > 1024 || raw.any (· > 255) then throw (IO.userError "layout limits")
    IO.println (if Cells.Reindex.accepts left right then "1" else "0")
