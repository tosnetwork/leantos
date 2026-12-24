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
    let mut status := ""
    for raw in [left,right] do
      if raw.length > 1024 || raw.any (· > 255) then throw (IO.userError "layout limits")
      let some w := raw[4]? | throw (IO.userError "missing width")
      let some z := raw[5]? | throw (IO.userError "missing offset width")
      unless 0 < w && w ≤ 4 && 0 < z && z ≤ 8 do throw (IO.userError "plain widths")
      let decoded := Cells.Wide.unpack raw
      unless decoded = Cells.Frame.parse false false w z raw do
        throw (IO.userError "plain readers disagree")
      match decoded with
      | none => status := status ++ "-"
      | some (roots,cs) =>
        unless Cells.Wide.pack w z roots cs = raw do throw (IO.userError "plain repack")
        status := status ++ "+"
    IO.println (status ++ (if Cells.Reindex.accepts left right then "1" else "0"))
