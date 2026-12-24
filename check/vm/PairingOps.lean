import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [index,2043,k,t,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "BLS input")
    if k ≥ 24 || t ≥ 4 || g > 100000 || ((k == 9 || k == 18 || k == 23) && t != 0) ||
       ((k == 6 || k == 10 || k == 15 || k == 19) && t == 1) then
      throw (IO.userError "BLS bounds")
    let (code,used,values) := Machine.PairingOps.run k t g
    IO.println (String.intercalate " " ((index::code::used::values).map toString))
