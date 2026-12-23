import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [index,2045,m,j,k,t,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "checkpoint input")
    if m ≥ 4 || j ≥ 2 || k ≥ 4 || t ≥ 2 || g > 400 then
      throw (IO.userError "checkpoint bounds")
    let (code,used,values) := Machine.Checkpoint.run m j k t g
    IO.println (String.intercalate " " ((index::code::used::values).map toString))
