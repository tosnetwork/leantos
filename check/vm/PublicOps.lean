import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [index,2042,k,t,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "public operation input")
    if k ≥ 18 || t ≥ 6 || g > 4000 || (k == 12 && t != 0) ||
       (if k < 6 then k == 3 && t == 2 else t == 3 || (t == 2 && k != 10 && k != 16)) then
      throw (IO.userError "public operation bounds")
    let (code,used,values) := Machine.PublicOps.run k t g
    IO.println (String.intercalate " " ((index::code::used::values).map toString))
