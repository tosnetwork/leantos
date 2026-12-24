import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [index,2044,k,t,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "extension input")
    if k ≥ 7 || t ≥ 3 || g > 100000 || !Machine.VMExtensions.admissible k t g then
      throw (IO.userError "extension bounds")
    let (code,used,values) := Machine.VMExtensions.run k t g
    IO.println (String.intercalate " " ((index::code::used::values).map toString))
