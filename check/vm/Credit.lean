import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [index,2047,a,b,t,c,m] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "credit input")
    if a > 10003 || b > 10003 || t > 1 || c = 0 || c > m || m > 10000 then
      throw (IO.userError "credit bounds")
    let (code,used,values) := Machine.Credit.run a b t c m
    IO.println (String.intercalate " " ((index::code::used::values).map toString))
