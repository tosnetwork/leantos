import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [index,2046,d,m,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "nested input")
    if d < 2 || d > 4 || m ≥ 2^(2*d+1) || g > 1000 then
      throw (IO.userError "nested bounds")
    let (code,used,values) := Machine.Nested.run d m g
    IO.println (String.intercalate " " ((index::code::used::values).map toString))
