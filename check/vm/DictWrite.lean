import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [index,2037,k,i,n,x,t,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "dictionary write input")
    let width := if k < 6 then 6 else 3
    if k > 12 || i ≥ width || n > 2 || (x != 42 && x != 170) || (t > 4 && !(t == 5 && k == 12)) || g > 2400 then
      throw (IO.userError "dictionary write bounds")
    let (code,used,values) := Machine.DictWrite.run k i n x t g
    IO.println (String.intercalate " " ((index::code::used::values).map toString))
