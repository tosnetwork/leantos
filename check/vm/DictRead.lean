import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [index,2036,k,i,n,x,t,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "dictionary read input")
    let width := [6,3,6,3,12,6,6,6,6,4,4][k]?.getD 0
    if i ≥ width || n > 2 || x > 255 || t > 4 || g > 1400 then
      throw (IO.userError "dictionary read bounds")
    let (code,used,values) := Machine.DictRead.run k i n x t g
    IO.println (String.intercalate " " ((index::code::used::values).map toString))
