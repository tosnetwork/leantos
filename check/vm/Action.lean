import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [index,2039,k,m,x,t,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "action input")
    let width := [3,7,7,1,1,4,3][k]?.getD 0
    if k > 6 || x ≥ width || m > 2048 || t > 4 || g > 1200 ||
       (k == 3 && (m != 0 || t ≥ 3)) || (t == 4 && k != 2) then
      throw (IO.userError "action bounds")
    let (code,used,values) := Machine.Action.run k m x t g
    IO.println (String.intercalate " " ((index::code::used::values).map toString))
