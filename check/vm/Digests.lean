import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [index,2041,k,s,x,t,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "digest input")
    let width := [1,6,6,6,4,4,4,5,4,1][k]?.getD 0
    if k ≥ 10 || s ≥ 16 || t > 2 || g > 800 || x ≥ width ||
       (k != 9 && s != 0) || (t != 0 && (k == 0 || s != 0 || x != 0)) then
      throw (IO.userError "digest bounds")
    let (code,used,values) := Machine.Digests.run k s x t g
    IO.println (String.intercalate " " ((index::code::used::values).map toString))
