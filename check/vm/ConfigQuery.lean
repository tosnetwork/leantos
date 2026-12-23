import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2035,k,p,a,x,mc,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "configuration input")
    if k > 12 || p > 4 || a > 5 || x > 65533 || mc > 1 || g > 250 ||
        (2 ≤ k && k ≤ 5 && a != 0) then
      throw (IO.userError "configuration bounds")
    let (status,used,values) := Machine.ConfigQuery.run k p a x (mc == 1) g
    IO.println (String.intercalate " " ((key::status::used::values).map toString))
