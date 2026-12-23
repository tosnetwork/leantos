import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [index,2040,k,m,r,l,t,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "child VM input")
    if k > 1 || m ≥ 4096 || r > 5 || l > 300 || t > 6 || g > 600 ||
       (k == 0 && (t == 4 || t == 5)) then
      throw (IO.userError "child VM bounds")
    let (code,used,values) := Machine.Child.run k m r l t g
    IO.println (String.intercalate " " ((index::code::used::values).map toString))
