import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [index,2038,k,i,n,x,t,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "dictionary prefix input")
    if k > 11 || n > 2 || x > 6 || t > 5 || g > 2400 ||
       (if k ≥ 10 then i ≥ 3 || x ≥ 2 else i != 0) ||
       (k < 4 && x ≥ 2 && !(n > 0 && (x == 2 || x == 4))) ||
       (if k == 8 then n != 1 || x != 0 || (t != 0 && t < 4)
        else if k == 9 then n == 0 || t == 3 else t > 3) then
      throw (IO.userError "dictionary prefix bounds")
    let (code,used,values) := Machine.DictPrefix.run k n x t g
    IO.println (String.intercalate " " ((index::code::used::values).map toString))
