import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [index,2048,a,b,k,m,n,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "repeat pair input")
    if a > 1 || b > 1 || k > 3 || m > 10 || n > 2147483647 || g > 4096 then
      throw (IO.userError "repeat pair bounds")
    let (code,used,values) := Machine.RepeatPair.run a b k m n g
    IO.println (String.intercalate " " ((index::code::used::values).map toString))
