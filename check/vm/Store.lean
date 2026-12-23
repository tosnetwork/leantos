import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2012,k,budget,tag,n,r,x,y] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "store input")
    if n > 1023 || r > 4 || tag > 6 || x > 1023 || y > 4 then throw (IO.userError "store bounds")
    let (code,gas,stack) := Store.run k budget tag n r x y
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
