import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2011,k,budget,tag,n,r,x,y] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "builder input")
    if n > 1023 || r > 4 || tag > 5 || x > 1027 || y > 11 then throw (IO.userError "builder bounds")
    let (code,gas,stack) := Builder.run k tag budget (Builder.step k tag n r x y)
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
