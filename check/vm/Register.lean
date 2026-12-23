import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2022,g,k,i,x,m] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "register input")
    if k > 13 || i > 17 || x > 255 || m > 4 || g > 1000 then
      throw (IO.userError "register bounds")
    let (code,gas,values) := Machine.Register.run g k i x m
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ values.map toString))
