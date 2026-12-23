import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2019,g,k,p,r,c,n] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "argument flow input")
    if k > 9 || p > 259 || r > 258 || c > 2 || n > 255 then
      throw (IO.userError "argument flow bounds")
    let (code,gas,values) := Machine.ArgFlow.run g k p r c n
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ values.map toString))
