import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2020,g,k,x,f,n] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "throw flow input")
    if k > 14 || x > 65538 || f > 65539 || n > 2 then
      throw (IO.userError "throw flow bounds")
    let (code,gas,values) := Machine.ThrowFlow.run g k x f n
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ values.map toString))
