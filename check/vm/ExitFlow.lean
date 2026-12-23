import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2023,g,k,a,m,i] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "exit flow input")
    if k > 15 || a > 1 || m > 6 || i > 16383 || g > 1000 then
      throw (IO.userError "exit flow bounds")
    let (code,gas,values) := Machine.ExitFlow.run g k a m i
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ values.map toString))
