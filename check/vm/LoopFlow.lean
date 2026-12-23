import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2021,g,k,x,f,n] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "loop flow input")
    if k > 15 || x > 2 || f > (if k%8 < 2 then 39 else 32) || n > 1 || g > 4096 then
      throw (IO.userError "loop flow bounds")
    let (code,gas,values) := Machine.LoopFlow.run g k x f n
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ values.map toString))
