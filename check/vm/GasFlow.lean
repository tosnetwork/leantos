import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2029,k,x,p,t,g,m] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "gas flow input")
    if k > 3 || x > 304 || p > 3 || t > 4 || g > m || m > 300 then
      throw (IO.userError "gas flow bounds")
    let (code,gas,stack) := Machine.GasFlow.run k x p t g m
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
