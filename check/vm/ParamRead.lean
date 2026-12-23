import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2030,k,s,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "parameter read input")
    if k > 288 || s > 8 || (k < 273 && s > 5) || g > 300 then
      throw (IO.userError "parameter read bounds")
    let (code,gas,stack) := Machine.ParamRead.run k s g
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
