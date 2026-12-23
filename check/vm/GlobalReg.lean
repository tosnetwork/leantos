import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2031,k,i,n,s,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "global register input")
    if k > 3 || i > 254 || n > 255 || s > 6 || g > 1000 then
      throw (IO.userError "global register bounds")
    let (code,gas,stack) := Machine.GlobalReg.run k i n s g
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
