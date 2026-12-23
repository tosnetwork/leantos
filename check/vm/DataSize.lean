import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2028,k,t,s,w,d,x,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "data size input")
    if k > 3 || t > 4 || s > 8 || w > 1023 || d > 30 || x > 44 || g > 4096 then
      throw (IO.userError "data size bounds")
    let (code,gas,stack) := Machine.DataSize.run k t s w d x g
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
