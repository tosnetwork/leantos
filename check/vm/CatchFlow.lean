import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2026,k,n,m,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "TRY input")
    if k > 256 || n > 17 || m > 8 || g > 1000 then
      throw (IO.userError "TRY bounds")
    let (code,gas,stack) := Machine.CatchFlow.run k n m g
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
