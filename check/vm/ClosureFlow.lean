import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2027,k,p,r,m,n,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "closure input")
    if k > 7 || p > 260 || r > 260 || m > 2 || n > 257 || g > 2000 then
      throw (IO.userError "closure bounds")
    let (code,gas,stack) := Machine.ClosureFlow.run k p r m n g
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
