import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2033,k,t,n,r,bit,b,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "dictionary input")
    if k > 7 || t > 3 || n > 1023 || r > 4 || bit > 1 || b > 2 || g > 200 ||
        (k ≠ 0 && b ≠ 0) then
      throw (IO.userError "dictionary bounds")
    let (code,gas,stack) := Machine.DictWire.run k t n r bit b g
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
