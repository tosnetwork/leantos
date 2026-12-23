import Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2025,op,tag,x,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "code page input")
    if op ≥ 512 || x > 65535 || g > 1000 ||
        (if op < 256 then tag != 0 && tag != 5 else if op == 496 then tag > 4 else tag != 0) then
      throw (IO.userError "code page bounds")
    let (code,gas,stack) := Machine.Page.run op tag x g
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
