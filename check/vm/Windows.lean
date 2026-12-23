import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key, 2004, k, budget, tag, bits, refs, a, b, c, d] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "slice window input")
    let (code,gas,stack) := Capacity.run budget (Windows.step k tag bits refs a b c d)
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
