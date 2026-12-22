import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key, 2003, k, budget, tag, bits, refs, x, y] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "slice capacity input")
    let (code,gas,stack) := Capacity.run budget (Capacity.step k tag bits refs x y)
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
