import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2010,k,budget,tag,bits,refs,special] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "cell load input")
    if bits > 1023 || refs > 4 || tag > 3 || special > 1 then throw (IO.userError "cell bounds")
    let out := OpenCell.step k tag bits refs (special == 1)
    let (code,gas,stack) := OpenCell.run (if k < 0xd0 then 26 else 18) budget out
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
