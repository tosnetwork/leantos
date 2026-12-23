import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2007,k,budget,tag,n,refs,arg] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "slice load input")
    let dyn := decide (k < 0x1c)
    let mode := if k = 0xd6 then 0 else k % 4
    let out := Loads.step dyn (mode % 2 == 1) (decide (mode ≥ 2)) tag n refs arg
    let cost := if k = 0xd6 ∨ dyn then 26 else 34
    let (code,gas,_) := Literal.run cost budget (out.1, none)
    let stack := if code = 0 then out.2 else if code = 14 then [Int.ofNat gas] else [0]
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
