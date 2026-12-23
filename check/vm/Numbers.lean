import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (key :: 2008 :: k :: budget :: tag :: refs :: t :: n :: bits) :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "slice integer input")
    if bits.length != n || bits.any (· > 1) then throw (IO.userError "integer bits")
    let out := Numbers.step k tag refs t bits
    let cost := if 8 ≤ k ∧ k < 16 then 34 else 26
    let (code,gas,_) := Literal.run cost budget (out.1, none)
    let stack := if code = 0 then out.2 else if code = 14 then [Int.ofNat gas] else [0]
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
