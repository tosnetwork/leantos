import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (key :: 2006 :: k :: budget :: tag :: top :: refs :: n :: bits) :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "slice read input")
    if n != bits.length then throw (IO.userError "slice length")
    let out := Reads.step k tag top refs bits
    let (code,gas,_) := Literal.run (if k = 0xd4 then 18 else 26) budget (out.1, none)
    let stack := if code = 0 then out.2 else if code = 14 then [Int.ofNat gas] else [0]
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
