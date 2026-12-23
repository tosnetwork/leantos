import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (key :: 2005 :: k :: budget :: len :: tag :: top :: refs :: n :: bits) :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "prefix input")
    let m :: field := bits.drop n
      | throw (IO.userError "prefix field")
    if field.length != m then throw (IO.userError "prefix length")
    let imm := decide (k ≥ 2)
    let out := Begins.step imm (k % 2 == 1) len tag top refs (bits.take n) field
    let (code,gas,_) := Literal.run (if imm then 31 else 26) budget (out.1, none)
    let stack := if code = 0 then out.2 else if code = 14 then [Int.ofNat gas] else [0]
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
