import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (key :: 2002 :: op :: budget :: l :: t :: refs :: n :: bits) :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "slice input")
    let m :: y := bits.drop n
      | throw (IO.userError "second slice")
    if y.length != m then throw (IO.userError "slice length")
    let (code,gas,value) := Literal.run 26 budget (Slices.step op l t refs (bits.take n) y)
    IO.println s!"{key} {code} {gas} {value.getD 0}"
