import Machine
open Machine.Literal

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (k :: 2000 :: gas :: size :: op :: args) :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "literal input")
    if size ≠ args.length+1 || size > 34 || op < 112 || op > 133 || args.any (· > 255) then
      throw (IO.userError "literal profile")
    let (code,used,value) := run (base op args) gas (read op args)
    let result := value.map toString |>.getD "NaN"
    IO.println s!"{k} {code} {used} {result}"
