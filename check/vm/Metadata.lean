import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (key :: 2009 :: k :: budget :: tag :: t :: mask :: refs :: rest) :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "cell metadata input")
    let count :: slots := rest.drop refs | throw (IO.userError "slot count")
    if mask ≥ 8 || refs > 4 || count != Metadata.rank mask 3 + 1 || slots.length != 33*count then
      throw (IO.userError "metadata shape")
    let out := Metadata.step k tag t mask (rest.take refs) slots
    let (code,gas,_) := Literal.run 26 budget (out.1, none)
    let stack := if code = 0 then out.2 else if code = 14 then [gas] else [0]
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
