import Machine
open Machine.Flow

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (index::g::code) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "return syntax")
    if g > 800 || code.length > 16 || !code.all (· ≤ 255) then
      throw (IO.userError "return domain")
    let some (fs,z) := (parse 2 code).orElse fun _ =>
      (parse 1 code).orElse fun _ => parse 0 code
      | throw (IO.userError "return decode")
    unless code == wire fs z do throw (IO.userError "return encoding")
    let trace := build fs z
    unless trace == attach fs.length (join (leaf z) (later (resume fs))) do
      throw (IO.userError "return frame order")

    let budgets := if g = 800 then Machine.Digests.witnesses (meter trace) else [g]
    let rows := budgets.flatMap fun b =>
      let (status,used,out) := execute trace b
      [b,status,used,out.length] ++ out
    IO.println (String.intercalate " " ((index::trace.loads.length::(trace.loads ++ rows)).map toString))
