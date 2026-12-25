import Cells

open Cells

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (mode::xs) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "block fields")
    unless mode < 2 && xs.all (· < 256) do throw (IO.userError "octets")
    let some (cap,bs) := Wide.consume 4 xs | throw (IO.userError "block limit")
    unless cap ≤ 65536 do throw (IO.userError "block budget")
    let out := match LZ.decode cap bs with
      | some body =>
        if (LZ.receive (mode::xs)).isSome then 1::body else [0]
      | none => [0]
    IO.println (String.intercalate " " (out.map toString))
