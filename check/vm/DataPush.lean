import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (key :: 2016 :: budget :: refs :: n :: raw) :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "data push input")
    let k := raw[0]?.getD 0
    if n > 127 || refs > 4 || k < 136 || k > 159 || raw.length != n || raw.any (· > 255) then
      throw (IO.userError "data push bounds")
    let some (code,gas,values) := DataPush.run budget refs raw
      | throw (IO.userError "data push scope")
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ values.map toString))
