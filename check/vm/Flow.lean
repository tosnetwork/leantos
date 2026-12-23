import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (key :: 2017 :: budget :: k :: count :: n :: args) :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "flow input")
    if k > 15 || count > Flow.conts k || n > 4 || args.length != n || args.any (· > 6) then
      throw (IO.userError "flow bounds")
    let (code,gas,values) := Flow.run budget k count args
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ values.map toString))
