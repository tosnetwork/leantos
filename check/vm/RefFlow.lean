import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2018,g,k,sub,refs,cont,n,tag,m] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "reference flow input")
    if k > 13 || sub > 63 || (k < 12 && sub != 0) || refs > RefFlow.need k ||
        cont > (RefFlow.takes k).toNat || n > 2 || tag > 2 || m ≥ 2^32 then
      throw (IO.userError "reference flow bounds")
    let (code,gas,values) := RefFlow.run g k sub refs cont n tag m
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ values.map toString))
