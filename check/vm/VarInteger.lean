import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (key :: 2024 :: k :: budget :: tag :: n :: refs :: data) :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "variable integer input")
    let store := k%4 ≥ 2
    if k ≥ 8 || budget > 1000 || n > 1023 || refs > 4 || tag > (if store then 5 else 2) then
      throw (IO.userError "variable integer bounds")
    if store then
      if data.length != 33 || data.any (· > 255) ||
          !(data.getLast? == some 0 || data.getLast? == some 255) then
        throw (IO.userError "signed word")
    else if data.length != n || data.any (· > 1) then
      throw (IO.userError "slice bits")
    let raw := if store then data.foldr (fun b z => b + 256*z) 0 else 0
    let x := Int.ofNat raw - (if raw ≥ 2^263 then 256^33 else 0)
    let (code,gas,stack) := VarInteger.run k budget tag n refs x data
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
