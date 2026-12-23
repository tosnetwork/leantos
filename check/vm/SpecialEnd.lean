import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (key :: 2015 :: budget :: tag :: flag :: n :: r :: raw) :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "ENDXC input")
    let size := (n+7)/8
    if n > 1023 || r > 4 || tag > 4 || flag > 4 ||
        raw.length != size + 32*r || raw.any (· > 255) then
      throw (IO.userError "ENDXC bounds")
    let valid := SpecialEnd.validate n r (raw.take size) (raw.drop size)
    let (code,gas,value) := SpecialEnd.run budget tag flag valid
    IO.println s!"{key} {code} {gas} {value}"
