import Rules

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (key :: n :: total :: xs) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "invalid row")
    if n = 0 then
      let [f,d] := xs | throw (IO.userError "invalid bounds")
      IO.println s!"{key} {Certificates.bounds total f d}"
    else
      let ws := xs.take n
      let m :: ids := xs.drop n | throw (IO.userError "missing count")
      unless ids.length = m do throw (IO.userError "wrong length")
      let c : Simplex.Committee := ⟨ws.length,fun i => ws[i]⟩
      IO.println s!"{key} {Certificates.check c total ids}"
