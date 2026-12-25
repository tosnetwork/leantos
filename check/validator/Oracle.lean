import Rules

open LEANTOS

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some ns := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "invalid decimal")
    match ns with
    | [k, 1, slot, a, f, o, e, m] => IO.println s!"{k} {parent slot a f o e m}"
    | [k, 2, p, e] => IO.println s!"{k} {step p e}"
    | [k, 3, fault] =>
      -- Observe intent write failure, signing failure, signed write failure or success.
      let attempted := step (step (step 0 0) 1) 2
      let confirmed := step (step (step attempted 3) 4) 5
      let flags := if fault = 1 then 0 else if fault ≠ 0 then 1 else
        if step confirmed 6 = 6 then 3 else 1
      IO.println s!"{k} {flags}"
    | _ => throw (IO.userError "unexpected row")
