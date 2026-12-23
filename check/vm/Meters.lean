import Machine

open Machine.Digests

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (i::args) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "meter input")
    let p : Profile ← match args with
      | [2041,k,s,x,t] => pure (.digest k s x t)
      | [2042,k,t] => pure (.signature k t)
      | [2043,k,t] => pure (.pairing k t)
      | [2044,k,t] => pure (.extension k t)
      | _ => throw (IO.userError "meter shape")
    let ns := candidates p
    let fees := (plan p).fees
    unless regular p && ns.all (fun n => domain p n && n ≤ cap p) do
      throw (IO.userError "meter budget")
    IO.println (String.intercalate " " ((i::fees.length::(fees++ns)).map toString))
