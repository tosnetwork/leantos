import Cells
open Cells Reached

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (n::r::xs) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "reach fields")
    let rs := xs.take r
    unless 0 < n && 0 < r && r ≤ xs.length && rs.all (· < n) do
      throw (IO.userError "reach roots")
    let mut cs := []
    let mut rest := xs.drop r
    for i in [:n] do
      let k::tail := rest | throw (IO.userError "reach arity")
      let refs := tail.take k
      unless k ≤ 4 && k ≤ tail.length && refs.all (fun j => i < j && j < n) do
        throw (IO.userError "reach links")
      cs := (⟨false,false,[],refs⟩ : Record)::cs
      rest := tail.drop k
    unless rest.isEmpty do throw (IO.userError "reach trailing")
    let rows := cs.reverse
    let bad := first 0 (put (fun _ => 0) rs) rows
    unless bad.isNone == walk rows rs do throw (IO.userError "reach verdict")
    IO.println (bad.getD n)
