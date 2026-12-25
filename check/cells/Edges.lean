import Cells
open Cells.Delta

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (n::p::m::size::bs) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "edge fields")
    let is := bs.take m
    let raw := bs.drop m
    unless n = 0 || (is.length == m && raw.all (· < 2)) do throw (IO.userError "edge sizes")
    let out := if n = 0 then
      match packet bs with
      | some es => 1::es.flatMap fun e => [e.1,e.2]
      | none => [0]
    else match unpack n p is size (raw.map (· == 1)) with
      | none => [0]
      | some (es,part,rest) =>
        let encoded := aligned n p es part
        1 :: rest.length :: (es.map Prod.snd ++ part.map Bool.toNat ++ rest.map Bool.toNat ++ encoded.map Bool.toNat)
    IO.println (String.intercalate " " (out.map toString))
