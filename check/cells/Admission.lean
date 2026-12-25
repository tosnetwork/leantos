import Cells
open Cells

def group : Nat → List Nat → List Roots.Observation
  | 0, _ => []
  | n+1, xs =>
    let depth := xs[32]! * 256 + xs[33]!
    (depth,xs.take 32) :: group n (xs.drop 34)

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (mode::w::z::n::rest) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "admission fields")
    let raw := rest.take n
    let aux := rest.drop n
    let k := if mode ≥ 16 then Frames.Kind.cache else .basic (mode%2 == 1)
    let crc := mode%4 ≥ 2
    let some (rs,cs) := Frames.read k crc w z raw | throw (IO.userError "frame")
    unless cs.length ≤ 1026 && aux.length = 34*cs.length && aux.all (· < 256) do
      throw (IO.userError "table")
    let xs := group cs.length aux
    unless Special.table xs = aux do throw (IO.userError "table conversion")
    unless xs.all Admit.good && (Graph.validGraph aux cs 1024).isSome do
      throw (IO.userError "depth scans")
    let ok := Admit.allowed rs cs xs 1024
    let data := (Admit.trace cs xs).flatMap (fun p => p.1 :: p.2.length :: p.2)
    let answer := if ok then Special.table (rs.map (Admit.view xs)) else []
    IO.println (String.intercalate " " ((ok.toNat :: answer.length :: answer ++ data).map toString))
