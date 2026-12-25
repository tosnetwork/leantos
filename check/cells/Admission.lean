import Cells
import Std.Data.HashMap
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
    let inputs := Admit.trace cs xs
    let entries := inputs.zipWith (fun p x => (p.2,x.2)) xs
    let pairs := Std.HashMap.ofList entries
    let digest := fun (input : List Nat) => pairs.getD input []
    unless entries.all (fun p => digest p.1 == p.2) do throw (IO.userError "digest table")
    unless Derived.build digest 0 cs == xs do throw (IO.userError "computed observations")
    let roots := Derived.decode digest k crc w z 1024 raw
    unless roots == (if ok then some (rs.map (Admit.view xs)) else none) do
      throw (IO.userError "computed roots")
    let mut extra := []
    if ok && cs.length ≤ 8 then
      let more := [cs.length - 1,0,0]
      let raw' := Frames.write k crc w z more cs
      let some rebuilt := Derived.decode digest k crc w z 1024 raw'
        | throw (IO.userError "repeated roots")
      extra := Special.table rebuilt
      if (Derived.decode digest k crc w z 1024 raw'.dropLast).isSome then
        throw (IO.userError "truncation")
      let some first := entries.head? | throw (IO.userError "empty table")
      let missing := pairs.erase first.1
      if (Derived.decode (fun x => missing.getD x []) k crc w z 1024 raw').isSome then
        throw (IO.userError "missing digest")
    let data := inputs.flatMap (fun p => p.1 :: p.2.length :: p.2)
    let answer := (Special.table (roots.getD [])) ++ extra
    IO.println (String.intercalate " " ((roots.isSome.toNat :: answer.length :: answer ++ data).map toString))
