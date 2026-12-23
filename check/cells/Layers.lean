import Cells
import Std.Data.HashMap
open Cells Levels

def parse (m : Nat) (bytes : List Nat) : List Roots.Observation :=
  let n := count m
  (List.range n).map (fun i =>
    (bytes[32*n+2*i]! * 256 + bytes[32*n+2*i+1]!, (bytes.drop (32*i)).take 32))

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (m::n::xs) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "layer fields")
    unless 0 < m && m < 8 && n ≤ 8 && xs.all (· < 256) && xs.length ≥ 34 * count m do
      throw (IO.userError "layer domain")
    let packed := xs.take (34 * count m)
    let records := parse m packed
    unless Special.fields records == packed do throw (IO.userError "anchor fields")
    let mut rest := xs.drop packed.length
    let mut pairs := []
    for _ in [:n] do
      let w::tail := rest | throw (IO.userError "key")
      unless tail.length ≥ w+32 do throw (IO.userError "short transcript")
      pairs := (tail.take w,(tail.drop w).take 32) :: pairs
      rest := tail.drop (w+32)
    let table := Std.HashMap.ofList pairs
    let digest := fun k => table.getD k []
    unless rest.isEmpty && pairs.all (fun p => digest p.1 == p.2) do
      throw (IO.userError "digest entries")
    let initial := anchor digest m records
    let ok := accepted digest 1024 (height m) m initial
    unless ok == ceiling m 1024 initial do throw (IO.userError "depth budget")
    let mut obs := initial
    let mut mask := m
    let mut output := [ok.toNat]
    for _ in [:height m] do
      let left := sweep (front digest mask obs) (lower (mask/2)) none
      let right := sweep (back digest mask obs) (upper (mask/2)) none
      unless left == right && obs.all Admit.good do throw (IO.userError "layer sweep")
      output := output ++ Special.table obs
      obs := left
      mask := mask/2
    unless (mask,obs) == chain digest (height m) m initial && mask == 0 &&
        obs.length == 1 && obs.all Admit.good do throw (IO.userError "layer root")
    IO.println (String.intercalate " " ((output ++ Special.table obs).map toString))
