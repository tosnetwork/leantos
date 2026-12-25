import Cells
import Std.Data.HashMap

open Cells

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (n::xs) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "digest table")
    let mut rest := xs
    let mut pairs := []
    for _ in [:n] do
      let width::tail := rest | throw (IO.userError "key")
      unless tail.length ≥ width+32 do throw (IO.userError "pair")
      pairs := (tail.take width,(tail.drop width).take 32)::pairs
      rest := tail.drop (width+32)
    let table := Std.HashMap.ofList pairs
    let hash := fun key => table.getD key []
    unless pairs.all (fun p => hash p.1 == p.2) && rest.all (· < 256) do
      throw (IO.userError "table or bytes")
    let _::_::_::_::flags::z::_ := rest | throw (IO.userError "header")
    let idx := flags.testBit 7
    let crc := flags.testBit 6
    let cache := flags.testBit 5
    let w := flags%8
    let some (rs,items) := Layered.parse idx crc cache w z rest | throw (IO.userError "parse")
    let some rows := items.mapM Layered.project | throw (IO.userError "projection")
    let clean := rows.map fun x => {x with stored := []}
    unless (Layered.roots hash false 1024 clean rs).isSome do
      throw (IO.userError "unmarked graph")
    let start := Layered.load hash false 1024 idx crc cache w z rest
    let stop := Layered.load hash true 1024 idx crc cache w z rest
    unless start == stop do throw (IO.userError "direction")
    match start with
    | none => IO.println "0"
    | some roots =>
      let some graph := Layered.build hash false 1024 0 rows | throw (IO.userError "build")
      unless roots == Layered.lookup graph rs && rs == [0] do throw (IO.userError "root")
      let fields := graph.flatMap fun x => x.2.length :: Special.table x.2
      IO.println (String.intercalate " " ((1::fields).map toString))
