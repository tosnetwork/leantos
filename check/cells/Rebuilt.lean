import Cells
import Std.Data.HashMap
open Cells Recompute

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (mode::n::xs) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "stored input")
    let wire := xs.take n
    let idx := mode%2 == 1
    let crc := mode/2%2 == 1
    let z := wire[5]!
    let some (rs,items) := Marked.parse idx crc 1 z wire
      | throw (IO.userError "stored parse")
    let extra := xs.drop n
    unless extra.length == 34*items.length do throw (IO.userError "observations")
    let rows := (List.range items.length).map (fun i =>
      let entry := extra.drop (34*i)
      (256*entry[32]!+entry[33]!,entry.take 32))
    let cs := raw items
    let data := Admit.trace cs rows
    let pairs := Std.HashMap.ofList (data.zipWith (fun p x => (p.2,x.2)) rows)
    let digest := fun key => pairs.getD key []
    unless observations digest items == rows && Reached.walk cs rs do
      throw (IO.userError "recompute")
    let found := decode digest idx crc 1 z wire
    let tagged := Marked.checked idx crc 1 z extra wire
    unless found.isSome == tagged.isSome do throw (IO.userError "table disagreement")
    let result := file digest idx crc 1 z 1024 wire
    unless result == verified digest rs items 1024 do throw (IO.userError "file readiness")
    let stored := (items.zipWith (fun a x =>
      (decide (a.2 = [] ∨ a.2 = Special.entry x)).toNat) rows)
    let answer := [found.isSome.toNat,result.isSome.toNat] ++ stored ++ Special.table (result.getD [])
      ++ data.flatMap (fun p => p.2.length::p.2)
    IO.println (String.intercalate " " (answer.map toString))
