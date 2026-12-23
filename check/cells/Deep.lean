import Cells
import Std.Data.HashMap
open Cells Direct

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (n::xs) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "compressed fields")
    let bs := xs.take n
    let extra := xs.drop n
    let some (.improved fields) := LZ.receive bs | throw (IO.userError "packet")
    let some x := Direct.project fields | throw (IO.userError "direct parse")
    let some (cap,payload) := Wide.consume 4 (bs.drop 1) | throw (IO.userError "header")
    unless LZ.decode cap payload == some (Direct.plain x) && 270 ≤ cap do
      throw (IO.userError "direct packet")
    let cs := graph x
    unless extra.length == 34*cs.length do throw (IO.userError "direct dimensions")
    let rows := (List.range cs.length).map (fun i =>
      let entry := extra.drop (34*i)
      (256*entry[32]!+entry[33]!,entry.take 32))
    let data := Admit.trace cs rows
    let pairs := Std.HashMap.ofList (data.zipWith (fun p y => (p.2,y.2)) rows)
    let digest := fun key => pairs.getD key []
    unless obs digest x == rows do throw (IO.userError "direct observations")
    let answer := LZ.improved digest bs
    let out := [answer.isSome.toNat] ++ Special.table (answer.getD []) ++
      data.flatMap (fun p => p.2.length::p.2)
    IO.println (String.intercalate " " (out.map toString))
