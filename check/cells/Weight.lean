import Cells
open Cells

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some raw := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "weight row")
    let some (rs,cs) := Wide.unpack raw | throw (IO.userError "plain input")
    unless cs.length = 10 && Reindex.plain cs do throw (IO.userError "weight domain")
    let (a,b,c) := Weight.stages cs
    let values := (List.range cs.length).flatMap (fun i => [a i,b i,c i])
    let zeros := fun i => c i == 0
    let dst := Visit.encode cs rs zeros (.basic false) false
    let (ss,ds) := Visit.reorder cs rs zeros
    unless Reindex.verify cs ds rs ss (Visit.run cs rs zeros).order.zipIdx &&
        Wide.unpack dst = some (ss,ds) && ds.length = cs.length do
      throw (IO.userError "weight frame")
    IO.println (String.intercalate " " ((values ++ dst).map toString))
