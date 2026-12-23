import Cells
open Cells

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some xs := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "packet fields")
    let result := match Segment.packet xs with
      | none => [0]
      | some (roots,rows,edges) =>
        let data := rows.flatMap (fun (r : Segment.Row) => r.1::r.2.length::r.2.map Bool.toNat)
        let ids := edges.flatMap (fun (e : Delta.Edge) => [e.1,e.2])
        1::roots.length::(roots ++ rows.length::(data ++ ids))
    IO.println (String.intercalate " " (result.map toString))
