import Cells
open Cells

def structural (cs : List Record) : Bool :=
  !cs.isEmpty && cs.zipIdx.all (fun (c,i) =>
    c.refs.all (forward i cs.length) &&
    (!c.odd || (c.payload.getLast?.getD 0) % 128 != 0))

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some bytes := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "input")
    let out := match unpack bytes with
      | some cs => if structural cs then pack cs else [256]
      | none => [256]
    IO.println (String.intercalate " " (out.map toString))
