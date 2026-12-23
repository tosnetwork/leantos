import Cells
open Cells

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [m,n,r,data,refs] := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "width row")
    let k : Frames.Kind := if m ≥ 16 then .cache else .basic (m%2 == 1)
    let some (w,z) := Width.native k n data refs | throw (IO.userError "scan")
    let some revised := Width.native k (max n r) data refs | throw (IO.userError "max scan")
    let i := Width.digits (max n r)
    let size := data + refs*i
    let j := Width.digits (Width.offset k size)
    unless revised = (i,j) do throw (IO.userError "digit count")
    IO.println s!"{w} {data + refs*w} {z} {i} {size} {j}"
