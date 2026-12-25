import Cells

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [i,c,k,n,z,h,b,s] := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "length fields")
    unless i ≤ 1 && c ≤ 1 && k ≤ 1 && n < 256^4 && z ≤ 8 &&
        [h,b,s].all (· < 2^64) do throw (IO.userError "width")
    IO.println (Cells.Boundary.check (i == 1) (c == 1) (k == 1) n z h b s).toNat
