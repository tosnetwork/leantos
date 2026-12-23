import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [key,2014,k,budget,tag,n,r,x,y,z,lo,hi] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "bit store input")
    let fill := 64 ≤ k && k ≤ 66
    if !(fill || k == 128 || k == 32 || k == 33) || n > 1023 || r > 4 ||
        !(tag ≤ 2 || (fill && tag == 3)) || z > 3 || y > 4 || x > 1026 ||
        (k == 128 && (x ≥ 8 || y ≥ 4)) || hi ≥ 2^32 || lo ≥ 2^32 then
      throw (IO.userError "bit store bounds")
    let (code,gas,stack) := BitStore.run k budget tag n r x y z (lo + hi*2^32)
    IO.println (String.intercalate " " ([toString key,toString code,toString gas] ++ stack.map toString))
