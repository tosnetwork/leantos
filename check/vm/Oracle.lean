import Machine
open Machine

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [k,op,a,b,c,d,e] := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "row")
    if op = 0 then
      let (cost,ok) := decode (a == 1) b c d e
      IO.println s!"{k} {cost*2+ok.toNat}"
    else
      let stack := (if d = 1 then [Value.null,.num a] else [.num b,.num a]).take c
      let r := finish (if op = 160 then .add else .mul) stack e
      let [.num x] := r.stack | throw (IO.userError "stack")
      IO.println s!"{k} {x*10000 + r.gas*100 + r.code}"
