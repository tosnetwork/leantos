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
    else if op ≥ 1024 then
      let byte := op - 1024
      let (status,gas,stack) := Tuples.meter (if byte ≥ 256 then 18 else 26) e (Tuples.trial byte a b c)
      IO.println s!"{k*1000} {stack.length*1000000 + gas*100 + status}"
      for (x,j) in stack.zipIdx do
        IO.println s!"{k*1000+1+j} {x}"
    else if op ≥ 256 then
      let (status,gas,stack) := if op ≥ 768 then Dynamic.run (op-768) a b c d e
        else if op ≥ 512 then compound (op-512) b a e
        else shuffleResult (shuffle (op-256)) a e
      IO.println s!"{k*1000} {stack.length*10000 + gas*100 + status}"
      for (x,j) in stack.zipIdx do
        IO.println s!"{k*1000+1+j} {x}"
    else
      let stack := (if d = 1 then [Value.null,.num a] else [.num b,.num a]).take c
      let r := finish (if op = 160 then .add else .mul) stack e
      let [.num x] := r.stack | throw (IO.userError "stack")
      IO.println s!"{k} {x*10000 + r.gas*100 + r.code}"
