import Pool
open Payments

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (l :: n :: u :: r :: count :: fields) :=
      (line.trimAscii.toString.splitOn " ").mapM String.toNat?
        | throw (IO.userError "invalid path")
    unless fields.length = 11 * count do throw (IO.userError "length")
    let mut s : Book := ⟨⟨l,n,u,r,0,[]⟩, fun _ => 0⟩
    for i in [:count] do
      let [hi,lo,op,amount,fee,backing,old,credit,paid,out,carry] :=
        (fields.drop (11*i)).take 11 | throw (IO.userError "invalid event")
      let key := hi * 2^128 + lo
      let (ok,t) := post s ⟨key,op,amount,fee,backing⟩
      let balance := old + credit - (paid + out + carry)
      IO.println s!"{i} {ok.toNat} {t.pool.debt} {t.pool.leaves} {t.pool.index} {t.pool.held} {t.phase key} {balance}"
      s := t
