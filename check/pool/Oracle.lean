import Pool

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (l :: n :: u :: r :: phase :: count :: fields) :=
      (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "invalid path")
    let mut s : Pool.State := ⟨l,n,u,r,phase,[]⟩
    for i in [:count] do
      let [op,amount,fee,backing,valid,a,b,old,credit,paid,out,carry] :=
        (fields.drop (12*i)).take 12 | throw (IO.userError "invalid event")
      let (ok,t) := Pool.gate s ⟨op,amount,fee,backing,true,a,b⟩ (if valid == 1 then .accepted else .refused) true
      let balance := old + credit - (paid + out + carry)
      IO.println s!"{i} {ok.toNat} {t.debt} {t.leaves} {t.index} {t.held} {t.stage} {t.spent.length} {balance}"
      s := t
