import Handover

def cert (ws : List Nat) (n : Nat) : Bool :=
  let c : Simplex.Committee := ⟨ws.length,fun i => ws[i]⟩
  let code := Certificates.check c 5 (List.range n)
  code > 0 && code % 2 == 0

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [k,p,a,s,v,n,e,d,w,t] :=
      (line.trimAscii.toString.splitOn " ").mapM String.toNat? | throw (IO.userError "layout")
    let boundary := cert [3,1,1] p
    let accepted := boundary && a == 1 && Handover.accepts ⟨9,4⟩ ⟨s,v⟩
    let live := cert [1,2,2] n
    let done := accepted && live && e == 1 && decide (3*d + 2*w ≤ t)
    IO.println s!"{k} {boundary.toNat} {accepted.toNat} {live.toNat} {done.toNat}"
