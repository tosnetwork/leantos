import Simplex.Trace
open Simplex Simplex.Trace

def parent (c : Cand Nat) : Option (Cand Nat) :=
  if c.slot = 0 then none else some ⟨if c.slot = 3 then 2 else 0,c.hash⟩

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some (n :: f :: count :: events) :=
      (line.trimAscii.toString.splitOn " ").mapM String.toNat? | throw (IO.userError "header")
    let x : Setting Nat := ⟨n,fun _ => 1,fun i => decide (n ≤ i.val + f),parent⟩
    let mut log : Votes x := []
    unless count * 4 = events.length do throw (IO.userError "length")
    for i in [:count] do
      let [who,k,s,b] := (events.drop (4*i)).take 4 | throw (IO.userError "event")
      if h : who < n then
        let v : Vote Nat := if k = 0 then .notarize ⟨s,b⟩ else if k = 1 then .finalize ⟨s,b⟩ else .skip s
        let id : Fin x.n := ⟨who,h⟩
        let ok := allowed log id v
        let again := log.contains (id,v)
        if ok && !again then log := (id,v) :: log
        unless valid log do throw (IO.userError "unreachable")
        IO.println s!"{i} {ok.toNat} {again.toNat} {(certB log v).toNat} {log.length}"
      else throw (IO.userError "id")
