import FeePool

namespace PairedHistory.Readback.Inclusion.FeePool

def gross (xs : List Entry) :=
  (xs.map created).sum + (xs.map imported).sum + (xs.map charges).sum

-- The caller supplies the shard rows in chain order. Each main entry
-- pays for the prefix newly covered by its declared tip. Keep the rest
-- for the next batch, including at a cut before the last import.
def batches : List Main → List Entry → Option (List Entry)
  | [], ss => some ss
  | (m,d)::ms, ss =>
    let covered := fun e : Entry => decide (e.next.height ≤ d.1)
    if imported m = gross (ss.takeWhile covered) then
      batches ms (ss.dropWhile covered)
    else none

variable {ms ns : List Main} {ss rest : List Entry}

theorem resume (ms ns : List Main) (ss : List Entry) :
    batches (ms ++ ns) ss = (batches ms ss).bind (batches ns) := by
  induction ms generalizing ss with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨m,d⟩ := x
    simp only [List.cons_append,batches]
    split
    · exact ih _
    · rfl

theorem grossAppend (xs ys : List Entry) : gross (xs ++ ys) = gross xs + gross ys := by
  simp only [gross,List.map_append,List.sum_append]
  omega

theorem paidPrefix (ok : batches ms ss = some rest) :
    ∃ front, ss = front ++ rest ∧ gross front = ((ms.map Prod.fst).map imported).sum := by
  induction ms generalizing ss with
  | nil => cases ok;exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨m,d⟩ := x
    rw [batches] at ok
    dsimp only at ok
    split at ok
    · rename_i paid
      obtain ⟨front,eq,total⟩ := ih ok
      refine ⟨ss.takeWhile (fun e => decide (e.next.height ≤ d.1)) ++ front,?_,?_⟩
      · rw [List.append_assoc,← eq,List.takeWhile_append_dropWhile]
      · rw [grossAppend,total,← paid];rfl
    contradiction

theorem exhausted {old : Tip} {bs : History} (history : gather old ms ss = some bs)
    (paid : batches ms ss = some rest) : rest = [] := by
  induction ms generalizing old ss bs with
  | nil => cases ss <;> simp [gather] at history <;> simpa [batches] using paid.symm
  | cons x xs ih =>
    obtain ⟨m,d⟩ := x
    rw [gather] at history
    rw [batches] at paid
    dsimp only at history paid
    split at history
    · obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp history
      split at paid
      · exact ih h paid
      contradiction
    contradiction

theorem outstanding {a b : Point} {bits : Nat}
    (ok : ValueFlow.run bits a ss = some b) (paid : batches ms ss = some rest) :
    b.fees + (ss.map recovered).sum =
      gross rest + a.fees + ((ms.map Prod.fst).map imported).sum := by
  obtain ⟨front,eq,amount⟩ := paidPrefix paid
  have flow := replay ok
  have total : gross ss = gross front + gross rest := by rw [eq,grossAppend]
  unfold gross at *
  omega

-- With no shard recovery, outstanding establishes the carry condition
-- of twoChains from the individual batches instead of assuming it.
theorem joint {a b s t : Point} {bits : Nat}
    (master : ValueFlow.run bits s (ms.map Prod.fst) = some t)
    (shard : ValueFlow.run bits a ss = some b)
    (paid : batches ms ss = some rest) (noRecovery : (ss.map recovered).sum = 0) :
    s.fees + ((ms.map Prod.fst).map created).sum + (ss.map created).sum +
      (ss.map imported).sum + ((ms.map Prod.fst).map charges).sum + (ss.map charges).sum =
    t.fees + gross rest + ((ms.map Prod.fst).map recovered).sum := by
  have balance := outstanding shard paid
  rw [noRecovery,Nat.add_zero] at balance
  simpa [noRecovery] using twoChains master shard 0 (gross rest) (by simpa using balance)

private def row (height reward received : Nat) : Entry :=
  let p : Point := ⟨height-1,"a","x",0,0⟩
  let q : Point := ⟨height,"b","y",0,reward+received⟩
  ⟨p,q,0,0,⟨[],0,reward+received,reward+received,0,0,reward,received⟩,[],[]⟩

private def batch (height fee : Nat) : Main := (row 1 0 fee,(height,"b"))
private def rows := [row 1 2 0,row 2 3 0,row 3 4 0]

#guard decide (batches [batch 2 5,batch 2 0] rows = some [row 3 4 0])
#guard decide (batches [batch 2 5,batch 2 0,batch 3 4] rows = some [])
#guard (batches [batch 2 5,batch 2 5] rows).isNone
#guard (batches [batch 1 5] rows).isNone

#print axioms resume
#print axioms grossAppend
#print axioms paidPrefix
#print axioms exhausted
#print axioms outstanding
#print axioms joint
end PairedHistory.Readback.Inclusion.FeePool
