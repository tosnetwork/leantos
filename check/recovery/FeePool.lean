import ValueFlow

namespace PairedHistory.Readback.Inclusion.FeePool

def charges (e : Entry) := Carry.cost e.fee.ordered + e.fee.inward
def created (e : Entry) := e.fee.reward
def imported (e : Entry) := e.fee.imported
def recovered (e : Entry) := e.fee.recovered

variable {s t : Point} {xs ys : List Entry} {bits : Nat}

-- Retain the two flows separately so recovered funds do not look like
-- newly created currency when moving from the pool into accounts.
theorem ledger (ok : walk s xs = some t) :
    s.fees + (xs.map created).sum + (xs.map imported).sum + (xs.map charges).sum =
    t.fees + (xs.map recovered).sum := by
  induction xs generalizing s with
  | nil => have eq : s = t := Option.some.inj ok; simp [eq]
  | cons e es ih =>
    rw [walk,List.foldlM_cons] at ok
    obtain ⟨u,a,b⟩ := Option.bind_eq_some_iff.mp ok
    have tail := ih b
    unfold follow at a
    split at a
    · rename_i h
      cases a
      simp only [List.map_cons,List.sum_cons,charges,created,imported,recovered] at *
      omega
    contradiction

theorem replay (ok : ValueFlow.run bits s xs = some t) :
    s.fees + (xs.map created).sum + (xs.map imported).sum + (xs.map charges).sum =
    t.fees + (xs.map recovered).sum :=
  ledger ((ValueFlow.allRows ..).mp ok).2

theorem cut (ok : ValueFlow.run bits s (xs ++ ys) = some t) :
    ∃ u, ValueFlow.run bits s xs = some u ∧ ValueFlow.run bits u ys = some t ∧
      s.fees + (xs.map created).sum + (xs.map imported).sum + (xs.map charges).sum =
        u.fees + (xs.map recovered).sum ∧
      u.fees + (ys.map created).sum + (ys.map imported).sum + (ys.map charges).sum =
        t.fees + (ys.map recovered).sum := by
  rw [ValueFlow.run,List.foldlM_append] at ok
  obtain ⟨u,a,b⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨u,a,b,replay a,replay b⟩

-- Subtracting a pending import on naturals could hide a mismatch. Keep
-- both initial and final outstanding amounts on opposite sides instead.
theorem twoChains {a b : Point} (master : ValueFlow.run bits s xs = some t)
    (shard : ValueFlow.run bits a ys = some b) (before after : Nat)
    (carry : before + b.fees = after + a.fees + (xs.map imported).sum) :
    s.fees + before + (xs.map created).sum + (ys.map created).sum +
      (ys.map imported).sum + (xs.map charges).sum + (ys.map charges).sum =
    t.fees + after + (xs.map recovered).sum + (ys.map recovered).sum := by
  have hm := replay master
  have hs := replay shard
  omega

private def start : Point := ⟨0,"a","x",100,0⟩
private def finish : Point := ⟨1,"b","y",97,6⟩
private def exampleRow : Entry :=
  ⟨start,finish,0,0,⟨[("tx",3)],0,6,8,2,2,3,0⟩,[],[]⟩

#guard decide (ValueFlow.run 120 start [exampleRow] = some finish)
#guard (ValueFlow.run 6 start [exampleRow]).isNone
#guard (ValueFlow.run 120 start [exampleRow,exampleRow]).isNone
#guard (ValueFlow.run 120 start [{exampleRow with fee := {exampleRow.fee with recovered := 0}}]).isNone

#print axioms ledger
#print axioms replay
#print axioms cut
#print axioms twoChains
end PairedHistory.Readback.Inclusion.FeePool
