import AppliedPrefix

namespace PairedHistory.Readback.Inclusion.SnapshotCheck
open QueueValue (State Delta)
open BatchEndpoints
open AppliedPrefix

-- Supply an independent read of the applied point and its ordered queue.
def confirm (bits : Nat) (s : State) (xs : List Delta)
    (flags : List Bool) (observed : State) : Option (List Delta) := do
  let (point,rest) ← recover bits s xs flags
  if point = observed then some rest else none

variable {bits : Nat} {s t u : State} {xs l r : List Delta} {a b : List Bool}

theorem accepted :
    confirm bits s xs a t = some l ↔ recover bits s xs a = some (t,l) := by
  unfold confirm
  cases h : recover bits s xs a with
  | none => simp
  | some p =>
    obtain ⟨v,rest⟩ := p
    by_cases eq : v = t <;> simp [eq]

theorem fixed (first : confirm bits s xs a t = some l)
    (second : confirm bits s xs b t = some r) : a = b ∧ l = r := by
  have x := accepted.mp first
  have y := accepted.mp second
  have left := validate x
  have right := validate y
  rw [left] at right
  have eq := Option.some.inj right
  subst r
  obtain ⟨front,h,rfl,_⟩ := exactPrefix.mp x
  obtain ⟨back,k,rfl,_⟩ := exactPrefix.mp y
  rw [h] at k
  have same := List.append_cancel_right k
  subst back
  exact ⟨rfl,rfl⟩

theorem mismatch (first : confirm bits s xs a t = some l) (changed : b ≠ a) :
    confirm bits s xs b t = none := by
  cases h : confirm bits s xs b t with
  | none => rfl
  | some r => exact False.elim (changed (fixed h first).1)

-- On one fixed history, two accepted snapshots in height order are
-- connected by replaying precisely the intervening rows.
theorem advance (first : confirm bits s xs a t = some l)
    (second : confirm bits s xs b u = some r) (le : t.1.height ≤ u.1.height) :
    ∃ mid, l = mid ++ r ∧ single bits t mid = some u ∧
      mid.length = u.1.height - t.1.height := by
  obtain ⟨front,h,_,x⟩ := exactPrefix.mp (accepted.mp first)
  obtain ⟨back,k,_,y⟩ := exactPrefix.mp (accepted.mp second)
  have p := ResumePosition.height x
  have q := ResumePosition.height y
  have len : front.length ≤ back.length := by omega
  have eq : front = back.take front.length := by
    have z := congrArg (List.take front.length) (h.symm.trans k)
    simpa [List.take_append_of_le_length len] using z
  let mid := back.drop front.length
  have split : back = front ++ mid := by
    exact (List.take_append_drop front.length back).symm.trans (congrArg (· ++ mid) eq.symm)
  rw [split,List.append_assoc] at k
  have rem := List.append_cancel_left (h.symm.trans k)
  rw [split,ResumePosition.append,x] at y
  exact ⟨mid,rem,y,by simp only [mid,List.length_drop]; omega⟩

private def p : Point := ⟨8,"a","x",0,0⟩
private def q : Point := ⟨9,"b","y",0,0⟩
private def row : Entry := ⟨p,q,0,0,⟨[],0,0,0,0,0,0,0⟩,[],[]⟩
private def d : Delta := ⟨row,[],[],[],[],[],[],[],0⟩
private def trial := confirm 120 (p,[]) [d]
#guard (trial [true,false] (p,[])).isSome
#guard (trial [true,true] (q,[])).isSome
#guard (trial [true,false] (q,[])).isNone
#guard (trial [true,true] (p,[])).isNone
#guard (trial [true,true] ({q with accounts := 1},[])).isNone
#guard (trial [true,true] (q,[⟨"m","e",0,0,0⟩])).isNone

#print axioms accepted
#print axioms fixed
#print axioms mismatch
#print axioms advance
end PairedHistory.Readback.Inclusion.SnapshotCheck
