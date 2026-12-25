import Guard
open Simplex

namespace Restart
variable {H S : Type} [DecidableEq H]

-- One fixed validator and authenticated session. The release relation
-- accumulates every published pair, including across process deaths.
inductive Later : Release.Signer (Vote H) S → Release.Signer (Vote H) S → Prop where
  | refl (a) : Later a a
  | step {a b c} : Later a b → Release.Step Conflict b c → Later a c

theorem retained {a b : Release.Signer (Vote H) S} {v s}
    (steps : Later a b) (published : a.released v s) : b.released v s := by
  induction steps with
  | refl => exact published
  | step _ next ih =>
    cases next <;> first | exact ih | exact Or.inl ih

theorem reachable {a b : Release.Signer (Vote H) S}
    (init : Release.Reachable Conflict a) (steps : Later a b) :
    Release.Reachable Conflict b := by
  induction steps with
  | refl => exact init
  | step _ next ih => exact ih.step next

theorem across {a b : Release.Signer (Vote H) S} {v w s t}
    (init : Release.Reachable Conflict a) (steps : Later a b)
    (first : a.released v s) (last : b.released w t) :
    ¬ Conflict v w ∧ b.stored v = some s ∧ (v = w → s = t) := by
  have hr := reachable init steps
  have old := retained steps first
  refine ⟨Release.released_never_conflict Conflict.irrefl (fun _ _ h => h.symm) hr old last,
    (LEANTOS.release_safe hr old).1, ?_⟩
  rintro rfl
  exact (LEANTOS.release_safe hr old).2 _ last

theorem witness : ∃ n : Release.Signer (Vote Nat) Nat,
    Release.Reachable Conflict n ∧ n.released (.skip 5) 2 ∧ ¬ n.released (.skip 5) 1 := by
  obtain ⟨n,hr,hx,h⟩ := Release.release_happens (Conflict (H := Nat)) (.skip 5) 1 2
  exact ⟨n,hr,hx,h (by decide)⟩

-- 0 no durable decision, 1 finish the intent, 2 replay exact bytes,
-- 3 refuse a conflicting request. A nonconflicting distinct decision
-- gets its own journal entry and is outside this retry interface.
def action (phase : Nat) (conflict : Bool) : Nat :=
  let p := LEANTOS.step phase 9
  if p = 0 then 0 else if conflict then 3 else if p = 3 then 1 else 2

theorem retries : ∀ p : Fin 9, ∀ b : Bool,
    action p b = action (LEANTOS.step p 9) b ∧
    (action p b = 3 ↔ b = true ∧ p.val ∈ [2,3,4,5,6,8]) ∧
    (action p b = 2 ↔ b = false ∧ p.val ∈ [5,6]) := by decide

end Restart
#print axioms Restart.retained
#print axioms Restart.reachable
#print axioms Restart.across
#print axioms Restart.witness
#print axioms Restart.retries
