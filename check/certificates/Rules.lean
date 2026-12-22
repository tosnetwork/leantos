import Simplex.Quorum

namespace Certificates
open Simplex

def cap : Nat := 6148914691236517205

-- Select committee members, independently of the submitted order.
def tally {n : Nat} (w : Fin n → Nat) (ids : List Nat) : List (Fin n) → Nat
  | [] => 0
  | i :: rest => (if i.val ∈ ids then w i else 0) + tally w ids rest

def weight (c : Committee) (ids : List Nat) :=
  tally c.weight ids (List.finRange c.n)

def valid (c : Committee) (ids : List Nat) : Prop :=
  ids.Nodup ∧ (∀ i ∈ ids, ∃ h : i < c.n, 0 < c.weight ⟨i,h⟩) ∧ weight c ids ≤ cap

instance (c : Committee) (ids : List Nat) : Decidable (valid c ids) := by
  unfold valid
  infer_instance

def check (c : Committee) (total : Nat) (ids : List Nat) : Nat :=
  if valid c ids then
    2 * weight c ids + (if threshold total ≤ weight c ids then 2 else 1)
  else 0

def passes (c : Committee) (total : Nat) (ids : List Nat) : Prop :=
  0 < check c total ids ∧ check c total ids % 2 = 0

theorem exact_gate (c : Committee) (total : Nat) (ids : List Nat) :
    passes c total ids ↔ valid c ids ∧ 2 * total ≤ 3 * weight c ids := by
  rw [← threshold_le_iff]
  unfold passes check
  by_cases hv : valid c ids <;> by_cases hq : threshold total ≤ weight c ids <;>
    simp [hv,hq] <;> omega

theorem unique (c : Committee) (total : Nat) (ids : List Nat)
    (h : passes c total ids) : ids.Nodup ∧ weight c ids ≤ cap := by
  have v := ((exact_gate c total ids).mp h).1
  exact ⟨v.1,v.2.2⟩

theorem correspondence {n : Nat} (w : Fin n → Nat) (ids : List Nat) (xs : List (Fin n)) :
    tally w ids xs = weighList w (fun i => i.val ∈ ids) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases h : i.val ∈ ids <;> simp [tally,weighList,ih,h]

theorem quorum {c : Committee} {ids : List Nat} (h : passes c c.total ids) :
    c.Quorum (fun i => i.val ∈ ids) := by
  have hq := ((exact_gate c _ ids).mp h).2
  apply (threshold_le_iff _ _).mpr
  unfold Committee.weigh
  rw [← correspondence]
  exact hq

-- Authenticated votes for the same session and slot. Honest signers cannot
-- sign final votes for two distinct candidates.
theorem agreement {c : Committee} {a b : List Nat} {bad : Fin c.n → Prop}
    (faults : c.SafeFaults bad) (ha : passes c c.total a) (hb : passes c c.total b)
    {x y : Nat} (honest : ∀ i : Fin c.n, ¬ bad i → i.val ∈ a → i.val ∈ b → x = y) :
    x = y := by
  obtain ⟨i,hi,h1,h2⟩ := Committee.Quorum.honest_overlap faults (quorum ha) (quorum hb)
  exact honest i hi h1 h2

def bounds (t f d : Nat) :=
  (if f + t < 2 * threshold t then 2 else 0) +
  (if threshold t ≤ t - (f + d) then 1 else 0)

theorem margins (t f d : Nat) (h : f + d ≤ t) :
    bounds t f d = (if f < t - t / 3 - t / 3 then 2 else 0) +
      (if 3 * (f + d) ≤ t then 1 else 0) := by
  unfold bounds threshold
  split <;> split <;> split <;> split <;> omega

theorem available (c : Committee) (ids : List Nat) (f d : Nat)
    (admitted : valid c ids) (budget : 3 * (f + d) ≤ c.total)
    (arrived : c.total ≤ weight c ids + f + d) : passes c c.total ids := by
  exact (exact_gate _ _ _).mpr ⟨admitted, by omega⟩
end Certificates

#print axioms Certificates.exact_gate
#print axioms Certificates.unique
#print axioms Certificates.correspondence
#print axioms Certificates.quorum
#print axioms Certificates.agreement
#print axioms Certificates.margins
#print axioms Certificates.available
