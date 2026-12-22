import Simplex.Quorum

open Simplex

/-- These inequalities use mathematical naturals, including at UInt64.max. -/
def Contract (t q : Nat) : Prop :=
  2 * t ≤ 3 * q ∧ 3 * q < 2 * t + 3 ∧ q ≤ t

theorem contract_iff (t q : Nat) : Contract t q ↔ q = threshold t := by
  unfold Contract threshold
  omega

theorem minimal_iff (t q : Nat) :
    Contract t q ↔ 2 * t ≤ 3 * q ∧ (q = 0 ∨ 3 * (q - 1) < 2 * t) ∧ q ≤ t := by
  unfold Contract
  omega

theorem independent_algorithm (t : Nat) : Contract t (t - t / 3) := by
  unfold Contract
  omega

#print axioms contract_iff
#print axioms minimal_iff
#print axioms independent_algorithm
