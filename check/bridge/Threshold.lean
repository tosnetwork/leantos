import Contract

namespace Bridge

-- The runner expands one fully parenthesized expression into both kernels.
def shared (t : Nat) : Nat := @EXPR@

theorem source (t : Nat) : shared t = Simplex.threshold t := by rfl

theorem least (t q : Nat) :
    q = shared t ↔ 3 * q ≥ 2 * t ∧ (q = 0 ∨ 3 * (q - 1) < 2 * t) ∧ q ≤ t := by
  rw [source, ← contract_iff, minimal_iff]

theorem exact (t q : Nat) :
    q = shared t ↔ 2 * t ≤ 3 * q ∧ 3 * q < 2 * t + 3 := by
  unfold shared
  omega

theorem representable (t : UInt64) :
    (UInt64.ofNat (shared t.toNat)).toNat = shared t.toNat := by
  have h := Simplex.threshold_le_total t.toNat
  rw [source]
  change Simplex.threshold t.toNat % UInt64.size = Simplex.threshold t.toNat
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h t.toNat_lt)

theorem transport (t q : UInt64)
    (reached : 3 * q.toNat ≥ 2 * t.toNat)
    (minimal : q.toNat = 0 ∨ 3 * (q.toNat - 1) < 2 * t.toNat)
    (bounded : q.toNat ≤ t.toNat) :
    q.toNat = Simplex.threshold t.toNat := by
  rw [← source, least]
  exact ⟨reached, minimal, bounded⟩

end Bridge
#print axioms Bridge.source
#print axioms Bridge.least
#print axioms Bridge.exact
#print axioms Bridge.representable
#print axioms Bridge.transport
