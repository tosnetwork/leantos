import Machine

namespace StoreOrder
open Machine Machine.IntegerStore

local instance (s : Bool) (w : Nat) (x : Int) : Decidable (Bits.fits s w x) := by
  unfold Bits.fits
  split <;> infer_instance

-- After operand and width checks. Conversion precedes the append check.
def convert (q rev little signed nan : Bool) (n w : Nat) (x : Int) : Nat × List Int :=
  if nan then reject q rev 4
  else if ¬Bits.fits signed w x then reject q rev 5
  else if 1023 < n+w then reject q rev 8
  else (0,0 :: (payload little w x ++ if q then [0] else []))

-- Strict conversion errors distinguish NaN. Quiet errors retain the
-- operand indices in the same order but distinguish capacity by sign.
def conflict (q signed nan : Bool) (n w : Nat) (x : Int) : Prop :=
  if nan then q = false ∨ 1023 < n+w else 1023 < n+w ∧ ¬Bits.fits signed w x

theorem beforeGas (q rev le s nan : Bool) (n w : Nat) (x : Int) :
    write q rev le s nan n w x ≠ convert q rev le s nan n w x ↔ conflict q s nan n w x := by
  cases q <;> cases nan <;> by_cases h : 1023 < n+w <;> by_cases f : Bits.fits s w x <;>
    simp [write, convert, conflict, h, f, reject]

theorem sameExitClass (q rev le s nan : Bool) (n w : Nat) (x : Int) :
    (write q rev le s nan n w x).1 = 0 ↔ (convert q rev le s nan n w x).1 = 0 := by
  cases q <;> cases nan <;> by_cases h : 1023 < n+w <;> by_cases f : Bits.fits s w x <;>
    simp [write, convert, h, f, reject]

theorem threshold (g used : Nat) (fees : List Nat) :
    Builder.spend g used fees ≤ g ↔ used + fees.sum ≤ g := by
  induction fees generalizing used with
  | nil => simp [Builder.spend]
  | cons a rest ih =>
    simp only [Builder.spend, List.sum_cons]
    split
    · omega
    · rw [ih, Nat.add_assoc]

def settle (g : Nat) (fees : List Nat) (v : Nat × List Int) : Nat × Nat × List Int :=
  let gas := Builder.spend g 0 (fees ++ [if v.1 = 0 then 5 else 50])
  if g < gas then (14,gas,[Int.ofNat gas]) else (v.1,gas,v.2)

theorem sameCharge (g : Nat) (fees : List Nat) (q rev le s nan : Bool)
    (n w : Nat) (x : Int) :
    (settle g fees (write q rev le s nan n w x)).2.1 =
    (settle g fees (convert q rev le s nan n w x)).2.1 := by
  unfold settle
  simp only [sameExitClass]
  split <;> split <;> simp_all

theorem observable (g : Nat) (fees : List Nat) (a b : Nat × List Int)
    (h : a.1 = 0 ↔ b.1 = 0) :
    settle g fees a ≠ settle g fees b ↔
    a ≠ b ∧ fees.sum + (if a.1 = 0 then 5 else 50) ≤ g := by
  unfold settle
  simp only [← h]
  generalize (if a.1 = 0 then 5 else 50 : Nat) = fee
  split
  · rename_i hlt
    have hn := Nat.not_le.mpr hlt
    simp [threshold] at hn
    simp [hn]
  · rename_i hge
    have hn := Nat.le_of_not_gt hge
    simp [threshold] at hn
    simp [hn, Prod.ext_iff]

theorem exactGap (g : Nat) (fees : List Nat) (q rev le s nan : Bool) (n w : Nat) (x : Int) :
    settle g fees (write q rev le s nan n w x) ≠
      settle g fees (convert q rev le s nan n w x) ↔
    conflict q s nan n w x ∧ fees.sum + (if q then 5 else 50) ≤ g := by
  rw [observable _ _ _ _ (sameExitClass ..), beforeGas]
  cases q <;> cases nan <;> by_cases h : 1023 < n+w <;> by_cases f : Bits.fits s w x <;>
    simp [write, conflict, h, f, reject]

def quiet (k : Nat) := decide (k < 16 ∧ k%8 ≥ 4)
def reverse (k : Nat) := decide (k < 16 ∧ k%4 ≥ 2)
def little (k : Nat) := decide (40 ≤ k ∧ k ≤ 43)
def signed (k : Nat) := decide (k%2 = 0)
def fees (k tag t : Nat) := setup k tag t ++ [if 8 ≤ k ∧ k < 16 then 34 else 26]

def otherRun (k g tag n t : Nat) (x : Int) :=
  settle g (fees k tag t)
    (convert (quiet k) (reverse k) (little k) (signed k) (tag == 5) n (width k t) x)

-- Tags 2 and 5 are the well-typed finite and NaN replay programs.
theorem replayGap (k g tag n t : Nat) (x : Int) (ht : tag = 2 ∨ tag = 5)
    (full : t ≠ 261) (hw : k < 8 → 2 ≤ t ∧ t ≤ 259-k%2) :
    run k g tag n t x ≠ otherRun k g tag n t x ↔
      conflict (quiet k) (signed k) (tag == 5) n (width k t) x ∧
      (fees k tag t).sum + (if quiet k then 5 else 50) ≤ g := by
  have hs : step k tag n t x =
      write (quiet k) (reverse k) (little k) (signed k) (tag == 5) n (width k t) x := by
    unfold step
    rw [ite_eq_right full, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  rw [← exactGap g (fees k tag t) (quiet k) (reverse k) (little k) (signed k)
    (tag == 5) n (width k t) x, ← hs]
  simp [run, settle, fees, otherRun]

end StoreOrder

#print axioms StoreOrder.beforeGas
#print axioms StoreOrder.sameExitClass
#print axioms StoreOrder.threshold
#print axioms StoreOrder.sameCharge
#print axioms StoreOrder.observable
#print axioms StoreOrder.exactGap
#print axioms StoreOrder.replayGap
