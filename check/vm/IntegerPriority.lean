import Machine

namespace Machine.IntegerPriority
open IntegerStore

local instance (s : Bool) (w : Nat) (x : Int) : Decidable (Bits.fits s w x) := by
  unfold Bits.fits
  split <;> infer_instance

-- Value validation before builder capacity, after operand and width checks.
def valueFirst (q rev little signed nan : Bool) (n w : Nat) (x : Int) :=
  if nan then reject q rev 4
  else if ¬Bits.fits signed w x then reject q rev 5
  else if 1023 < n+w then reject q rev 8
  else (0,0 :: (payload little w x ++ if q then [0] else []))

variable (q rev little signed nan : Bool) (n w : Nat) (x : Int)

theorem different :
    write q rev little signed nan n w x ≠ valueFirst q rev little signed nan n w x ↔
    (nan = true ∧ q = false) ∨
      (1023 < n+w ∧ (nan = true ∨ ¬Bits.fits signed w x)) := by
  cases q <;> cases nan <;> by_cases h : 1023 < n+w <;>
    by_cases f : Bits.fits signed w x <;> simp [write,valueFirst,h,f,reject]

theorem sameSuccess :
    (write q rev little signed nan n w x).1 = 0 ↔
      (valueFirst q rev little signed nan n w x).1 = 0 := by
  cases q <;> cases nan <;> by_cases h : 1023 < n+w <;>
    by_cases f : Bits.fits signed w x <;> simp [write,valueFirst,h,f,reject]

abbrev Output := Nat × List Int

def report (budget : Nat) (costs : List Nat) (out : Output) :=
  let gas := Builder.spend budget 0 (costs ++ [if out.1 = 0 then 5 else 50])
  if budget < gas then (14,gas,[Int.ofNat gas]) else (out.1,gas,out.2)

theorem spendOver (g u : Nat) (xs : List Nat) (h : g < u + xs.sum) :
    g < Builder.spend g u xs := by
  induction xs generalizing u with
  | nil => simpa [Builder.spend] using h
  | cons c cs ih =>
    simp only [Builder.spend]
    split
    · assumption
    · apply ih; simp only [List.sum_cons] at h; omega

theorem visible (budget : Nat) (costs : List Nat) (a b : Output)
    (same : a.1 = 0 ↔ b.1 = 0) :
    report budget costs a ≠ report budget costs b ↔
      a ≠ b ∧ costs.sum + (if b.1 = 0 then 5 else 50) ≤ budget := by
  unfold report
  simp only [same]
  let xs := costs ++ [if b.1 = 0 then 5 else 50]
  by_cases h : 0 + xs.sum ≤ budget
  · rw [Builder.spendCovered budget 0 xs h]
    simp [xs,Prod.ext_iff] at h ⊢
    grind
  · have over := spendOver budget 0 xs (by omega)
    simp [xs] at h over
    simp [over,h]

#guard write false false false false false 1023 1 2 = (8,[0])
#guard valueFirst false false false false false 1023 1 2 = (5,[0])
#guard valueFirst false false false false true 0 1 0 = (4,[0])
#guard valueFirst true true false false true 1023 1 0 = (0,[1,1,0])
#guard report 75 [26] (8,[0]) = (14,76,[76])
#guard report 76 [26] (8,[0]) = (8,76,[0])

#print axioms different
#print axioms sameSuccess
#print axioms spendOver
#print axioms visible
end Machine.IntegerPriority
