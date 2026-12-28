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

/-- Consume the quiet flag with EQINT, IFRET, PUSHINT 0. The comparison
and return are charged before the two paths separate. -/
def branchFees (flag target : Int) : List Nat :=
  [26,18] ++ if flag = target then [] else [18,5]

def branchGas (costs : List Nat) (flag target : Int) (g : Nat) :=
  Page.charge g 0 (costs ++ branchFees flag target)

theorem quietFlags (rev little signed : Bool) (n w : Nat) (x : Int) (full : 1023 < n+w) :
    (write true rev little signed true n w x).2.head? = some (-1) ∧
    (valueFirst true rev little signed true n w x).2.head? = some 1 := by
  simp [write,valueFirst,full,reject]

theorem branchSuccess (costs : List Nat) (flag target : Int) (g : Nat) :
    branchGas costs flag target g ≤ g ↔
      costs.sum + (if flag = target then 44 else 67) ≤ g := by
  rw [← Nat.not_lt,branchGas,Page.threshold]
  by_cases h : flag = target <;> simp [branchFees,h]

theorem branchGap (costs : List Nat) (g : Nat) (ready : costs.sum + 67 ≤ g) :
    branchGas costs (-1) 1 g = branchGas costs 1 1 g + 23 ∧
    branchGas costs 1 (-1) g = branchGas costs (-1) (-1) g + 23 := by
  have done (a b : Int) : branchGas costs a b g = costs.sum + (if a = b then 44 else 67) := by
    have paid : 0 + (costs ++ branchFees a b).sum ≤ g := by
      by_cases h : a = b <;> simp [branchFees,h] <;> omega
    rw [branchGas,Page.builderSpend,Builder.spendCovered _ _ _ paid]
    by_cases h : a = b <;> simp [branchFees,h]
  rw [done,done,done,done]
  simp

theorem branchWindow (costs : List Nat) (g : Nat) :
    (branchGas costs 1 1 g ≤ g ∧ g < branchGas costs (-1) 1 g) ↔
      costs.sum + 44 ≤ g ∧ g < costs.sum + 67 := by
  rw [branchSuccess,← Nat.not_le (a := branchGas costs (-1) 1 g),branchSuccess]
  simp

theorem nanCommitGap (rev little signed : Bool) (n w : Nat) (x : Int)
    (costs : List Nat) (g : Nat) (target : Int) (sign : target = -1 ∨ target = 1) :
    let a := (write true rev little signed true n w x).2.headD 0
    let b := (valueFirst true rev little signed true n w x).2.headD 0
    (¬(branchGas costs a target g ≤ g ↔ branchGas costs b target g ≤ g)) ↔
      1023 < n+w ∧ costs.sum + 44 ≤ g ∧ g < costs.sum + 67 := by
  dsimp only
  rw [branchSuccess,branchSuccess]
  rcases sign with rfl | rfl <;> by_cases full : 1023 < n+w <;>
    simp [write,valueFirst,reject,full] <;> omega

#print axioms nanCommitGap
#print axioms quietFlags
#print axioms branchSuccess
#print axioms branchGap
#print axioms branchWindow
end Machine.IntegerPriority
