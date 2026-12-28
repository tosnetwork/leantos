import Machine

namespace Machine.SpecialMeter
open Machine.SpecialEnd

/-- CF23 early rejection with three setup instructions. The delayed
policy reaches the exception charge even if creation exceeded budget. -/
def receipt (late : Bool) (g : Nat) :=
  if late && 80 ≤ g then delayed g else run g 4 2 none

def steps (late : Bool) (g : Nat) :=
  if g < 18 then 2 else if g < 36 then 3 else if g < 54 then 4
  else if g < 80 then 5 else if g < 630 && (late || 580 ≤ g) then 6 else 5

/-- Ordinary capped billing after a funded prefix, excluding flat fees. -/
def billed (late : Bool) (prefixGas g : Nat) :=
  min (prefixGas + (receipt late g).2.1) (prefixGas + g)

theorem capped (late : Bool) (prefixGas g : Nat) :
    billed late prefixGas g = prefixGas + min g 630 := by
  unfold billed receipt
  by_cases ready : 80 ≤ g
  · have a := delayExact g 2 (by decide) ready
    by_cases low : g < 580
    · obtain ⟨x,y⟩ := delayChanges g 2 (by decide) ready low
      cases late <;> simp [ready,x,y] <;> omega
    · rw [a.mpr (by omega)]
      simp [delayed]
      split <;> simp <;> omega
  · simp [ready,run,Builder.spend]
    (repeat' split) <;> simp <;> omega

theorem feeAgreement (price prefixGas g : Nat) :
    price * billed true prefixGas g = price * billed false prefixGas g := by
  rw [capped,capped]

theorem mismatch (g : Nat) :
    receipt false g ≠ receipt true g ↔ 80 ≤ g ∧ g < 580 := by
  by_cases h : 80 ≤ g
  · simp [receipt,h,delayExact g 2 (by decide) h]
  · simp [receipt,h]

theorem extraStep (g : Nat) :
    steps true g = steps false g + if receipt false g ≠ receipt true g then 1 else 0 := by
  simp [steps,mismatch]
  (repeat' split) <;> omega

#print axioms capped
#print axioms feeAgreement
#print axioms mismatch
#print axioms extraStep
end Machine.SpecialMeter
