import AddressMarker

namespace Machine.AddressReceipt
open AddressStore AddressMarker

-- Both programs enter the address sequence after an already-paid prefix.
def schedule (persist quiet ok : Bool) :=
  if persist then charges quiet ok
  else [18,18,26,if quiet || ok then 5 else 50]

structure Receipt where
  gas : Nat
  exitCode : Int
  changed : Bool
  deriving DecidableEq

def receipt (pre g : Nat) (p q ok : Bool) : Receipt :=
  let attempted := (meter g (schedule p q ok)).1
  let finished := decide (attempted ≤ g)
  ⟨pre + min g attempted, if !finished then -14 else if q || ok then 0 else 8,
    finished && p && ok⟩

variable (pre g : Nat) (p q a b : Bool)

theorem gasUsed :
    (receipt pre g p q a).gas = pre + min g (schedule p q a).sum := by
  simp [receipt,capped]

theorem exhausted :
    (receipt pre g p q a).exitCode = -14 ↔ g < (schedule p q a).sum := by
  simp [receipt,enough]
  split <;> simp_all

theorem changed :
    (receipt pre g p q a).changed = true ↔
      p = true ∧ a = true ∧ (if q then 129 else 111) ≤ g := by
  cases p <;> cases a <;> cases q <;> simp [receipt,enough,schedule,charges]

theorem accountData (old marker : Nat) (distinct : old ≠ marker) :
    (if (receipt pre g p q a).changed then marker else old) ≠
      (if (receipt pre g p q b).changed then marker else old) ↔
      a ≠ b ∧ p = true ∧ (if q then 129 else 111) ≤ g := by
  simp only [changed]
  cases a <;> cases b <;> simp [distinct,Ne.symm distinct] <;> split <;> simp_all

theorem gasDiff :
    (receipt pre g p q a).gas ≠ (receipt pre g p q b).gas ↔
      a ≠ b ∧ ((p = true ∧ (if q then 80 else 111) < g) ∨
        (p = false ∧ q = false ∧ 67 < g)) := by
  rw [gasUsed,gasUsed]
  cases p <;> cases q <;> cases a <;> cases b <;> simp [schedule,charges] <;> omega

-- An unchanged account can reflect either a successful early return or rollback.
theorem markerState :
    (receipt pre g true q a).changed = true ↔ state g q a = .marker := by
  simp [changed,marked]

-- Compare compute charges under a common positive linear price.
theorem feeDiff (price : Nat) (positive : 0 < price) :
    price * (receipt pre g p q a).gas ≠ price * (receipt pre g p q b).gas ↔
      a ≠ b ∧ ((p = true ∧ (if q then 80 else 111) < g) ∨
        (p = false ∧ q = false ∧ 67 < g)) := by
  rw [← gasDiff]
  exact not_congr ⟨Nat.eq_of_mul_eq_mul_left positive,congrArg (price * ·)⟩

#print axioms markerState
#print axioms feeDiff

#guard receipt 301 67 false false false = ⟨368,-14,false⟩
#guard receipt 301 67 false false true = ⟨368,0,false⟩
#guard receipt 301 80 true true false = ⟨381,0,false⟩
#guard receipt 301 111 true false true = ⟨412,0,true⟩
#guard receipt 301 112 true false false = ⟨413,8,false⟩
#guard receipt 301 128 true true true = ⟨429,-14,false⟩
#guard receipt 301 129 true true true = ⟨430,0,true⟩

#print axioms gasUsed
#print axioms exhausted
#print axioms changed
#print axioms accountData
#print axioms gasDiff
end Machine.AddressReceipt
