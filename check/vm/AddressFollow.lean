import AddressReceipt

namespace Machine.AddressFollow
open AddressReceipt

-- Project just the data identity and the signed balance. Shared credits
-- and non-compute charges are included in the common starting amount.
abbrev Account := Nat × Int

def applyStore (old marker price pre g : Nat) (base : Int) (q ok : Bool) : Account :=
  let v := receipt pre g true q ok
  (if v.changed then marker else old, base - Int.ofNat (price * v.gas))

-- A successful empty-body early return leaves C4 alone. The credit is
-- net of non-compute charges. Its compute fee is supplied separately.
def follow (fee : Nat) (credit : Int) (s : Account) : Account :=
  (s.1,s.2 + credit - Int.ofNat fee)

variable (price fee : Nat) (credit : Int) (s t : Account)

theorem balanceGap :
    (follow fee credit s).2 - (follow fee credit t).2 = s.2 - t.2 := by
  simp only [follow]
  omega

theorem same :
    follow fee credit s = follow fee credit t ↔ s = t := by
  simp [follow,Prod.ext_iff]

variable (old marker pre g : Nat) (base : Int) (q a b : Bool)

def next (ok : Bool) (old marker price fee pre g : Nat) (base credit : Int) (q : Bool) :=
  follow fee credit (applyStore old marker price pre g base q ok)

theorem dataDiff (distinct : old ≠ marker) :
    (next a old marker price fee pre g base credit q).1 ≠
      (next b old marker price fee pre g base credit q).1 ↔
      a ≠ b ∧ (if q then 129 else 111) ≤ g := by
  simpa [next,follow,applyStore] using accountData pre g true q a b old marker distinct

theorem balanceDiff (positive : 0 < price) :
    (next a old marker price fee pre g base credit q).2 ≠
      (next b old marker price fee pre g base credit q).2 ↔
      a ≠ b ∧ (if q then 80 else 111) < g := by
  have h := feeDiff pre g true q a b price positive
  simpa [next,follow,applyStore,-Int.natCast_mul,Int.ofNat_inj] using h

theorem eitherDiff (positive : 0 < price) (distinct : old ≠ marker) :
    next a old marker price fee pre g base credit q ≠
      next b old marker price fee pre g base credit q ↔
      a ≠ b ∧ (if q then 81 else 111) ≤ g := by
  have h := dataDiff price fee credit old marker pre g base q a b distinct
  have k := balanceDiff price fee credit old marker pre g base q a b positive
  have disj (x y : Account) : x ≠ y ↔ x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
    simp only [Ne,Prod.ext_iff]
    grind
  rw [disj,h,k]
  cases q <;> cases a <;> cases b <;> simp <;> omega

#guard next true 1 2 400 32000 301 111 1000000 0 false = (2,803200)
#guard next false 1 2 400 32000 301 111 1000000 0 false = (1,803200)
#guard next true 1 2 400 32000 301 81 1000000 0 true = (1,815200)
#guard next false 1 2 400 32000 301 81 1000000 0 true = (1,815600)

#print axioms balanceGap
#print axioms same
#print axioms dataDiff
#print axioms balanceDiff
#print axioms eitherDiff
end Machine.AddressFollow
