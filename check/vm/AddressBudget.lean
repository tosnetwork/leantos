import AddressStore

namespace Machine.AddressBudget
open AddressStore

-- NEWC, STSLICE, address store, then implicit return or exception.
-- Exhaustion exposes attempted gas even when the budget is smaller.
structure Report where
  gas : Nat
  steps : Nat
  result : Option Result
  deriving DecidableEq

def run (g : Nat) (r : Result) : Report :=
  if g < 18 then ⟨18,2,none⟩
  else if g < 36 then ⟨36,3,none⟩
  else if g < 62 then ⟨62,4,none⟩
  else
    let need := if r = .overflow then 112 else 67
    if g < need then ⟨need,5,none⟩ else ⟨need,4,some r⟩

theorem exhausted (g : Nat) (r : Result) :
    (run g r).result = none ↔ g < (run g r).gas := by
  by_cases h : g < 18
  · simp [run,h] <;> omega
  by_cases i : g < 36
  · simp [run,h,i] <;> omega
  by_cases j : g < 62
  · simp [run,h,i,j] <;> omega
  cases r <;> by_cases m : g < 67 <;> by_cases n : g < 112 <;> simp [run,h,i,j,m,n] <;> omega

theorem capped (g : Nat) (r : Result) :
    min g (run g r).gas = min g (if r = .overflow then 112 else 67) := by
  by_cases h : g < 18
  · cases r <;> simp [run,h] <;> omega
  by_cases i : g < 36
  · cases r <;> simp [run,h,i] <;> omega
  by_cases j : g < 62
  · cases r <;> simp [run,h,i,j] <;> omega
  cases r <;> by_cases m : g < 67 <;> by_cases n : g < 112 <;> simp [run,h,i,j,m,n] <;> omega

variable (dst src : Payload) (q : Bool) (g : Nat)

theorem distinguish (a b : Bool) :
    run g (AddressStore.finish dst src q a) ≠ run g (AddressStore.finish dst src q b) ↔
      a ≠ b ∧ (if q then 67 else 62) ≤ g := by
  by_cases h : g < 18
  · simp [run,h] <;> split <;> omega
  by_cases i : g < 36
  · simp [run,h,i] <;> split <;> omega
  by_cases j : g < 62
  · simp [run,h,i,j] <;> split <;> omega
  cases a <;> cases b <;> cases q <;> simp [AddressStore.finish,run,h,i,j] <;>
    by_cases m : g < 67 <;> by_cases n : g < 112 <;> simp [m,n] <;> omega

theorem observed {k x : Nat} (hk : 12 ≤ k) (hx : x < 256)
    (hn : 267 ≤ src.1.length) (hu : dst.2.length ≤ 4) :
    run g (AddressStore.finish dst src q (cpp k x src.1.length src.2.length dst.1.length)) ≠
      run g (AddressStore.finish dst src q (rust src.1.length src.2.length dst.1.length dst.2.length)) ↔
      ((267 < src.1.length ∨ 0 < src.2.length) ∧
       dst.1.length + src.1.length ≤ 1023 ∧ dst.2.length + src.2.length ≤ 4) ∧
      (if q then 67 else 62) ≤ g := by
  rw [distinguish,different hk hx hn hu]

theorem cost (a b : Bool) :
    min g (run g (AddressStore.finish dst src q a)).gas ≠ min g (run g (AddressStore.finish dst src q b)).gas ↔
      a ≠ b ∧ q = false ∧ 67 < g := by
  rw [capped,capped]
  cases a <;> cases b <;> cases q <;> simp [AddressStore.finish] <;> omega

#guard run 17 .overflow = ⟨18,2,none⟩
#guard run 18 .overflow = ⟨36,3,none⟩
#guard run 36 .overflow = ⟨62,4,none⟩
#guard run 62 .overflow = ⟨112,5,none⟩
#guard run 111 .overflow = ⟨112,5,none⟩
#guard run 112 .overflow = ⟨112,4,some .overflow⟩
#guard run 66 (.restored ([],[]) ([],[])) = ⟨67,5,none⟩

#print axioms exhausted
#print axioms capped
#print axioms distinguish
#print axioms observed
#print axioms cost
end Machine.AddressBudget
