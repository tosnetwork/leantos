import IntegerPriority

namespace Machine.IntegerDispatch
open IntegerStore IntegerPriority

def ready (k tag t : Nat) := decide (
  t ≠ 261 ∧ ¬(tag < 2 ∨ tag = 6) ∧ ¬(k < 8 ∧ t = 0) ∧
  ¬(k < 8 ∧ (t < 2 ∨ t > 259-k%2)) ∧ ¬(tag = 3 ∨ tag = 4))

def quiet (k : Nat) := decide (k < 16 ∧ k%8 ≥ 4)
def rev (k : Nat) := decide (k < 16 ∧ k%4 ≥ 2)
def little (k : Nat) := decide (40 ≤ k ∧ k ≤ 43)
def signed (k : Nat) := decide (k%2 = 0)

-- Keep decode and operand faults common to both policies.
def alternative (k tag n t : Nat) (x : Int) :=
  if ready k tag t then
    valueFirst (quiet k) (rev k) (little k) (signed k) (tag == 5) n (IntegerStore.width k t) x
  else step k tag n t x

def costs (k tag t : Nat) :=
  setup k tag t ++ [if 8 ≤ k ∧ k < 16 then 34 else 26]

def execute (k g tag n t : Nat) (x : Int) :=
  report g (costs k tag t) (alternative k tag n t x)

variable (k g tag n t : Nat) (x : Int)

theorem dispatch (h : ready k tag t = true) :
    step k tag n t x =
      write (quiet k) (rev k) (little k) (signed k) (tag == 5) n (IntegerStore.width k t) x := by
  simp only [ready,decide_eq_true_eq] at h
  obtain ⟨a,b,c,d,e⟩ := h
  simp only [step,ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right d,ite_eq_right e]
  rfl

theorem status :
    (step k tag n t x).1 = 0 ↔ (alternative k tag n t x).1 = 0 := by
  unfold alternative
  split
  · rename_i h
    rw [dispatch k tag n t x h]
    exact sameSuccess ..
  · rfl

theorem original :
    run k g tag n t x = report g (costs k tag t) (step k tag n t x) := by
  simp [run,report,costs]

theorem exactGap :
    run k g tag n t x ≠ execute k g tag n t x ↔
      (ready k tag t = true ∧
        ((tag = 5 ∧ quiet k = false) ∨
          (1023 < n + IntegerStore.width k t ∧ (tag = 5 ∨ ¬Bits.fits (signed k) (IntegerStore.width k t) x)))) ∧
      (costs k tag t).sum + (if (step k tag n t x).1 = 0 then 5 else 50) ≤ g := by
  rw [original,execute,visible _ _ _ _ (status k tag n t x)]
  simp only [← status k tag n t x]
  by_cases h : ready k tag t = true
  · simp only [alternative,h,ite_true,dispatch k tag n t x h,different,beq_iff_eq,true_and]
  · simp [alternative,h]

#guard !ready 0 2 0
#guard !ready 1 2 259
#guard !ready 202 2 261
#guard !ready 0 4 2
#guard ready 0 2 259
#guard execute 202 112 2 1023 3 2 = (5,112,[0])
#guard execute 202 111 2 1023 3 2 = (14,112,[112])
#guard execute 202 67 2 1022 3 0 = (0,67,[0,0])

#print axioms dispatch
#print axioms status
#print axioms original
#print axioms exactGap
end Machine.IntegerDispatch
