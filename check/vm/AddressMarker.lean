import AddressStore

namespace Machine.AddressMarker
open AddressStore

-- Total attempted gas and number of steps, including the exhaustion step.
def meter (g : Nat) : List Nat → Nat × Nat
  | [] => (0,0)
  | c :: cs =>
    if g < c then (c,2)
    else let rest := meter (g-c) cs
         (c + rest.1, 1 + rest.2)

theorem enough (g : Nat) (cs : List Nat) :
    (meter g cs).1 ≤ g ↔ cs.sum ≤ g := by
  induction cs generalizing g with
  | nil => simp [meter]
  | cons c cs ih =>
    simp only [meter,List.sum_cons]
    split
    · simp; omega
    · have := ih (g-c)
      simp only
      omega

theorem capped (g : Nat) (cs : List Nat) :
    min g (meter g cs).1 = min g cs.sum := by
  induction cs generalizing g with
  | nil => simp [meter]
  | cons c cs ih =>
    simp only [meter,List.sum_cons]
    split
    · simp; omega
    · have := ih (g-c)
      simp only
      omega

-- Quiet failure takes IFRET. Successful stores push a constant reference
-- and pop it into C4 before returning. Strict overflow pays exception gas.
def charges (q ok : Bool) :=
  [18,18,26] ++ if ok then (if q then [18] else []) ++ [18,26,5]
                else if q then [18] else [50]

inductive State where
  | discarded
  | original
  | marker
  deriving DecidableEq

def state (g : Nat) (q ok : Bool) :=
  if (meter g (charges q ok)).1 > g then State.discarded
  else if ok then State.marker else if q then State.original else State.discarded

theorem marked (g : Nat) (q ok : Bool) :
    state g q ok = .marker ↔ ok = true ∧ (if q then 129 else 111) ≤ g := by
  unfold state
  simp only [gt_iff_lt,← Nat.not_le,enough]
  cases q <;> cases ok <;> simp [charges] <;> split <;> simp_all

theorem retained (g : Nat) (q ok : Bool) :
    state g q ok = .original ↔ ok = false ∧ q = true ∧ 80 ≤ g := by
  unfold state
  simp only [gt_iff_lt,← Nat.not_le,enough]
  cases q <;> cases ok <;> simp [charges] <;> split <;> simp_all

theorem cost (g : Nat) (q a b : Bool) :
    min g (meter g (charges q a)).1 ≠ min g (meter g (charges q b)).1 ↔
      a ≠ b ∧ (if q then 80 else 111) < g := by
  rw [capped,capped]
  cases q <;> cases a <;> cases b <;> simp [charges] <;> omega

theorem visible (g : Nat) (q a b : Bool) :
    state g q a ≠ state g q b ↔ a ≠ b ∧ (if q then 80 else 111) ≤ g := by
  unfold state
  simp only [gt_iff_lt,← Nat.not_le,enough]
  cases q <;> cases a <;> cases b <;> simp [charges] <;>
    split <;> (try simp) <;> try omega
  all_goals split <;> simp <;> omega

theorem divergence {k x n r b u : Nat} (hk : 12 ≤ k) (hx : x < 256)
    (hn : 267 ≤ n) (hu : u ≤ 4) (g : Nat) (q : Bool) :
    state g q (cpp k x n r b) ≠ state g q (rust n r b u) ↔
      ((267 < n ∨ 0 < r) ∧ b+n ≤ 1023 ∧ u+r ≤ 4) ∧
      (if q then 80 else 111) ≤ g := by
  rw [visible,different hk hx hn hu]

#print axioms visible
#print axioms divergence

#guard meter 106 (charges false true) = (111,7)
#guard state 110 false true = .discarded
#guard state 111 false true = .marker
#guard state 112 false false = .discarded
#guard state 79 true false = .discarded
#guard state 80 true false = .original
#guard state 128 true true = .discarded
#guard state 129 true true = .marker

#print axioms enough
#print axioms capped
#print axioms marked
#print axioms retained
#print axioms cost
end Machine.AddressMarker
