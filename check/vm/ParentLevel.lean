import Machine

namespace Machine.Metadata

private theorem pairFacts : ∀ a b : Fin 8,
    (a.val ||| b.val) < 8 ∧
    level (a.val ||| b.val) = max (level a.val) (level b.val) ∧
    rank a.val 3 ≤ rank (a.val ||| b.val) 3 ∧
    rank b.val 3 ≤ rank (a.val ||| b.val) 3 ∧
    (rank a.val 3 = rank (a.val ||| b.val) 3 ↔ a.val = (a.val ||| b.val)) ∧
    (rank b.val 3 = rank (a.val ||| b.val) 3 ↔ b.val = (a.val ||| b.val)) := by decide

def parentMask : List (Fin 8) → Fin 8
  | [] => 0
  | a :: xs => ⟨a.val ||| (parentMask xs).val, (pairFacts a (parentMask xs)).1⟩

def childMax (f : Nat → Nat) : List (Fin 8) → Nat
  | [] => 0
  | a :: xs => max (f a.val) (childMax f xs)

theorem parentWidth (xs : List (Fin 8)) :
    level (parentMask xs).val = childMax level xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [childMax, ← ih]
    exact (pairFacts a (parentMask xs)).2.1

theorem slotBound (xs : List (Fin 8)) :
    childMax (fun m => rank m 3) xs ≤ rank (parentMask xs).val 3 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨_,_,ha,hb,_⟩ := pairFacts a (parentMask xs)
    exact Nat.max_le.mpr ⟨ha, Nat.le_trans ih hb⟩

theorem slotExact (xs : List (Fin 8)) :
    childMax (fun m => rank m 3) xs = rank (parentMask xs).val 3 ↔
      xs = [] ∨ parentMask xs ∈ xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    obtain ⟨_,_,ha,hb,ea,eb⟩ := pairFacts a (parentMask xs)
    have bound := slotBound xs
    have left : rank a.val 3 = rank (parentMask (a :: xs)).val 3 ↔
        a = parentMask (a :: xs) := by rw [Fin.ext_iff]; exact ea
    have right : rank (parentMask xs).val 3 = rank (parentMask (a :: xs)).val 3 ↔
        parentMask xs = parentMask (a :: xs) := by rw [Fin.ext_iff]; exact eb
    simp only [childMax,List.cons_ne_nil,false_or,List.mem_cons]
    change rank a.val 3 ≤ rank (parentMask (a :: xs)).val 3 at ha
    change rank (parentMask xs).val 3 ≤ rank (parentMask (a :: xs)).val 3 at hb
    constructor
    · intro h
      by_cases l : a = parentMask (a :: xs)
      · exact .inl l.symm
      have ne := mt left.mp l
      have eq := right.mp (by omega)
      have mem := ih.mp (by omega)
      rcases mem with rfl | mem
      · simp [childMax] at h
        exact False.elim (ne h)
      · exact .inr (eq ▸ mem)
    · rintro (l | mem)
      · have := left.mpr l.symm
        omega
      · have aux : ∀ (ys : List (Fin 8)) (b : Fin 8), b ∈ ys →
            rank b.val 3 ≤ childMax (fun m => rank m 3) ys := by
          intro ys
          induction ys with
          | nil => simp
          | cons c ys ind =>
            intro b h
            rcases List.mem_cons.mp h with rfl | h
            · exact Nat.le_max_left _ _
            · exact Nat.le_trans (ind b h) (Nat.le_max_right _ _)
        have := aux xs _ mem
        omega

theorem parentStep (xs : List (Fin 8)) (t : Nat) (ds slots : List Nat) :
    step 0x66 3 t (parentMask xs).val ds slots = (0,[childMax level xs]) ∧
    step 0x67 3 t (parentMask xs).val ds slots = (0,[(parentMask xs).val]) := by
  simp [step,parentWidth]

theorem sparseParent (xs : List (Fin 8)) :
    let m := (parentMask xs).val
    level m ≠ rank m 3 ↔ m = 2 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by
  have all : ∀ a : Fin 8, level a.val ≠ rank a.val 3 ↔
      a.val = 2 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 := by decide
  exact all (parentMask xs)

#guard (parentMask [1,2]).val = 3
#guard (parentMask [4,4,0,4]).val = 4
#guard childMax level [] = 0

#print axioms parentWidth
#print axioms slotBound
#print axioms slotExact
#print axioms parentStep
#print axioms sparseParent
end Machine.Metadata
