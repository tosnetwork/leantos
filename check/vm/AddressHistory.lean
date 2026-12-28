import AddressFollow

namespace Machine.AddressHistory
open AddressMarker AddressFollow

-- The exhausted VM reports the attempted total, including the paid prefix.
def argument (pre g : Nat) (q ok : Bool) : Option Nat :=
  let used := (meter g (charges q ok)).1
  if g < used then some (pre + used) else none

variable (pre g : Nat)

theorem beforeStore (q : Bool) (h : g < 62) :
    argument pre g q false = argument pre g q true := by
  by_cases a : g < 18
  · simp [argument,charges,meter,a]
  by_cases b : g-18 < 18
  · simp [argument,charges,meter,a,b]
  have c : g-18-18 < 26 := by omega
  simp [argument,charges,meter,a,b,c]

theorem quietPrefix (h : g < 80) :
    argument pre g true false = argument pre g true true := by
  by_cases a : g < 62
  · exact beforeStore pre g true a
  have b : ¬g < 18 := by omega
  have c : ¬g-18 < 18 := by omega
  have d : ¬g-18-18 < 26 := by omega
  have e : g-18-18-26 < 18 := by omega
  simp [argument,charges,meter,b,c,d,e]

theorem bound (cs : List Nat) : (meter g cs).1 ≤ cs.sum := by
  induction cs generalizing g with
  | nil => simp [meter]
  | cons c cs ih =>
    simp only [meter,List.sum_cons]
    split
    · simp
    · simpa using ih (g-c)

theorem strictGap (lo : 62 ≤ g) (hi : g < 111) :
    argument pre g false false ≠ argument pre g false true := by
  have b : ¬g < 18 := by omega
  have c : ¬g-18 < 18 := by omega
  have d : ¬g-18-18 < 26 := by omega
  have e : g-18-18-26 < 50 := by omega
  have f : argument pre g false false = some (pre+112) := by
    simp [argument,charges,meter,b,c,d,e,show g < 112 by omega]
  have h : (meter g (charges false true)).1 ≤ 111 := bound g _
  rw [f]
  simp only [argument]
  split <;> simp <;> omega

theorem hidden (price fee old marker : Nat) (base credit : Int) (q : Bool)
    (hp : 0 < price) (hd : old ≠ marker) :
    (next false old marker price fee pre g base credit q =
     next true old marker price fee pre g base credit q ∧
     argument pre g q false ≠ argument pre g q true) ↔
      (if q then g = 80 else 62 ≤ g ∧ g < 111) := by
  have h := eitherDiff price fee credit old marker pre g base q false true hp hd
  cases q
  · simp at h ⊢
    by_cases a : g < 62
    · rw [beforeStore pre g false a]; simp; omega
    by_cases b : g < 111
    · have := strictGap pre g (by omega) b
      grind
    grind
  · simp at h ⊢
    by_cases a : g < 80
    · rw [quietPrefix pre g a]; simp; omega
    by_cases b : g = 80
    · subst g
      simp [argument,charges,meter] at *
      grind
    grind

#guard argument 301 62 false false = some 413
#guard argument 301 62 false true = some 381
#guard argument 301 80 true false = none
#guard argument 301 80 true true = some 399

#print axioms beforeStore
#print axioms quietPrefix
#print axioms bound
#print axioms strictGap
#print axioms hidden
end Machine.AddressHistory
