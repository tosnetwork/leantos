import Bounce
namespace Accumulate

abbrev B : Int := 4503599627370496
abbrev H : Int := 2251799813685248
def low (x : Int) := (x+H)%B-H
def carry (x : Int) := (x+H)/B

def make (n : Nat) : List Int :=
  if n < 2251799813685248 then [n] else
    [if n%4503599627370496 < 2251799813685248 then (n%4503599627370496 : Nat)
     else (n%4503599627370496 : Nat) - (4503599627370496 : Int),
     ((n/4503599627370496 + n/2251799813685248%2 : Nat) : Int)]

def value : List Int → Int
  | [] => 0
  | x::xs => x+B*value xs

def add : List Int → List Int → List Int
  | [],ys => ys
  | x::xs,[] => x::xs
  | x::xs,y::ys => (x+y)::add xs ys

def norm : List Int → Int → List Int
  | [],k => if k = 0 then [] else [k]
  | x::xs,k => low (x+k)::norm xs (carry (x+k))

theorem inject (n : Nat) : value (make n) = n := by
  unfold make
  split
  · simp [value]
  · simp only [value,B]
    split <;> omega

theorem balanced (n : Nat) (h : n < Bounce.W) :
    ∀ x ∈ make n, -H ≤ x ∧ x < H := by
  unfold make
  unfold Bounce.W at h
  split <;> simp only [List.mem_cons,List.not_mem_nil,or_false,H]
  · intro x hx; omega
  · split <;> intro x hx <;> omega

theorem sum (xs ys : List Int) : value (add xs ys) = value xs + value ys := by
  induction xs generalizing ys with
  | nil => simp [add,value]
  | cons x xs ih =>
    cases ys with
    | nil => simp [add,value]
    | cons y ys =>
      simp only [add,value,ih,B]
      omega

theorem carryValue (xs : List Int) (k : Int) :
    value (norm xs k) = value xs + k := by
  induction xs generalizing k with
  | nil => unfold norm; split <;> simp_all [value]
  | cons x xs ih =>
    simp only [norm,value,ih,low,carry,B,H]
    omega

theorem safeDigit (x y k : Int)
    (hx : -H ≤ x ∧ x < H) (hy : -H ≤ y ∧ y < H) (hk : -1 ≤ k ∧ k ≤ 1) :
    -(2^63) ≤ x+y+k+H ∧ x+y+k+H < 2^63 ∧
    -H ≤ low (x+y+k) ∧ low (x+y+k) < H ∧
    -1 ≤ carry (x+y+k) ∧ carry (x+y+k) ≤ 1 := by
  unfold low carry
  unfold H B at *
  omega

theorem limited (xs ys : List Int) (hx : xs.length ≤ 3) (hy : ys.length ≤ 3) (k : Int) :
    (norm (add xs ys) k).length ≤ 4 := by
  have n : ∀ l : List Int, ∀ z, (norm l z).length ≤ l.length+1 := by
    intro l
    induction l with
    | nil => intro z; unfold norm; split <;> simp
    | cons a l ih =>
      intro z
      simp only [norm,List.length_cons]
      have h := ih (carry (a+z))
      omega
  have a : ∀ l r : List Int, (add l r).length = max l.length r.length := by
    intro l
    induction l with
    | nil => simp [add]
    | cons b l ih =>
      intro r
      cases r with
      | nil => simp [add]
      | cons c r =>
        simp only [add,List.length_cons,ih]
        omega
  have h := n (add xs ys) k
  rw [a] at h
  omega

theorem trim (xs : List Int) : value (xs ++ [0]) = value xs := by
  induction xs <;> simp_all [value]

def collect (old : List Int) (r : Bounce.Result) :=
  norm (add old (make r.collected)) 0

theorem credit (old : List Int) (r : Bounce.Result) :
    value (collect old r) = value old + r.collected := by
  simp [collect,carryValue,sum,inject]

def valid (xs : List Int) := ∀ x ∈ xs, -H ≤ x ∧ x < H

theorem lanes (xs ys : List Int) (hx : valid xs) (hy : valid ys) :
    ∀ z ∈ add xs ys, -B ≤ z ∧ z ≤ B-2 := by
  induction xs generalizing ys with
  | nil =>
    intro z m
    have h := hy z m
    unfold H at h
    unfold B
    omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      intro z m
      have h := hx z m
      unfold H at h
      unfold B
      omega
    | cons y ys =>
      intro z m
      rcases List.mem_cons.mp m with e | e
      · have a := hx x (by simp)
        have b := hy y (by simp)
        unfold H at a b
        unfold B
        omega
      · exact ih ys (fun t m => hx t (by simp [m])) (fun t m => hy t (by simp [m])) z e

theorem normalized (xs : List Int) (k : Int) (hk : -1 ≤ k ∧ k ≤ 1)
    (h : ∀ z ∈ xs, -B ≤ z ∧ z ≤ B-2) : valid (norm xs k) := by
  induction xs generalizing k with
  | nil =>
    unfold norm valid H
    split <;> simp <;> omega
  | cons x xs ih =>
    have bound := h x (by simp)
    have edge : -1 ≤ carry (x+k) ∧ carry (x+k) ≤ 1 := by
      unfold B at bound
      unfold carry B H
      omega
    intro z m
    rcases List.mem_cons.mp m with e | e
    · unfold B at bound
      unfold low B H at e
      unfold H
      omega
    · exact ih _ edge (fun y a => h y (by simp [a])) z e

theorem capacity (xs : List Int) (h : valid xs) (small : xs.length ≤ 3)
    (r : Bounce.Result) (bound : r.collected < Bounce.W) :
    valid (collect xs r) ∧ (collect xs r).length ≤ 4 := by
  exact ⟨normalized _ 0 (by decide) (lanes _ _ h (balanced _ bound)),
    limited _ _ small (by unfold make; split <;> simp) 0⟩

theorem settle (old : List Int) {t f : Nat} (ht : t < Bounce.W) (hf : f ≤ 65536)
    (b sp rbp : Nat) :
    value (collect old (Bounce.arm t f b sp)) + (Bounce.arm t f b sp).remaining = value old + t ∧
    value (collect old (Bounce.x86 t f b rbp)) + (Bounce.x86 t f b rbp).remaining = value old + t := by
  have range : f < 4294967296 := by omega
  rw [Bounce.armIR,Bounce.x86IR,Bounce.irSpec ht range,Bounce.irSpec ht range,credit,credit]
  have a := Bounce.conserved ht hf b (sp+192)
  have b' := Bounce.conserved ht hf b (rbp-176)
  omega

end Accumulate
#print axioms Accumulate.inject
#print axioms Accumulate.balanced
#print axioms Accumulate.sum
#print axioms Accumulate.carryValue
#print axioms Accumulate.safeDigit
#print axioms Accumulate.limited
#print axioms Accumulate.trim
#print axioms Accumulate.credit
#print axioms Accumulate.settle
#print axioms Accumulate.lanes
#print axioms Accumulate.normalized
#print axioms Accumulate.capacity
