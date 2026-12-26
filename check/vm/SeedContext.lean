import Machine

namespace SeedContext
open Machine.Digests
open Machine.Page (charge)

-- k selects RANDU256, RAND, SETRAND or ADDRAND in that order.
-- t classifies a present integer (0), missing operand (1) or wrong type (2).
-- n counts the inner tuple slots, m the outer ones.

-- The final 26 is the observation GETPARAM 6. RET is implicit.
def tariff (n m e : Nat) := if e = 0 then [26,n,m,26,5] else [26,50]
def cost (n m e : Nat) := if e = 0 then 57+n+m else 76

def stages (n m e g : Nat) :=
  if g < 26 then 26 else if e ≠ 0 then 76
  else if g < 26+n then 26+n else if g < 26+n+m then 26+n+m
  else if g < 52+n+m then 52+n+m else 57+n+m

theorem meter (n m e g : Nat) : charge g 0 (tariff n m e) = stages n m e g := by
  by_cases h : e = 0 <;> simp [tariff,charge,stages,h]
  all_goals split <;> try rfl
  all_goals repeat' first | omega | split

theorem affordable (n m e g : Nat) : g < stages n m e g ↔ g < cost n m e := by
  unfold stages cost
  repeat' first | omega | split

def decision (n m e g : Nat) := if g < stages n m e g then 14 else e

theorem statusDifference (n m g : Nat) :
    decision n m 0 g ≠ decision (n+1) m 0 g ↔ g = 57+n+m := by
  simp only [decision,affordable,cost,ite_true]
  split <;> split <;> omega

theorem gasDifference (g : Nat) :
    stages 18 1 0 g ≠ stages 19 1 0 g ↔ g ≥ 26 ∧ g ≠ 44 := by
  unfold stages
  repeat' first | omega | split

def profile (n m k s x t g : Nat) :=
  let e := error k x t
  let used := stages n m e g
  if g < used then (14,used,[used]) else if e ≠ 0 then (e,used,[0]) else (0,used,layout k s)

theorem fixedLengths (k s x t g : Nat) (hk : k < 4) (ht : t ≤ 2) :
    profile 18 1 k s x t g = run k s x t g := by
  have eq : setup k s t ++ [if k = 9 then 34 else 26] ++ costs k x t (error k x t) ++
      [if error k x t = 0 then 5 else 50] = tariff 18 1 (error k x t) := by
    by_cases h : t = 0
    · have neq : k ≠ 8 := by omega
      have ne9 : k ≠ 9 := by omega
      have ne5 : k ≠ 5 := by omega
      have ne7 : k ≠ 7 := by omega
      by_cases u : error k x t = 0 <;>
        simp only [setup,costs,tariff,neq,ne9,ne5,hk,u,false_and,
          ↓reduceIte,true_and] <;> subst t <;> simp [ne7]
    · have ne9 : k ≠ 9 := by omega
      have alt : t = 1 ∨ t = 2 := by omega
      rcases alt with rfl|rfl <;> simp [setup,costs,ne9,error,tariff]
  simp only [profile,run,eq,meter]

theorem scaleShift (x : Int) (y : Nat) :
    ((y : Int) * x) >>> 256 = scale x y := by
  simp [Int.shiftRight_eq_div_pow,scale,Int.mul_comm]

theorem scaleRange (x : Int) (y : Nat) (hy : y < 2^256) :
    min 0 x ≤ scale x y ∧ scale x y ≤ max 0 x := by
  have h : (y : Int) < 2^256 := by omega
  have d : (0 : Int) < 2^256 := by decide
  unfold scale
  constructor
  · rw [Int.le_ediv_iff_mul_le d]
    by_cases k : x ≤ 0
    · rw [Int.min_eq_right k]
      exact Int.mul_le_mul_of_nonpos_left k (by omega)
    · rw [Int.min_eq_left (by omega),Int.zero_mul]
      exact Int.mul_nonneg (by omega) (by omega)
  · suffices x * (y : Int) / 2^256 < max 0 x + 1 by omega
    rw [Int.ediv_lt_iff_lt_mul d,Int.add_mul,Int.one_mul]
    by_cases k : x ≤ 0
    · rw [Int.max_eq_left k,Int.zero_mul]
      have a := Int.mul_le_mul_of_nonneg_right k (Int.natCast_nonneg y)
      rw [Int.zero_mul] at a
      omega
    · rw [Int.max_eq_right (by omega)]
      have a := Int.mul_lt_mul_of_pos_left h (show 0 < x by omega)
      omega

-- The decoded inner tuple has a seed slot. Other entries remain opaque.
structure Context (α : Type) where
  inner : List α
  extra : List α
  enough : 6 < inner.length

def change (c : Context α) (seed : α) : Context α :=
  ⟨c.inner.set 6 seed,c.extra,by simpa using c.enough⟩

theorem saved (c : Context α) (seed : α) :
    let d := change c seed
    d.inner.length = c.inner.length ∧ d.extra = c.extra ∧ d.inner[6]? = some seed ∧
    ∀ i, 6 ≠ i → d.inner[i]? = c.inner[i]? :=
  ⟨List.length_set,rfl,List.getElem?_set_self c.enough,fun _ h => List.getElem?_set_ne h⟩

def result (k t : Nat) (arg : Int) : Nat :=
  if t = 1 then 2 else if t = 2 then 7
  else if (k = 2 ∨ k = 3) ∧ (arg < 0 ∨ arg ≥ 2^256) then 5 else 0

theorem codes (k x t : Nat) (arg : Int) (hk : k < 4)
    (hx : x ≥ 4 ↔ arg < 0 ∨ arg ≥ 2^256) : result k t arg = error k x t := by
  have h : ¬ (k = 6 ∨ k = 7) := by omega
  simp [result,error,h,hx]

-- hi and lo are the two SHA-512 halves. mixed is the SHA-256 output.
-- All three words come from outside this model.
def payload (k : Nat) (arg : Int) (hi lo mixed : Nat) : List Int :=
  if k = 0 then [lo,hi] else if k = 1 then [scale arg lo,hi]
  else if k = 2 then [arg] else [mixed]

def runSeed (n m k t g : Nat) (arg : Int) (hi lo mixed : Nat) :=
  let e := result k t arg
  let z := stages n m e g
  if g < z then ((-14 : Int),z,[(z : Int)])
  else if e ≠ 0 then ((e : Int),z,[0])
  else (0,z,payload k arg hi lo mixed)

theorem gasExit (n m k t g : Nat) (arg : Int) (hi lo mixed : Nat) :
    (runSeed n m k t g arg hi lo mixed).1 = -14 ↔ g < cost n m (result k t arg) := by
  simp only [runSeed,affordable]
  split
  · simp_all
  · split <;> simp_all

-- A decoded integer slot uses some integer; unrelated slots may be opaque.
def updated (k : Nat) (arg : Int) (hi mixed : Nat) :=
  if k < 2 then (hi : Int) else if k = 2 then arg else (mixed : Int)
def top (k : Nat) (arg : Int) (lo : Nat) :=
  if k = 0 then [(lo : Int)] else if k = 1 then [((lo : Int) * arg) >>> 256] else []

def readback (c : Context (Option Int)) (k : Nat) (arg : Int) (hi lo mixed : Nat) :=
  let d := change c (some (updated k arg hi mixed))
  (top k arg lo ++ (d.inner[6]?.join).toList,d)

theorem observe (c : Context (Option Int)) (k : Nat) (arg : Int) (hi lo mixed : Nat) :
    let r := readback c k arg hi lo mixed
    r.1 = payload k arg hi lo mixed ∧ r.2.extra = c.extra ∧
    r.2.inner.length = c.inner.length ∧
    r.2.inner[6]? = some (some (updated k arg hi mixed)) ∧
    ∀ i, 6 ≠ i → r.2.inner[i]? = c.inner[i]? := by
  obtain ⟨len,tail,seed,other⟩ := saved c (some (updated k arg hi mixed))
  refine ⟨?_,tail,len,seed,other⟩
  simp only [readback,seed]
  simp only [top,updated,payload,scaleShift]
  cases k with
  | zero => rfl
  | succ u => cases u with
    | zero => rfl
    | succ x =>
      simp only [Nat.succ_ne_zero, Nat.succ.injEq, ↓reduceIte,
        show ¬ x+2 < 2 by omega]
      split <;> rfl

def execute (c : Context (Option Int)) (k t g : Nat) (arg : Int) (hi lo mixed : Nat) :=
  let e := result k t arg
  let paid := charge g 0 (tariff c.inner.length (c.extra.length+1) e)
  if g < paid then ((-14 : Int),paid,[(paid : Int)])
  else if e ≠ 0 then ((e : Int),paid,[0])
  else (0,paid,(readback c k arg hi lo mixed).1)

theorem complete (c : Context (Option Int)) (k t g : Nat) (arg : Int) (hi lo mixed : Nat) :
    execute c k t g arg hi lo mixed =
      runSeed c.inner.length (c.extra.length+1) k t g arg hi lo mixed := by
  simp only [execute,runSeed,meter,(observe c k arg hi lo mixed).1]

theorem published (c : Context (Option Int)) (k t g : Nat) (arg : Int) (hi lo mixed : Nat) :
    (execute c k t g arg hi lo mixed).1 = 0 ↔
      result k t arg = 0 ∧ 58+c.inner.length+c.extra.length ≤ g := by
  rw [complete]
  simp only [runSeed,affordable,cost]
  by_cases h : result k t arg = 0
  · simp [h]; split <;> simp_all <;> omega
  · simp [h]; split <;> simp_all

theorem context76 :
    runSeed 18 1 2 0 76 17 0 0 0 = (0,76,[17]) ∧
    runSeed 19 1 2 0 76 17 0 0 0 = (-14,77,[77]) := by decide
theorem outer45 :
    runSeed 18 1 2 0 45 17 0 0 0 = (-14,71,[71]) ∧
    runSeed 18 2 2 0 45 17 0 0 0 = (-14,46,[46]) := by decide
theorem negativeExample :
    runSeed 19 1 1 0 77 (-1) 7 1 0 = (0,77,[-1,7]) := by decide
theorem refusal :
    runSeed 19 1 2 0 76 (-1) 7 1 0 = (5,76,[0]) ∧
    runSeed 19 1 2 0 75 (-1) 7 1 0 = (-14,76,[76]) := by decide

end SeedContext
#print axioms SeedContext.meter
#print axioms SeedContext.affordable
#print axioms SeedContext.statusDifference
#print axioms SeedContext.gasDifference
#print axioms SeedContext.fixedLengths
#print axioms SeedContext.scaleShift
#print axioms SeedContext.scaleRange
#print axioms SeedContext.saved
#print axioms SeedContext.codes
#print axioms SeedContext.gasExit
#print axioms SeedContext.observe
#print axioms SeedContext.complete
#print axioms SeedContext.published
#print axioms SeedContext.context76
#print axioms SeedContext.outer45
#print axioms SeedContext.negativeExample
#print axioms SeedContext.refusal

namespace SeedContext
namespace Writes

open Machine.Page (charge)

-- SETRAND accepts a tuple even when slot six does not exist yet.
def extend (xs : List (Option α)) := xs ++ List.replicate (7-xs.length) none

theorem length (xs : List (Option α)) : (extend xs).length = max 7 xs.length := by
  simp [extend]
  omega

theorem slot (xs : List (Option α)) (i : Nat) (h : i < max 7 xs.length) :
    (extend xs)[i]? = some (xs[i]?.join) := by
  by_cases k : i < xs.length
  · rw [extend,List.getElem?_append_left k,List.getElem?_eq_getElem k]
    rfl
  · rw [extend,List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega : xs.length ≤ i)]
    simp [show i-xs.length < 7-xs.length by omega]

def start (xs ys : List (Option α)) : Context (Option α) :=
  ⟨extend xs,ys,by rw [length]; omega⟩

theorem existing (c : Context (Option α)) : start c.inner c.extra = c := by
  have h : 7-c.inner.length = 0 := by have := c.enough; omega
  simp [start,extend,h]

theorem replace (c : Context (Option α)) (x y : α) :
    change (change c (some x)) (some y) = change c (some y) := by
  simp [change]

def applyAll (c : Context (Option α)) (values : List α) :=
  values.foldl (fun t x => change t (some x)) c

theorem last (c : Context (Option α)) (values : List α) (z : α) :
    applyAll c (values ++ [z]) = change c (some z) := by
  induction values generalizing c with
  | nil => rfl
  | cons x xs ih => exact (ih (change c (some x))).trans (replace c x z)

theorem read (xs ys : List (Option α)) (values : List α) (z : α) :
    let c := applyAll (start xs ys) (values ++ [z])
    c.inner.length = max 7 xs.length ∧ c.extra = ys ∧ c.inner[6]? = some (some z) ∧
      ∀ i, i < max 7 xs.length → 6 ≠ i → c.inner[i]? = some (xs[i]?.join) := by
  rw [last]
  obtain ⟨len,extra,seed,rest⟩ := saved (start xs ys) (some z)
  exact ⟨len.trans (length xs),extra,seed,fun i hi h => (rest i h).trans (slot xs i hi)⟩

-- The outer tuple contains the parameter tuple plus m other entries.
-- Either GETPARAM 6 or PUSH c7 observes the final update before RET.
def charges (n m : Nat) : Nat → List Nat
  | 0 => [26,5]
  | k+1 => 26 :: max 7 n :: (m+1) :: charges (max 7 n) m k

theorem stable (n m k : Nat) : charges (max 7 n) m k = charges n m k := by
  cases k <;> simp [charges,show max 7 (max 7 n) = max 7 n by omega]

theorem single (n m : Nat) : charges n m 1 = tariff (max 7 n) (m+1) 0 := by rfl

theorem total (n m k : Nat) :
    (charges n m k).sum = k*(27+max 7 n+m)+31 := by
  induction k with
  | zero => simp [charges]
  | succ k ih => rw [charges,stable]; simp only [List.sum_cons,ih,Nat.succ_mul]; omega

theorem threshold (g u : Nat) (fees : List Nat) :
    g < charge g u fees ↔ g < u+fees.sum := by
  induction fees generalizing u with
  | nil => simp [charge]
  | cons a xs ih =>
    rw [charge,List.sum_cons]
    split
    · omega
    · rw [ih]; omega

theorem paid (g u : Nat) (fees : List Nat) (ok : u+fees.sum ≤ g) :
    charge g u fees = u+fees.sum := by
  induction fees generalizing u with
  | nil => simp [charge]
  | cons a xs ih =>
    rw [List.sum_cons] at ok ⊢
    rw [charge,ite_eq_right (by omega),ih _ (by omega)]
    omega

theorem unpaid (g u : Nat) (fees : List Nat) (hu : u ≤ g) (low : g < u+fees.sum) :
    ∃ before f after, fees = before ++ f :: after ∧ u+before.sum ≤ g ∧
      g < u+before.sum+f ∧ charge g u fees = u+before.sum+f := by
  induction fees generalizing u with
  | nil => simp at low; omega
  | cons a xs ih =>
    rw [List.sum_cons] at low
    by_cases h : g < u+a
    · exact ⟨[],a,xs,rfl,by simp [hu],by simpa,by simp [charge,h]⟩
    obtain ⟨b,f,d,e,ok,lt,eq⟩ := ih (u+a) (by omega) (by omega)
    refine ⟨a::b,f,d,by simp [e],?_,?_,?_⟩
    all_goals simp only [List.sum_cons,charge,ite_eq_right h,eq]; omega

theorem affordable (n m k g : Nat) :
    charge g 0 (charges n m k) ≤ g ↔ k*(27+max 7 n+m)+31 ≤ g := by
  rw [← Nat.not_lt,threshold,total,Nat.zero_add,Nat.not_lt]

theorem short (n m k g : Nat) (h : n ≤ 7) :
    charge g 0 (charges n m k) = charge g 0 (charges 7 m k) := by
  rw [← stable n m k,Nat.max_eq_left h]

-- Only completed programs expose c7 here. Exhaustion exposes gas instead.
def execute (xs ys : List (Option α)) (values : List α) (z : α) (g : Nat) :=
  let used := charge g 0 (charges xs.length ys.length (values.length+1))
  (used, if used ≤ g then some (applyAll (start xs ys) (values ++ [z])) else none)

theorem complete (xs ys : List (Option α)) (values : List α) (z : α) (g : Nat) :
    let k := values.length+1
    let cost := k*(27+max 7 xs.length+ys.length)+31
    let r := execute xs ys values z g
    (g < cost → r.2 = none ∧ g < r.1) ∧
    (cost ≤ g → r.1 = cost ∧ ∃ c, r.2 = some c ∧
      c.inner[6]? = some (some z) ∧ c.extra = ys ∧
      c.inner.length = max 7 xs.length ∧
      ∀ i, i < max 7 xs.length → 6 ≠ i → c.inner[i]? = some (xs[i]?.join)) := by
  obtain ⟨len,extra,seed,rest⟩ := read xs ys values z
  simp only [execute,affordable]
  constructor
  · intro low
    exact ⟨ite_eq_right (by omega),by rw [threshold,total]; omega⟩
  · intro ok
    refine ⟨?_,_,ite_eq_left ok,seed,extra,len,rest⟩
    rw [paid _ _ _ (by rw [total]; omega),total,Nat.zero_add]

theorem bound (n m k : Nat) (hn : n ≤ 255) (hm : m < 255) :
    (charges n m k).sum ≤ k*536+31 := by
  rw [total]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) _

theorem tight (k : Nat) : (charges 255 254 k).sum = k*536+31 := by rw [total]; rfl

end Writes
end SeedContext
#print axioms SeedContext.Writes.length
#print axioms SeedContext.Writes.slot
#print axioms SeedContext.Writes.existing
#print axioms SeedContext.Writes.replace
#print axioms SeedContext.Writes.last
#print axioms SeedContext.Writes.read
#print axioms SeedContext.Writes.stable
#print axioms SeedContext.Writes.single
#print axioms SeedContext.Writes.total
#print axioms SeedContext.Writes.threshold
#print axioms SeedContext.Writes.paid
#print axioms SeedContext.Writes.unpaid
#print axioms SeedContext.Writes.affordable
#print axioms SeedContext.Writes.short
#print axioms SeedContext.Writes.complete
#print axioms SeedContext.Writes.bound
#print axioms SeedContext.Writes.tight
