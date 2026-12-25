import Pair
namespace Bridge
open Pair
open Machine.Page (charge)

-- The replay wire uses literal charges or 65536 + a one-based cell index.
def valid (p : Plan) := ∀ x ∈ p, -208 ≤ x ∧ x ≤ 20000 ∧ x ≠ 0
def token (x : Int) := if x < 0 then 65536 + x.natAbs else x.toNat
abbrev Table := List Bool
def blank : Table := List.replicate 209 false
def agrees (t : Table) (seen : Plan) :=
  t.length = 209 ∧ ∀ x : Int, -208 ≤ x → x < 0 →
    t[x.natAbs]? = some (decide (x ∈ seen))

def warm (t : Table) (w : Nat) := decide (65536 < w) && t[w-65536]?.getD false
def touch (t : Table) (w : Nat) :=
  if 65536 < w then t.set (w-65536) true else t
def rate (t : Table) (w : Nat) :=
  if w < 65536 then w else if warm t w then 25 else 100

theorem empty : agrees blank [] := by
  refine ⟨List.length_replicate, ?_⟩
  intro x h n
  rw [blank,List.getElem?_replicate_of_lt (by omega)]; rfl

theorem bounds (x : Int) (ok : -208 ≤ x ∧ x ≤ 20000 ∧ x ≠ 0) :
    (0 < token x ∧ token x ≤ 20000) ∨
    (65536 < token x ∧ token x ≤ 65744 ∧ token x - 65536 < 209) := by
  unfold token; split <;> omega

theorem observed (t : Table) (seen : Plan) (h : agrees t seen)
    (x : Int) (ok : -208 ≤ x ∧ x ≤ 20000 ∧ x ≠ 0) :
    warm t (token x) = hit seen x ∧ rate t (token x) = fee seen x := by
  by_cases neg : x < 0
  · have nn : 65536 < 65536 + x.natAbs := by omega
    have nn' : ¬ 65536 + x.natAbs < 65536 := by omega
    simp [warm,token,neg,nn,nn',rate,hit,fee,h.2 x ok.1 neg]
  · have lt : x.toNat < 65536 := by omega
    simp [warm,token,neg,lt,show ¬ 65536 < x.toNat by omega,rate,hit,fee]

theorem updated (t : Table) (seen : Plan) (h : agrees t seen)
    (x : Int) (ok : -208 ≤ x ∧ x ≤ 20000 ∧ x ≠ 0) :
    agrees (touch t (token x)) (x::seen) := by
  refine ⟨by simp [touch]; split <;> simp [h.1], ?_⟩
  intro y lo neg
  by_cases n : x < 0
  · have nn : 65536 < 65536 + x.natAbs := by omega
    simp only [touch,token,n,ite_true,nn,Nat.add_sub_cancel_left]
    by_cases e : x = y
    · subst y
      simp [show x.natAbs < t.length by have := h.1;omega]
    · have ne : x.natAbs ≠ y.natAbs := by omega
      simp [List.getElem?_set_ne ne,h.2 y lo neg,Ne.symm e]
  · simp [touch,token,n,show ¬ 65536 < x.toNat by omega,h.2 y lo neg,show y ≠ x by omega]

structure Trace where
  costs : List Nat
  finalTable : Table
  count : Nat

def trace (t : Table) : List Nat → Trace
  | [] => ⟨[],t,0⟩
  | w::ws =>
    let r := trace (touch t w) ws
    ⟨rate t w :: r.costs, r.finalTable, (if warm t w then 1 else 0) + r.count⟩

-- No clean-plan hypothesis. Repeated reads within either plan are allowed.
theorem dynamic (p seen : Plan) (t : Table) (ok : valid p) (h : agrees t seen) :
    let r := trace t (p.map token)
    r.costs = walk seen p ∧ agrees r.finalTable (p ++ seen) ∧
    r.costs.sum + 75 * r.count = (charges [] p).sum := by
  induction p generalizing seen t with
  | nil => simpa [trace,walk,charges] using h
  | cons x xs ih =>
    have hx := ok x (by simp)
    have tail : valid xs := fun y hy => ok y (by simp [hy])
    have next := ih (x::seen) _ tail (updated t seen h x hx)
    dsimp only at next
    simp only [List.map_cons,trace,walk,List.sum_cons,(observed t seen h x hx).1,
      (observed t seen h x hx).2]
    refine ⟨by rw [next.1], ⟨next.2.1.1, ?_⟩, ?_⟩
    · intro y lo neg
      rw [next.2.1.2 y lo neg]
      simp [or_left_comm]
    · have total := next.2.2
      simp only [charges,List.map_cons,List.sum_cons] at *
      by_cases n : x < 0
      · by_cases e : x ∈ seen <;> simp [fee,hit,n,e] <;> omega
      · simp [fee,hit,n]; omega

theorem unique (p seen : Plan) (t : Table) (ok : valid p)
    (h : agrees t seen) (one : clean p) :
    let r := trace t (p.map token)
    r.costs = charges seen p ∧ r.count = hits seen p ∧ agrees r.finalTable (p ++ seen) := by
  have d := dynamic p seen t ok h
  dsimp only at *
  rw [fresh _ _ one] at d
  refine ⟨d.1,?_,d.2.1⟩
  have a := d.2.2
  rw [d.1] at a
  have b := rebate seen p
  omega

abbrev Meter := Nat × Nat
def advance (g k : Nat) (s : Meter) (c : Nat) : Meter :=
  if g < s.1 then s else (s.1+c,k)
def phase (g k : Nat) (s : Meter) (cs : List Nat) := cs.foldl (advance g k) s
def guardFee (g u : Nat) (xs : List Nat) :=
  if g < u then u else charge g u xs

theorem stepFee (g u c : Nat) (cs : List Nat) :
    guardFee g u (c::cs) = guardFee g (if g < u then u else u+c) cs := by
  unfold guardFee
  by_cases low : g < u <;> simp [low,charge]

theorem concatFee (g u : Nat) (a b : List Nat) :
    guardFee g u (a ++ b) = guardFee g (guardFee g u a) b := by
  induction a generalizing u with
  | nil => simp [guardFee,charge]
  | cons c cs ih => rw [List.cons_append,stepFee,stepFee g u c cs,ih]

theorem frozen (g k : Nat) (s : Meter) (cs : List Nat) (low : g < s.1) :
    phase g k s cs = s := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simpa [phase,advance,low] using ih

theorem snapshot (g k : Nat) (s : Meter) (c : Nat) (cs : List Nat) :
    phase g k s (c::cs) =
      (guardFee g s.1 (c::cs),if g < s.1 then s.2 else k) := by
  induction cs generalizing s c with
  | nil => simp [phase,advance,guardFee,charge]; split <;> simp_all
  | cons d ds ih =>
    by_cases low : g < s.1
    · rw [frozen _ _ _ _ low]
      simp [guardFee,low]
    · rw [stepFee,ite_eq_right_iff.mpr (by simp [low])]
      change phase g k (advance g k s c) (d::ds) = _
      rw [ih]; simp [advance,low]

def four (g : Nat) (a b : List Nat) :=
  let p := phase g 2 (0,0) (34::a)
  let q := phase g 3 p [26]
  let r := phase g 4 q (34::b)
  phase g 5 r [5]

def finish (g : Nat) (s : Meter) :=
  if g < s.1 then (14,s.1,s.2) else (0,s.1,4)

theorem over (g : Nat) (xs : List Nat) :
    g < guardFee g 0 xs ↔ g < xs.sum := by
  rw [guardFee,ite_eq_right (by omega),← Nat.not_le,covered,Nat.zero_add,Nat.not_le]

theorem classify (g : Nat) (a b : List Nat) :
    let used := charge g 0 ((34::a) ++ [26] ++ (34::b) ++ [5])
    finish g (four g a b) =
      if g < used then (14, used,
        if g < 34+a.sum then 2 else if g < 34+a.sum+26 then 3
        else if g < 34+a.sum+26+(34+b.sum) then 4 else 5)
      else (0,used,4) := by
  simp only [finish,four,snapshot,← concatFee,over,List.sum_append,List.sum_cons,List.sum_nil]
  simp only [guardFee, Nat.not_lt_zero,ite_false]
  have h := covered g 0 ((34::a) ++ [26] ++ (34::b) ++ [5])
  simp only [List.sum_append,List.sum_cons,List.sum_nil] at h
  repeat' first | rfl | omega | split

theorem onPlans (g : Nat) (a b : Plan) :
    finish g (four g (charges [] a) (charges a b)) = result a b g := by
  rw [classify]
  have h : ((34::charges [] a) ++ [26] ++ (34::charges a b) ++ [5]) = series a b := by
    simp [series]
  have k : 34+(charges [] a).sum+26+(34+(charges a b).sum) = cost a b - 5 := by
    simp [cost,series];omega
  rw [result,h,k]

def observe (g : Nat) (t : Table) (a b : List Nat) :=
  let r := trace t a
  let s := trace r.finalTable b
  (finish g (four g r.costs s.costs),r.count+s.count,s.finalTable)

-- Arbitrary initial histories and arbitrary patterns of repeated reads.
theorem execution (g : Nat) (a b seen : Plan) (t : Table) (h : agrees t seen)
    (va : valid a) (vb : valid b) :
    let r := observe g t (a.map token) (b.map token)
    r.1 = finish g (four g (walk seen a) (walk (a++seen) b)) ∧
    agrees r.2.2 (b ++ (a ++ seen)) ∧
    (walk seen a).sum + (walk (a++seen) b).sum + 75*r.2.1 =
      (charges [] a).sum + (charges [] b).sum := by
  have x := dynamic a seen t va h
  dsimp only at x
  have y := dynamic b _ _ vb x.2.1
  dsimp only [observe] at *
  refine ⟨by rw [x.1,y.1],y.2.1,?_⟩
  have m := x.2.2
  have n := y.2.2
  rw [x.1] at m
  rw [y.1] at n
  omega

theorem project (g : Nat) (a b : Plan) (va : valid a) (vb : valid b)
    (ca : clean a) (cb : clean b) :
    let r := observe g blank (a.map token) (b.map token)
    r.1 = result a b g ∧ r.2.1 = hits a b := by
  have x := unique a [] blank va empty ca
  dsimp only at x
  rw [List.append_nil] at x
  have y := unique b _ _ vb x.2.2 cb
  dsimp only [observe] at *
  have z : hits [] a = 0 := by simp [hits,hit]
  rw [x.1,y.1,onPlans,x.2.1,y.2.1,z,Nat.zero_add]
  exact ⟨rfl,rfl⟩

-- Consume arguments one by one from the top. A wrong label or short stack fails.
def pop {α : Type} [DecidableEq α] : List α → List α → Option (List α)
  | [], xs => some xs
  | _::_, [] => none
  | a::as', x::xs => if a = x then pop as' xs else none

def push {α : Type} (out xs : List α) := out.reverse.foldl (fun s x => x::s) xs
def pack (x y : Nat) := (y-1)*16 + (x-1)

def executeStack {α : Type} [DecidableEq α] (arg : Nat)
    (a b outA outB xs : List α) : Option (List α) := do
  let rest ← pop a xs
  let next := push outA rest
  let x := Blocks.lo arg + 1
  let y := Blocks.hi arg + 1
  if next.length < x+y then none else
    let rotated := Blocks.rotv y x next
    let tail ← pop b rotated
    return push outB tail

theorem popExact {α : Type} [DecidableEq α] (a xs ys : List α) :
    pop a xs = some ys ↔ xs = a ++ ys := by
  induction a generalizing xs with
  | nil => simp [pop]
  | cons h t ih =>
    cases xs with
    | nil => simp [pop]
    | cons x tail =>
      by_cases e : h = x
      · simp [pop,e,ih]
      · simp [pop,e,Ne.symm e]

theorem pushExact {α : Type} (a xs : List α) : push a xs = a ++ xs := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [push,List.foldl_append] at *

theorem compose {α : Type} [DecidableEq α] (a b outA outB suffix : List α)
    (hx : 1 ≤ outA.length ∧ outA.length ≤ 16)
    (hy : 1 ≤ b.length ∧ b.length ≤ 16) :
    executeStack (pack outA.length b.length) a b outA outB (a ++ (b ++ suffix)) =
    some (outB ++ (outA ++ suffix)) := by
  have e : pack outA.length b.length = (b.length-1)*16 + outA.length-1 := by
    unfold pack; omega
  have h := immediate _ _ hx hy
  dsimp only at h
  have first := (popExact a (a ++ (b ++ suffix)) (b ++ suffix)).mpr rfl
  have last := (popExact b (b ++ (outA ++ suffix)) (outA ++ suffix)).mpr rfl
  have size : ¬ (outA ++ (b ++ suffix)).length < outA.length + b.length := by
    simp only [List.length_append]; omega
  have joinSome (xs : List α) (f : List α → Option (List α)) : (some xs >>= f) = f xs := rfl
  simp only [executeStack,e,h.2.1,h.2.2,first,joinSome,pushExact,size,ite_false,
    Blocks.rotatePieces,List.append_assoc,last]
  rfl

def run {α : Type} [DecidableEq α] (g : Nat) (p q : List Nat)
    (a b outA outB xs : List α) :=
  let r := observe g blank p q
  let arg := pack outA.length b.length
  (r.1,arg,r.2.1,executeStack arg a b outA outB xs)

theorem pairRun {α : Type} [DecidableEq α] (g : Nat) (p q : Plan)
    (a b outA outB suffix : List α)
    (vp : valid p) (vq : valid q) (cp : clean p) (cq : clean q)
    (hx : 1 ≤ outA.length ∧ outA.length ≤ 16)
    (hy : 1 ≤ b.length ∧ b.length ≤ 16) :
    run g (p.map token) (q.map token) a b outA outB (a ++ (b ++ suffix)) =
      (result p q g,pack outA.length b.length,hits p q,some (outB ++ (outA ++ suffix))) := by
  have h := project g p q vp vq cp cq
  dsimp only [run] at *
  rw [h.1,h.2,compose _ _ _ _ _ hx hy]

end Bridge
