namespace ReplayStore
open Machine

abbrev Out := Nat × List Int
abbrev Row := Nat × Nat × List Int

def charge (g f cost : Nat) (alloc : Bool) :=
  let charged := if alloc ∧ g ≥ cost then cost + 500 else cost
  if g < charged then charged else if f = 0 then charged + 5 else charged + 50

def bill (g f base : Nat) (alloc : Bool) : List Nat → Nat → Nat
  | [],used => charge g f (used+base) alloc
  | a::xs,used => if g < used+a then used+a else bill g f base alloc xs (used+a)

theorem gas (g f b : Nat) (alloc : Bool) (steps : List Nat) (u : Nat) :
    bill g f b alloc steps u = Builder.spend g u
      (steps ++ [b] ++ (if alloc then [500] else []) ++ [if f = 0 then 5 else 50]) := by
  induction steps generalizing u with
  | nil =>
    cases alloc <;> by_cases h : f = 0 <;> by_cases c : g < u+b <;>
      simp [bill,charge,Builder.spend,h,c] <;> grind
  | cons a xs ih =>
    simp only [bill,List.cons_append,Builder.spend,ih,gt_iff_lt]

def pay (g b : Nat) (steps : List Nat) (o : Out) : Row :=
  let total := bill g o.1 b false steps 0
  if g < total then (14,total,[Int.ofNat total]) else (o.1,total,o.2)

theorem payOK (g b : Nat) (steps : List Nat) (o : Out) :
    pay g b steps o =
    (let total := Builder.spend g 0 (steps ++ [b,if o.1 = 0 then 5 else 50])
     if g < total then (14,total,[Int.ofNat total]) else (o.1,total,o.2)) := by
  simp [pay,gas]

def restore (rev top : Bool) : Int := if rev = top then 0 else 1

def setup (tag kind : Nat) (rev : Bool) :=
  if tag ≥ 3 then
    (if tag ≠ 5 then 2 else 0) +
    (if tag ≠ 6 then
      if kind%2 = 1 ∧ tag ≠ 4 then (if rev then 3 else 4) else if rev then 1 else 0
     else 0)
  else 0

theorem setupOK (tag kind : Nat) (rev : Bool) :
    setup tag kind rev = Store.setup tag kind rev := by
  unfold setup Store.setup
  by_cases l : tag ≤ 2
  · simp [l, show ¬tag ≥ 3 by omega]
  by_cases j : tag = 6
  · subst tag; rfl
  simp [l,j,show tag ≥ 3 by omega]
  split <;> split <;> simp_all

def fits (k n r x y : Nat) := decide (n + (if k < 2 then 0 else x) ≤ 1023 ∧
  r + (if k < 2 then 1 else y) ≤ 4)

theorem fitOK (k n r x y : Nat) (h : n ≤ 1023) :
    fits k n r x y = true ↔ Store.room k n r x y := by
  by_cases l : k < 2 <;> simp [fits,Store.room,Builder.fits,l,h] <;> omega

def step (tag k : Nat) (rev q : Bool) (n r x y : Nat) : Out :=
  let ok := fits k n r x y
  let f := if tag ≤ 1 ∨ tag = 6 then 2 else if tag ≠ 3 then 7
    else if !ok && !q then 8 else 0
  let b := if k < 2 then 0 else x
  let a := if k < 2 then 1 else y
  if f ≠ 0 then (f,[])
  else if !ok then (0,[restore rev false, restore rev true,-1])
  else (0,[if k < 2 then 3 else 2,Int.ofNat (n+b),Int.ofNat (r+a)] ++ if q then [0] else [])

theorem stepOK (tag k : Nat) (rev q : Bool) (n r x y : Nat) (h : n ≤ 1023) :
    step tag k rev q n r x y = Store.step tag k rev q n r x y := by
  have v : tag ≤ 1 ↔ tag < 2 := by omega
  by_cases a : tag < 2 ∨ tag = 6
  · simp [step,Store.step,v,a]
  by_cases j : tag = 3
  · have e := fitOK k n r x y h
    by_cases b : Store.room k n r x y
    · have t := e.mpr b
      by_cases l : k < 2 <;> simp [step,Store.step,Store.store,j,b,t,l]
    · have t : fits k n r x y = false := Bool.eq_false_iff.mpr (mt e.mp b)
      cases q <;> cases rev <;> simp [step,Store.step,Store.store,Store.rollback,restore,j,t,b]
  · simp [step,Store.step,v,a,j]

def allocate (tag k : Nat) (rev q : Bool) (n r x y : Nat) :=
  decide ((step tag k rev q n r x y).1 = 0 ∧ k = 1 ∧ fits k n r x y)

theorem allocOK (tag k : Nat) (rev q : Bool) (n r x y : Nat) (h : n ≤ 1023) :
    (if allocate tag k rev q n r x y then [500] else []) = Store.allocation k tag n r x y := by
  simp only [allocate,decide_eq_true_eq,stepOK _ _ _ _ _ _ _ _ h,fitOK _ _ _ _ _ h,Store.allocation]
  by_cases b : Store.room k n r x y
  · by_cases j : tag = 3
    · simp [Store.step,j,Store.store,b]
    simp [Store.step,j]
    split <;> simp
  · simp [b]

def storeRow (k g t n r x y : Nat) : Row :=
  let mode := if k = 204 then 0 else if k = 205 then 5 else k-16
  let kind := mode%4
  let rev := decide (mode%8 ≥ 4)
  let q := decide (mode ≥ 8)
  let o := step t kind rev q n r x y
  let total := bill g o.1 (if k ≥ 204 then 18 else 26) (allocate t kind rev q n r x y)
    (List.replicate (setup t kind rev) 18) 0
  if g < total then (14,total,[Int.ofNat total])
  else (o.1,total,if o.1 = 0 then o.2 else [0])

theorem storeOK (k g t n r x y : Nat) (h : n ≤ 1023) :
    storeRow k g t n r x y = Store.run k g t n r x y := by
  have a : (if k ≥ 204 then 18 else 26 : Nat) = (if k < 204 then 26 else 18) := by split <;> grind
  simp only [storeRow,Store.run,gas,a,allocOK _ _ _ _ _ _ _ _ h,stepOK _ _ _ _ _ _ _ _ h,setupOK]
end ReplayStore
#print axioms ReplayStore.gas
#print axioms ReplayStore.payOK
#print axioms ReplayStore.setupOK
#print axioms ReplayStore.fitOK
#print axioms ReplayStore.stepOK
#print axioms ReplayStore.allocOK
#print axioms ReplayStore.storeOK
