namespace ReplayBuilder
open Machine

abbrev Out := Nat × List Int
abbrev Row := Nat × Nat × List Int

def arg (tag limit : UInt32) : UInt8 :=
  if tag = 1 then 7 else if tag < 3 ∨ tag > limit + 3 then 5 else 0

theorem argOK (t l : UInt32) (safe : l.toNat + 3 < 2^32) :
    (arg t l).toNat = Capacity.arg t.toNat l.toNat := by
  have e : t = 1 ↔ t.toNat = 1 := by exact UInt32.toNat_inj.symm
  have n : (3 : UInt32).toNat = 3 := rfl
  unfold arg Capacity.arg
  simp only [e, gt_iff_lt, UInt32.lt_iff_toNat_lt, UInt32.toNat_add, n, Nat.mod_eq_of_lt safe]
  split <;> first | rfl | split <;> rfl

def applyArg (a limit : Nat) := (arg a.toUInt32 limit.toUInt32).toNat

theorem applyOK (a l : Nat) (ha : a < 2^32) (hl : l + 3 < 2^32) :
    applyArg a l = Capacity.arg a l := by
  have h : a.toUInt32.toNat = a := Nat.mod_eq_of_lt ha
  have g : l.toUInt32.toNat = l := Nat.mod_eq_of_lt (by omega)
  unfold applyArg
  rw [argOK _ _ (by rw [g]; exact hl), h, g]

def ops : List Nat := [48,49,50,51,53,54,55,56,57,58,59,60,61,62,63,80,200,201,206]

def space (q : Bool) (n r x y : Nat) : Out :=
  let fits := decide (n+x ≤ 1023 ∧ r+y ≤ 4)
  (if !fits && !q then 8 else 0,if q then [if fits then -1 else 0] else [])

theorem spaceOK (q : Bool) (n r x y : Nat) :
    space q n r x y = Builder.check q n r x y := by
  unfold space Builder.check
  by_cases p : Builder.fits n r x y
  · have h : n+x ≤ 1023 ∧ r+y ≤ 4 := p
    cases q <;> simp [p,h]
  · have h : ¬(n+x ≤ 1023 ∧ r+y ≤ 4) := p
    cases q <;> simp [p,h]

def rawB (k tag n r x y : Nat) : Out :=
  let fixed := k = 56 ∨ k = 60
  let check := 56 ≤ k ∧ k < 64
  if k = 200 then (0,[0,0])
  else if k = 206 then
    if tag < 2 ∨ tag = 4 then (2,[]) else if tag = 5 then (7,[])
    else (if n+x ≤ 1023 ∧ r+y ≤ 4 then 0 else 8,[Int.ofNat (n+x),Int.ofNat (r+y)])
  else if fixed ∧ x = 260 then (6,[])
  else if tag = 0 then (2,[])
  else if (check ∧ ¬fixed) ∧ k &&& 2 ≠ 0 ∧ applyArg y 7 ≠ 0 then (applyArg y 7,[])
  else if (check ∧ ¬fixed) ∧ k &&& 1 ≠ 0 ∧ applyArg x 1023 ≠ 0 then (applyArg x 1023,[])
  else if tag ≠ 2 then (7,[])
  else if check then space (decide (k ≥ 60)) n r (x-3) (y-3)
  else if k = 48 then (0,[if r = 0 then 0 else 1])
  else if k = 80 ∨ k = 201 then (0,[Int.ofNat n,Int.ofNat r])
  else (0,(if k &&& 1 ≠ 0 then [Int.ofNat (if k < 53 then n else 1023-n)] else []) ++
          (if k &&& 2 ≠ 0 then [Int.ofNat (if k < 53 then r else 4-r)] else []))

def norm (o : Out) : Out := if o.1 = 0 then o else (o.1,[])

theorem storeOK (tag n r x y : Nat) :
    norm (rawB 206 tag n r x y) = Builder.step 206 tag n r x y := by
  by_cases a : tag < 2 ∨ tag = 4
  · simp [norm,rawB,Builder.step,a]
  by_cases b : tag = 5
  · simp [norm,rawB,Builder.step,b]
  by_cases p : Builder.fits n r x y
  · have h : n+x ≤ 1023 ∧ r+y ≤ 4 := p
    simp [norm,rawB,Builder.step,Builder.append,a,b,p,h]
  · have h : ¬(n+x ≤ 1023 ∧ r+y ≤ 4) := p
    simp [norm,rawB,Builder.step,Builder.append,a,b,p,h]

theorem stepOK (k tag n r x y : Nat) (hk : k ∈ ops) (hx : x < 2^32) (hy : y < 2^32) :
    norm (rawB k tag n r x y) = norm (Builder.step k tag n r x y) := by
  by_cases store : k = 206
  · subst k
    rw [storeOK]
    by_cases a : tag < 2 ∨ tag = 4 <;> by_cases b : tag = 5 <;>
      by_cases p : Builder.fits n r x y <;> simp [norm,Builder.step,Builder.append,a,b,p]
  suffices rawB k tag n r x y = Builder.step k tag n r x y by rw [this]
  simp [ops,store] at hk
  unfold rawB
  simp only [applyOK x 1023 hx (by decide),applyOK y 7 hy (by decide),spaceOK]
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Builder.step]

def setup (k tag : Nat) : Nat :=
  if tag ≥ 2 then
    if tag = 2 ∧ (56 ≤ k ∧ k < 64) ∧ ¬(k = 56 ∨ k = 60) then 3
    else if tag = 3 ∨ (tag = 2 ∧ k ≠ 206) then 2 else 1
  else 0

def base (k : Nat) := if k ≥ 200 then 18 else if k = 56 ∨ k = 60 then 34 else 26

theorem chargesOK (k tag : Nat) :
    List.replicate (setup k tag) 18 ++ [base k] = Builder.charges k tag := by
  unfold setup base Builder.charges
  have h : (56 ≤ k ∧ k < 64 ∧ k%4 ≠ 0) ↔ (56 ≤ k ∧ k < 64) ∧ ¬(k = 56 ∨ k = 60) := by omega
  simp only [h]
  by_cases ht : tag = 2
  · subst tag
    by_cases hk : k = 206
    · subst k; rfl
    by_cases j : (56 ≤ k ∧ k < 64) ∧ ¬(k = 56 ∨ k = 60) <;> simp [hk,j] <;> split <;> rfl
  by_cases ht3 : tag = 3
  · subst tag; rfl
  by_cases ht4 : tag ≥ 4
  · have h2 : tag ≥ 2 := by omega
    simp [ht,ht3,ht4,h2]
  · have h2 : ¬tag ≥ 2 := by omega
    simp [ht,ht3,ht4,h2]

def finalCost (g k fault cost : Nat) :=
  let charged := if k = 201 ∧ fault = 0 ∧ g ≥ cost then cost + 500 else cost
  if g < charged then charged else if fault = 0 then charged + 5 else charged + 50

def bill (g k fault : Nat) : Nat → Nat → Nat
  | 0,used => finalCost g k fault (used + base k)
  | m+1,used => if g < used+18 then used+18 else bill g k fault m (used+18)

def tailCost (k f : Nat) :=
  (if k = 201 ∧ f = 0 then [500] else []) ++ [if f = 0 then 5 else 50]

theorem finalOK (g k f u : Nat) : finalCost g k f (u + base k) =
    Builder.spend g u (base k :: tailCost k f) := by
  unfold finalCost tailCost
  by_cases a : g < u + base k
  · have b : ¬g ≥ u + base k := by omega
    simp [Builder.spend,b,a]
  by_cases c : k = 201 <;> by_cases h : f = 0 <;>
    simp [Builder.spend,c,h,a, Nat.le_of_not_gt a] <;> grind

theorem billOK (g k f m u : Nat) : bill g k f m u =
    Builder.spend g u (List.replicate m 18 ++ [base k] ++ tailCost k f) := by
  induction m generalizing u with
  | zero => exact finalOK g k f u
  | succ m ih =>
    simp only [bill,List.replicate_succ,List.cons_append,Builder.spend,ih,gt_iff_lt]

def pay (g k t : Nat) (v : Out) : Row :=
  let total := bill g k v.1 (setup k t) 0
  if g < total then (14,total,[Int.ofNat total])
  else if v.1 ≠ 0 then (v.1,total,[0]) else (0,total,v.2)

theorem payOK (g k t : Nat) (v : Out) : pay g k t v = Builder.run k t g v := by
  unfold pay Builder.run
  rw [billOK,chargesOK]
  unfold tailCost
  simp only [List.append_assoc]
  by_cases h : v.1 = 0 <;> simp [h]

theorem payNorm (g k t : Nat) (v : Out) : pay g k t v = pay g k t (norm v) := by
  by_cases h : v.1 = 0 <;> simp [norm,h,pay]

theorem builderRow (k t n r x y g : Nat) (hk : k ∈ ops) (hx : x < 2^32) (hy : y < 2^32) :
    pay g k t (rawB k t n r x y) = Builder.run k t g (Builder.step k t n r x y) := by
  rw [payNorm,stepOK _ _ _ _ _ _ hk hx hy,← payNorm,payOK]
end ReplayBuilder
#print axioms ReplayBuilder.argOK
#print axioms ReplayBuilder.applyOK
#print axioms ReplayBuilder.spaceOK
#print axioms ReplayBuilder.storeOK
#print axioms ReplayBuilder.stepOK
#print axioms ReplayBuilder.chargesOK
#print axioms ReplayBuilder.finalOK
#print axioms ReplayBuilder.billOK
#print axioms ReplayBuilder.payOK
#print axioms ReplayBuilder.payNorm
#print axioms ReplayBuilder.builderRow
