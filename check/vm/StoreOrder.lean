import Machine

namespace StoreOrder
open Machine Machine.IntegerStore

local instance (s : Bool) (w : Nat) (x : Int) : Decidable (Bits.fits s w x) := by
  unfold Bits.fits
  split <;> infer_instance

-- After operand and width checks. Conversion precedes the append check.
def convert (q rev little signed nan : Bool) (n w : Nat) (x : Int) : Nat × List Int :=
  if nan then reject q rev 4
  else if ¬Bits.fits signed w x then reject q rev 5
  else if 1023 < n+w then reject q rev 8
  else (0,0 :: (payload little w x ++ if q then [0] else []))

-- Strict conversion errors distinguish NaN. Quiet errors retain the
-- operand indices in the same order but distinguish capacity by sign.
def conflict (q signed nan : Bool) (n w : Nat) (x : Int) : Prop :=
  if nan then q = false ∨ 1023 < n+w else 1023 < n+w ∧ ¬Bits.fits signed w x

theorem beforeGas (q rev le s nan : Bool) (n w : Nat) (x : Int) :
    write q rev le s nan n w x ≠ convert q rev le s nan n w x ↔ conflict q s nan n w x := by
  cases q <;> cases nan <;> by_cases h : 1023 < n+w <;> by_cases f : Bits.fits s w x <;>
    simp [write, convert, conflict, h, f, reject]

theorem sameExitClass (q rev le s nan : Bool) (n w : Nat) (x : Int) :
    (write q rev le s nan n w x).1 = 0 ↔ (convert q rev le s nan n w x).1 = 0 := by
  cases q <;> cases nan <;> by_cases h : 1023 < n+w <;> by_cases f : Bits.fits s w x <;>
    simp [write, convert, h, f, reject]

theorem threshold (g used : Nat) (fees : List Nat) :
    Builder.spend g used fees ≤ g ↔ used + fees.sum ≤ g := by
  induction fees generalizing used with
  | nil => simp [Builder.spend]
  | cons a rest ih =>
    simp only [Builder.spend, List.sum_cons]
    split
    · omega
    · rw [ih, Nat.add_assoc]

def settle (g : Nat) (fees : List Nat) (v : Nat × List Int) : Nat × Nat × List Int :=
  let gas := Builder.spend g 0 (fees ++ [if v.1 = 0 then 5 else 50])
  if g < gas then (14,gas,[Int.ofNat gas]) else (v.1,gas,v.2)

theorem sameCharge (g : Nat) (fees : List Nat) (q rev le s nan : Bool)
    (n w : Nat) (x : Int) :
    (settle g fees (write q rev le s nan n w x)).2.1 =
    (settle g fees (convert q rev le s nan n w x)).2.1 := by
  unfold settle
  simp only [sameExitClass]
  split <;> split <;> simp_all

theorem observable (g : Nat) (fees : List Nat) (a b : Nat × List Int)
    (h : a.1 = 0 ↔ b.1 = 0) :
    settle g fees a ≠ settle g fees b ↔
    a ≠ b ∧ fees.sum + (if a.1 = 0 then 5 else 50) ≤ g := by
  unfold settle
  simp only [← h]
  generalize (if a.1 = 0 then 5 else 50 : Nat) = fee
  split
  · rename_i hlt
    have hn := Nat.not_le.mpr hlt
    simp [threshold] at hn
    simp [hn]
  · rename_i hge
    have hn := Nat.le_of_not_gt hge
    simp [threshold] at hn
    simp [hn, Prod.ext_iff]

theorem exactGap (g : Nat) (fees : List Nat) (q rev le s nan : Bool) (n w : Nat) (x : Int) :
    settle g fees (write q rev le s nan n w x) ≠
      settle g fees (convert q rev le s nan n w x) ↔
    conflict q s nan n w x ∧ fees.sum + (if q then 5 else 50) ≤ g := by
  rw [observable _ _ _ _ (sameExitClass ..), beforeGas]
  cases q <;> cases nan <;> by_cases h : 1023 < n+w <;> by_cases f : Bits.fits s w x <;>
    simp [write, conflict, h, f, reject]

def quiet (k : Nat) := decide (k < 16 ∧ k%8 ≥ 4)
def reverse (k : Nat) := decide (k < 16 ∧ k%4 ≥ 2)
def little (k : Nat) := decide (40 ≤ k ∧ k ≤ 43)
def signed (k : Nat) := decide (k%2 = 0)
def fees (k tag t : Nat) := setup k tag t ++ [if 8 ≤ k ∧ k < 16 then 34 else 26]

def otherRun (k g tag n t : Nat) (x : Int) :=
  settle g (fees k tag t)
    (convert (quiet k) (reverse k) (little k) (signed k) (tag == 5) n (width k t) x)

-- Tags 2 and 5 are the well-typed finite and NaN replay programs.
theorem replayGap (k g tag n t : Nat) (x : Int) (ht : tag = 2 ∨ tag = 5)
    (full : t ≠ 261) (hw : k < 8 → 2 ≤ t ∧ t ≤ 259-k%2) :
    run k g tag n t x ≠ otherRun k g tag n t x ↔
      conflict (quiet k) (signed k) (tag == 5) n (width k t) x ∧
      (fees k tag t).sum + (if quiet k then 5 else 50) ≤ g := by
  have hs : step k tag n t x =
      write (quiet k) (reverse k) (little k) (signed k) (tag == 5) n (width k t) x := by
    unfold step
    rw [ite_eq_right full, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  rw [← exactGap g (fees k tag t) (quiet k) (reverse k) (little k) (signed k)
    (tag == 5) n (width k t) x, ← hs]
  simp [run, settle, fees, otherRun]

end StoreOrder

#print axioms StoreOrder.beforeGas
#print axioms StoreOrder.sameExitClass
#print axioms StoreOrder.threshold
#print axioms StoreOrder.sameCharge
#print axioms StoreOrder.observable
#print axioms StoreOrder.exactGap
#print axioms StoreOrder.replayGap

namespace StoreOrder.Aliases
open Machine Machine.Builder

-- Top first. The instruction subset below is partial. In particular the
-- quiet link is defined only on the full-destination branch.
inductive Value (α : Type) where
  | slice (d : Data α)
  | builder (d : Data α)
  | num (i : Int)

open Value
variable {α : Type}
abbrev Stack (α : Type) := List (Value α)

def empty : Data α := ⟨[],[]⟩

def link (take rev : Bool) (a b : Data α) (rest : Stack α) : Option (Stack α) :=
  let (src,dst) := if rev then (a,b) else (b,a)
  let pair := Store.result dst src 1 rev true
  let returned := if take then empty else src
  match pair with
  | (0,[0,1,-1]) => some (num (-1) :: builder dst :: builder returned :: rest)
  | (0,[1,0,-1]) => some (num (-1) :: builder returned :: builder dst :: rest)
  | _ => none

-- The decoded PUSHREFSLICE supplies d. NEWC and STSLICE build the
-- operand before either DUP. The two-byte instructions use whole words.
def exec (d : Data α) (take : Bool) : Nat → Stack α → Option (Stack α)
  | 0x89, xs => some (slice d :: xs)
  | 0xc8, xs => some (builder empty :: xs)
  | 0xce, builder b :: slice s :: xs => do
    let out ← chain b [s]
    some (builder out :: xs)
  | 0x20, a :: xs => some (a :: a :: xs)
  | 0xcf19, builder a :: builder b :: xs => link take false a b xs
  | 0xcf1d, builder a :: builder b :: xs => link take true a b xs
  | 0x30, _ :: xs => some xs
  | 0x31, a :: _ :: xs => some (a :: xs)
  | 0xcf33, builder b :: xs =>
    let counts := Builder.step 0x33 2 b.bits.length b.refs.length 0 0
    some (counts.2.reverse.map Value.num ++ xs)
  | _, _ => none

def prepare := [0x89,0xc8,0xce,0x20,0x20]
def put (rev : Bool) := if rev then 0xcf1d else 0xcf19

inductive Readout where
  | raw | source | destination | copy

def suffix (rev : Bool) : Readout → List Nat
  | .raw => []
  | .source => [0x30,if rev then 0x31 else 0x30,0xcf33]
  | .destination => [0x30,if rev then 0x30 else 0x31,0xcf33]
  | .copy => [0x30,0x30,0x30,0xcf33]

def program (rev : Bool) (r : Readout) := prepare ++ put rev :: suffix rev r

def evaluate (d : Data α) (take : Bool) (ops : List Nat) (xs : Stack α) :=
  ops.foldlM (fun s op => exec d take op s) xs

theorem reached (d : Data α) (ok : valid d) (take : Bool) (xs : Stack α) :
    evaluate d take prepare xs = some (builder d :: builder d :: builder d :: xs) := by
  have h : fits 0 0 d.bits.length d.refs.length := by simpa [fits,valid] using ok
  have made : chain empty [d] = some d := by
    simp [chain,empty,Builder.append,h,join]
  simp [evaluate,prepare,exec,made]

def counts (d : Data α) : Stack α := [num d.refs.length,num d.bits.length]

def observed (d : Data α) (take rev : Bool) (r : Readout) : Stack α :=
  let src := if take then empty else d
  match r with
  | .raw => [num (-1)] ++ (if rev then [builder src,builder d] else [builder d,builder src]) ++
      [builder d]
  | .source => counts src ++ [builder d]
  | .destination => counts d ++ [builder d]
  | .copy => counts d

theorem readback (d : Data α) (ok : valid d) (full : d.refs.length = 4)
    (take rev : Bool) (r : Readout) (xs : Stack α) :
    evaluate d take (program rev r) xs = some (observed d take rev r ++ xs) := by
  unfold evaluate program
  rw [List.foldlM_append]
  have ready := reached d ok take xs
  unfold evaluate at ready
  rw [ready]
  have rollback : Store.result d d 1 rev true = (0,Store.rollback rev) := by
    simp [Store.result,Store.store,Store.room,full]
  cases rev <;> cases r <;>
    simp [put,suffix,exec,link,rollback,Store.rollback,observed,counts,Builder.step]

-- A cold reference costs 100 after the PUSHREFSLICE instruction.
def charge (op : Nat) : List Nat :=
  if op = 0x89 then [18,100] else [if op < 256 then 18 else 26]

def plan (rev : Bool) (r : Readout) := (program rev r).flatMap charge ++ [5]

def cutoff : Readout → Nat
  | .raw => 221
  | .source | .destination => 283
  | .copy => 301

theorem bill (rev : Bool) (r : Readout) : (plan rev r).sum = cutoff r := by
  cases rev <;> cases r <;> decide

def reply (d : Data α) (take rev : Bool) (r : Readout) (g : Nat) (xs : Stack α) :=
  let used := spend g 0 (plan rev r)
  if g < used then (14,used,some [num (Int.ofNat used)])
  else (0,used,evaluate d take (program rev r) xs)

theorem distinct (d : Data α) (full : d.refs.length = 4) (rev : Bool) (r : Readout)
    (xs : Stack α) :
    observed d false rev r ++ xs ≠ observed d true rev r ++ xs ↔ r = .raw ∨ r = .source := by
  have ne : d ≠ empty := by
    intro e
    rw [e] at full
    contradiction
  cases rev <;> cases r <;> simp [observed,counts,full,empty] at * <;> exact ne

theorem visible (d : Data α) (ok : valid d) (full : d.refs.length = 4) (rev : Bool)
    (r : Readout) (g : Nat) (xs : Stack α) :
    reply d false rev r g xs ≠ reply d true rev r g xs ↔
      cutoff r ≤ g ∧ (r = .raw ∨ r = .source) := by
  have paid : spend g 0 (plan rev r) ≤ g ↔ cutoff r ≤ g := by
    rw [threshold,bill,Nat.zero_add]
  simp only [reply,readback d ok full]
  split
  · rename_i h
    simp [← paid,Nat.not_le.mpr h]
  · rename_i h
    simpa [paid.mp (Nat.le_of_not_gt h)] using distinct d full rev r xs

end StoreOrder.Aliases

#print axioms StoreOrder.Aliases.reached
#print axioms StoreOrder.Aliases.readback
#print axioms StoreOrder.Aliases.bill
#print axioms StoreOrder.Aliases.distinct
#print axioms StoreOrder.Aliases.visible
