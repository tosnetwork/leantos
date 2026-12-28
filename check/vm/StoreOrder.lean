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
namespace StoreOrder.Fill
open Machine Machine.BitStore
variable {α : Type}

-- Top first. All non-integer, non-builder values keep their opaque
-- identity. A NaN passes the integer type test and fails both ranges.
inductive Slot (α : Type) where
  | integer (x : Int)
  | nan
  | builder (d : Builder.Data α)
  | other (x : α)

abbrev Stack (α : Type) := List (Slot α)
abbrev Result := Nat × List Int

def arg : Slot α → Nat
  | .integer x => if x < 0 then 1 else x.toNat + 2
  | .nan => 1
  | _ => 0

def info : Slot α → Nat × Nat × Nat
  | .builder d => (2,d.bits.length,d.refs.length)
  | _ => (1,0,0)

theorem numeric (x : Int) (bound : Nat) :
    valueFault (arg (α:=α) (.integer x)) bound = 0 ↔ 0 ≤ x ∧ x ≤ bound := by
  simp only [arg,valueFault]
  by_cases h : x < 0
  · simp [h]; omega
  · simp [h]; omega

def code (one : Bool) := if one then 65 else 64

-- CF40 and CF41. In the second policy the builder type check
-- precedes conversion of an already typed count.
def fixed (early one : Bool) : Stack α → Result
  | x :: d :: _ =>
    let (tag,n,r) := info d
    if early then
      if arg x = 0 ∨ tag = 1 then (7,[0])
      else if valueFault (arg x) 1023 ≠ 0 then (5,[0])
      else append n r 0 (List.replicate (arg x - 2) (if one then 1 else 0))
    else fill (code one) tag n r (arg x) 0
  | _ => (2,[0])

-- CF42 takes a bit above the count and checks it first.
def dynamic : Stack α → Result
  | b :: x :: d :: _ =>
    let (tag,n,r) := info d
    fill 66 tag n r (arg x) (arg b)
  | _ => (2,[0])

def conflict : Stack α → Prop
  | x :: d :: _ => (info d).1 = 1 ∧ valueFault (arg x) 1023 = 5
  | _ => False

def invalid : Slot α → Prop
  | .nan => True
  | .integer x => x < 0 ∨ 1023 < x
  | _ => False

theorem range (x : Slot α) : valueFault (arg x) 1023 = 5 ↔ invalid x := by
  cases x with
  | integer z =>
    by_cases h : z < 0 <;> simp [arg,valueFault,h,invalid] <;> omega
  | _ => simp [arg,valueFault,invalid]

theorem operands (xs : Stack α) :
    conflict xs ↔ ∃ x d rest, xs = x :: d :: rest ∧ invalid x ∧
      (∀ b, d ≠ .builder b) := by
  constructor
  · match xs with
    | [] | [_] => simp [conflict]
    | x::d::rest =>
      intro h
      rw [conflict,range] at h
      refine ⟨x,d,rest,rfl,h.2,?_⟩
      rintro b rfl
      simp [info] at h
  · rintro ⟨x,d,rest,rfl,bad,h⟩
    rw [conflict,range]
    refine ⟨?_,bad⟩
    cases d with
    | builder b => exact False.elim (h b rfl)
    | _ => rfl

local instance (xs : Stack α) : Decidable (conflict xs) := by
  match xs with
  | [] | [_] => exact isFalse (by simp [conflict])
  | x::d::rest => unfold conflict; infer_instance

theorem priority (one : Bool) (xs : Stack α) :
    if conflict xs then fixed false one xs = (5,[0]) ∧ fixed true one xs = (7,[0])
    else fixed false one xs = fixed true one xs := by
  match xs with
  | [] | [_] => simp [conflict,fixed]
  | x::d::rest =>
    have tags : (info d).1 = 1 ∨ (info d).1 = 2 := by cases d <;> simp [info]
    generalize hi : info d = p at tags
    obtain ⟨tag,n,r⟩ := p
    simp only [conflict,fixed,hi]
    generalize arg x = t
    rcases tags with h | h <;> change tag = _ at h <;> subst tag <;>
      cases one <;> by_cases a : t = 0 <;> by_cases b : t < 2 ∨ 1023+2 < t <;>
      simp [a,b,code,fill,valueFault]

theorem expanded (one : Bool) (xs : Stack α) :
    dynamic (.integer (if one then 1 else 0) :: xs) = fixed false one xs := by
  match xs with
  | [] | [_] => rfl
  | x::d::rest =>
    generalize hi : info d = p
    obtain ⟨t,n,r⟩ := p
    cases one <;> simp [dynamic,fixed,hi,code,fill,arg,valueFault]

theorem gap (one : Bool) (xs : Stack α) (setup : List Nat) (g : Nat) :
    settle g (setup ++ [26]) (fixed false one xs) ≠
      settle g (setup ++ [26]) (fixed true one xs) ↔
      conflict xs ∧ setup.sum + 76 ≤ g := by
  have h := priority one xs
  split at h
  · rename_i bad
    rw [h.1,h.2,observable _ _ _ _ (by decide)]
    simp [bad,Nat.add_assoc]
  · rename_i agree
    simp [agree,h]


theorem feeShift (g used : Nat) (fees : List Nat) :
    Builder.spend (g+18) (used+18) fees = Builder.spend g used fees + 18 := by
  induction fees generalizing used with
  | nil => rfl
  | cons a rest ih =>
    rw [Builder.spend,Builder.spend,show used+18+a = used+a+18 by omega]
    simp only [Nat.add_lt_add_iff_right]
    split
    · rfl
    · exact ih _

def shift (receipt : Nat × Nat × List Int) :=
  let (status,gas,data) := receipt
  (status,gas+18,if status = 14 then [Int.ofNat (gas+18)] else data)

theorem noGasCode (one : Bool) (xs : Stack α) : (fixed false one xs).1 ≠ 14 := by
  match xs with
  | [] | [_] => simp [fixed]
  | x::d::rest =>
    generalize hi : info d = p
    obtain ⟨tag,n,r⟩ := p
    cases one <;> simp [fixed,hi,code,fill,valueFault,append] <;>
      (repeat' first | split | omega | simp_all)

-- Compare the instruction with PUSHINT 0/1 followed by STSAME.
-- The budget is measured at the beginning of either sequence.
theorem expandedReceipt (one : Bool) (xs : Stack α) (g : Nat) :
    settle (g+18) [18,26] (dynamic (.integer (if one then 1 else 0) :: xs)) =
      shift (settle g [26] (fixed false one xs)) := by
  rw [expanded]
  have h := noGasCode one xs
  generalize fixed false one xs = a at *
  obtain ⟨status,data⟩ := a
  change status ≠ 14 at h
  simp only [settle,List.cons_append,List.nil_append,shift]
  rw [Builder.spend,ite_eq_right (show ¬ 0 + 18 > g + 18 by omega),feeShift]
  simp only [Nat.add_lt_add_iff_right]
  generalize (if status = 0 then 5 else 50 : Nat) = fee
  split
  · simp
  · simp

theorem agreement (one : Bool) (xs : Stack α) (g : Nat) :
    settle (g+18) [18,26] (dynamic (.integer (if one then 1 else 0) :: xs)) ≠
      shift (settle g [26] (fixed true one xs)) ↔ conflict xs ∧ 76 ≤ g := by
  rw [expandedReceipt]
  have h := priority one xs
  split at h
  · rename_i bad
    rw [h.1,h.2]
    simp [settle,Builder.spend,shift,bad]
    by_cases h₁ : g < 26 <;> by_cases h₂ : g < 76 <;> simp [h₁,h₂] <;> omega
  · rename_i agree
    simp [h,agree]


def restore (xs : Stack α) (answer : Result) : Option (Stack α) :=
  match xs,answer with
  | _ :: .builder d :: tail,(0,0::payload) => some (.builder ⟨d.bits ++ payload,d.refs⟩ :: tail)
  | _,_ => none

theorem stored (early one : Bool) (d : Builder.Data α) (n : Nat) (xs : Stack α)
    (ok : Builder.valid d) (room : d.bits.length+n ≤ 1023) :
    let args := Slot.integer n :: Slot.builder d :: xs
    restore args (fixed early one args) =
      some (.builder ⟨d.bits ++ List.replicate n (if one then 1 else 0),d.refs⟩ :: xs) := by
  have le : n ≤ 1023 := by omega
  have refs := ok.2
  cases early <;> cases one <;>
    simp [restore,fixed,fill,code,info,arg,valueFault,append,Builder.fits,room,refs,
      show ¬(n : Int) < 0 by omega, show ¬1025 < n+2 by omega]

end StoreOrder.Fill

#print axioms StoreOrder.Fill.numeric
#print axioms StoreOrder.Fill.range
#print axioms StoreOrder.Fill.operands
#print axioms StoreOrder.Fill.priority
#print axioms StoreOrder.Fill.expanded
#print axioms StoreOrder.Fill.gap
#print axioms StoreOrder.Fill.feeShift
#print axioms StoreOrder.Fill.noGasCode
#print axioms StoreOrder.Fill.expandedReceipt
#print axioms StoreOrder.Fill.agreement
#print axioms StoreOrder.Fill.stored

namespace StoreOrder.Aliases
open Machine Machine.Builder Value

def operands (rev : Bool) (src dst : Data α) (xs : Stack α) : Stack α :=
  if rev then builder src :: builder dst :: xs else builder dst :: builder src :: xs

def twice (take rev : Bool) (src dst : Data α) (xs : Stack α) := do
  let run := exec src take
  let first ← run (put rev) (operands rev src dst xs)
  let pair ← run 0x30 first
  run (put rev) pair

theorem twiceStack (take rev : Bool) (src dst : Data α) (xs : Stack α)
    (full : dst.refs.length = 4) :
    twice take rev src dst xs =
      some (num (-1) :: operands rev (if take then empty else src) dst xs) := by
  cases rev <;> cases take <;>
    simp [twice,operands,put,exec,link,Store.result,Store.store,Store.room,Store.rollback,full]

-- The final child identity is represented by its complete builder contents.
def replaceTarget (rev : Bool) (stack : Stack α) : Option (Data α × Stack α) := do
  let run := exec empty false
  let pair ← run 0x30 stack
  let ordered ← if rev then
      match pair with
      | a :: b :: xs => some (b :: a :: xs)
      | _ => none
    else some pair
  let kept ← run 0x30 ordered
  let builder dst :: builder src :: rest ← run 0xc8 kept | none
  if Store.result dst src 1 false true = (0,[3,0,1,0]) then some (src,rest) else none

theorem replacement (take rev : Bool) (src dst : Data α) (xs : Stack α)
    (full : dst.refs.length = 4) :
    (twice take rev src dst xs).bind (replaceTarget rev) =
      some ((if take then empty else src),xs) := by
  rw [twiceStack take rev src dst xs full]
  cases rev <;> cases take <;> rfl

def retryPlan (rev : Bool) : List Nat :=
  List.replicate (if rev then 5 else 6) 18 ++
    ([put rev,0x30,put rev,0x30] ++ (if rev then [1] else []) ++
      [0x30,0xc8,0xcf19]).flatMap charge ++ [500,5]

theorem retryBill (rev : Bool) : (retryPlan rev).sum = 763 := by
  cases rev <;> decide

def retried (take rev : Bool) (src dst : Data α) (xs : Stack α) (g : Nat) :=
  let gas := spend g 0 (retryPlan rev)
  if g < gas then (14,gas,none)
  else (0,gas,(twice take rev src dst xs).bind (replaceTarget rev))

theorem retryGap (rev : Bool) (src dst : Data α) (xs : Stack α)
    (full : dst.refs.length = 4) (g : Nat) :
    retried false rev src dst xs g ≠ retried true rev src dst xs g ↔
      src ≠ empty ∧ 763 ≤ g := by
  have h := threshold g 0 (retryPlan rev)
  rw [retryBill,Nat.zero_add] at h
  unfold retried
  rw [replacement false rev src dst xs full,replacement true rev src dst xs full]
  by_cases paid : 763 ≤ g
  · simp [Nat.not_lt.mpr (h.mpr paid),paid]
  · simp [Nat.lt_of_not_ge (mt h.mp paid),paid]

#print axioms twiceStack
#print axioms replacement
#print axioms retryBill
#print axioms retryGap
end StoreOrder.Aliases

namespace StoreOrder.Aliases
open Machine Machine.Builder Value

def setupOps (rev : Bool) : List Nat :=
  [0xc8,0xce,1,0xc8,0xce] ++ if rev then [] else [1]

def setupPair (rev : Bool) (src dst : Data α) (xs : Stack α) :=
  (setupOps rev).foldlM (fun st op =>
    if op = 1 then match st with
      | a :: b :: tail => some (b :: a :: tail)
      | _ => none
    else exec empty false op st) (slice dst :: slice src :: xs)

theorem fromSlices (rev : Bool) (src dst : Data α) (xs : Stack α)
    (hs : valid src) (hd : valid dst) :
    setupPair rev src dst xs = some (operands rev src dst xs) := by
  have build (d : Data α) (ok : valid d) : chain empty [d] = some d := by
    have fit : fits 0 0 d.bits.length d.refs.length := by simpa [fits,valid] using ok
    simp [chain,empty,Builder.append,fit,join]
  cases rev <;> simp [setupPair,setupOps,exec,build src hs,build dst hd,operands]

def retryOps (rev : Bool) :=
  setupOps rev ++ [put rev,0x30,put rev,0x30] ++ (if rev then [1] else []) ++
    [0x30,0xc8,0xcf19]

theorem decodedFees (rev : Bool) :
    (retryOps rev).flatMap charge ++ [500,5] = retryPlan rev := by
  cases rev <;> decide

-- Each reference of the new parent is identified by the child's contents.
def parentRun (take rev : Bool) (src dst : Data α) (xs : Stack α) (g : Nat) :=
  let gas := spend g 0 ((retryOps rev).flatMap charge ++ [500,5])
  let result : Option (Data (Data α) × Stack α) := do
    let st ← setupPair rev src dst xs
    let run := exec src take
    let first ← run (put rev) st
    let pair ← run 0x30 first
    let second ← run (put rev) pair
    let (child,rest) ← replaceTarget rev second
    pure (join empty (Store.fragment 1 child empty),rest)
  if g < gas then (14,gas,none) else (0,gas,result)

theorem decodedParent (take rev : Bool) (src dst : Data α) (xs : Stack α)
    (hs : valid src) (hd : valid dst) (full : dst.refs.length = 4) (g : Nat) :
    parentRun take rev src dst xs g =
      if g < 763 then (14,spend g 0 (retryPlan rev),none)
      else (0,763,some (⟨[],[if take then empty else src]⟩,xs)) := by
  unfold parentRun
  rw [decodedFees,fromSlices rev src dst xs hs hd]
  by_cases paid : 763 ≤ g
  · have h : 0 + (retryPlan rev).sum ≤ g := by simpa [retryBill] using paid
    rw [spendCovered g 0 _ h,retryBill]
    cases rev <;> cases take <;>
      simp [Nat.not_lt.mpr paid,put,exec,link,Store.result,Store.store,Store.room,
        Store.rollback,full,operands,replaceTarget,empty,join,Store.fragment]
  · have h := threshold g 0 (retryPlan rev)
    rw [retryBill,Nat.zero_add] at h
    simp [Nat.lt_of_not_ge paid,Nat.lt_of_not_ge (mt h.mp paid)]

#print axioms fromSlices
#print axioms decodedFees
#print axioms decodedParent
end StoreOrder.Aliases
