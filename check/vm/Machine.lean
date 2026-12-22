namespace Machine

def decode (assigned : Bool) (since version needed available : Nat) : Nat × Bool :=
  if assigned ∧ since ≤ version then (10+needed, decide (needed ≤ available)) else (10,false)

theorem dispatch (a : Bool) (s v n b : Nat) :
    (decode a s v n b).2 = true ↔ a ∧ s ≤ v ∧ n ≤ b := by
  unfold decode
  split <;> simp_all <;> intro ha hv <;> specialize ‹a = true → v < s› ha <;> omega

theorem short (s v n b : Nat) (enabled : s ≤ v) (h : b < n) :
    decode true s v n b = (10+n,false) := by simp [decode,enabled,Nat.not_le.mpr h]

inductive Value where
  | num (n : Nat)
  | null
  deriving DecidableEq

inductive Op where
  | add
  | mul

def body (op : Op) : List Value → Except Nat (List Value)
  | .num b :: .num a :: xs =>
      .ok (.num (match op with | .add => a+b | .mul => a*b) :: xs)
  | _ :: _ :: _ => .error 7
  | _ => .error 2

structure Outcome where
  code : Nat
  gas : Nat
  stack : List Value
  deriving DecidableEq

def finish (op : Op) (stack : List Value) (limit : Nat) : Outcome :=
  if limit < 18 then ⟨14,18,[.num 18]⟩ else
  match body op stack with
  | .ok xs => if limit < 23 then ⟨14,23,[.num 23]⟩ else ⟨0,23,xs⟩
  | .error e => if limit < 68 then ⟨14,68,[.num 68]⟩ else ⟨e,68,[.num 0]⟩

theorem gas (op : Op) (xs : List Value) (limit : Nat) :
    let r := finish op xs limit
    r.code = 14 ↔ limit < r.gas := by
  cases xs with
  | nil => simp [finish,body]; by_cases h : limit < 18 <;> by_cases k : limit < 68 <;> simp [h,k] <;> omega
  | cons v xs =>
    cases xs with
    | nil => simp [finish,body]; by_cases h : limit < 18 <;> by_cases k : limit < 68 <;> simp [h,k] <;> omega
    | cons w xs =>
      cases v <;> cases w <;> simp [finish,body] <;> by_cases h : limit < 18 <;> by_cases k : limit < 68 <;> by_cases l : limit < 23 <;> simp [h,k,l] <;> omega

theorem success (op : Op) (a b limit : Nat) (tail : List Value) (h : 23 ≤ limit) :
    finish op (.num b :: .num a :: tail) limit =
    ⟨0,23,.num (match op with | .add => a+b | .mul => a*b) :: tail⟩ := by
  cases op <;> simp [finish,body,show ¬ limit < 18 by omega,Nat.not_lt.mpr h]

theorem rollback (op : Op) (xs : List Value) (e limit : Nat)
    (bad : body op xs = .error e) (h : 68 ≤ limit) :
    finish op xs limit = ⟨e,68,[.num 0]⟩ := by
  simp [finish,bad,show ¬ limit < 18 by omega,Nat.not_lt.mpr h]

theorem boundary : finish .add [.null,.num 1] 67 = ⟨14,68,[.num 68]⟩ ∧
    finish .add [.null,.num 1] 68 = ⟨7,68,[.num 0]⟩ ∧
    finish .mul [] 68 = ⟨2,68,[.num 0]⟩ ∧
    finish .mul [.num 3,.num 4] 23 = ⟨0,23,[.num 12]⟩ := by decide

end Machine
#print axioms Machine.dispatch
#print axioms Machine.short
#print axioms Machine.gas
#print axioms Machine.success
#print axioms Machine.rollback
#print axioms Machine.boundary

namespace Machine

inductive Shuffle where
  | nop
  | exchange (a b : Nat)
  | push (i : Nat)
  | pop (i : Nat)

def shuffle (op : Nat) : Shuffle :=
  if op = 0 then .nop else if op < 16 then .exchange 0 op
  else if op < 32 then .exchange 1 (op-16)
  else if op < 48 then .push (op-32) else .pop (op-48)

def need : Shuffle → Nat
  | .nop => 0
  | .exchange a b => max a b + 1
  | .push i | .pop i => i+1

def width (s : Shuffle) (n : Nat) : Nat :=
  match s with
  | .push _ => n+1
  | .pop _ => n-1
  | _ => n

def slot (s : Shuffle) (j : Nat) : Nat :=
  match s with
  | .nop => j
  | .exchange a b => if j = a then b else if j = b then a else j
  | .push i => if j = 0 then i else j-1
  | .pop i => if j+1 = i then 0 else j+1

theorem within (s : Shuffle) (n j : Nat) (ok : need s ≤ n)
    (out : j < width s n) : slot s j < n := by
  cases s <;> simp [need,width,slot] at * <;> (repeat' first | omega | split)

theorem involution (a b j : Nat) :
    slot (.exchange a b) (slot (.exchange a b) j) = j := by
  simp only [slot]
  repeat' first | omega | split

theorem restore (i j : Nat) :
    slot (.push i) (slot (.pop 0) j) = j := by simp [slot]

def shuffleResult (s : Shuffle) (n g : Nat) : Nat × Nat × List Nat :=
  if g < 18 then (14,18,[18])
  else if n < need s then
    if g < 68 then (14,68,[68]) else (2,68,[0])
  else if g < 23 then (14,23,[23])
  else (0,23,(List.range (width s n)).map (slot s))

theorem shuffleSuccess (s : Shuffle) (n g : Nat) :
    (shuffleResult s n g).1 = 0 ↔ need s ≤ n ∧ 23 ≤ g := by
  unfold shuffleResult
  repeat' first | split | (simp; omega)

theorem shuffleBoundary :
    shuffleResult (shuffle 49) 2 23 = (0,23,[0]) ∧
    shuffleResult (shuffle 33) 1 67 = (14,68,[68]) ∧
    shuffleResult (shuffle 15) 15 68 = (2,68,[0]) ∧
    shuffleResult (shuffle 32) 2 23 = (0,23,[0,0,1]) := by decide

end Machine
#print axioms Machine.within
#print axioms Machine.involution
#print axioms Machine.restore
#print axioms Machine.shuffleSuccess
#print axioms Machine.shuffleBoundary

namespace Machine
open Shuffle

-- Resolve an entire output backwards to source positions. An underflow
-- discards every intermediate result, including any prior duplicates.
def sources : List Shuffle → Nat → Option (List Nat)
  | [], n => some (List.range n)
  | s::ss, n => if need s ≤ n then
      (sources ss (width s n)).map (List.map (slot s)) else none

theorem allWithin (ss : List Shuffle) (n : Nat) (out : List Nat)
    (ok : sources ss n = some out) : ∀ j ∈ out, j < n := by
  induction ss generalizing n out with
  | nil => simp [sources] at ok; subst out; simp
  | cons s ss ih =>
    simp only [sources] at ok
    split at ok
    · rename_i h
      cases e : sources ss (width s n) with
      | none => simp [e] at ok
      | some xs =>
        simp [e] at ok
        subst out
        intro j hj
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
        exact within s n i h (ih _ xs e i hi)
    · contradiction

def revSlots (base len : Nat) : List Shuffle :=
  (List.range (len/2)).map fun i => exchange (base+i) (base+len-1-i)

def removeSlot (i : Nat) : List Shuffle :=
  ((List.range i).reverse.map fun j => exchange j (j+1)) ++ [pop 0]

def plan (op arg : Nat) : Option (List Shuffle) :=
  let x := if op < 0x50 then op%16 else (arg/256)%16
  let y := (arg/16)%16
  let z := arg%16
  let a := exchange 0 1
  let b := exchange 1 2
  match op with
  | 0x10 => if 0 < y ∧ y < z then some [exchange y z] else none
  | 0x11 => some [exchange 0 arg]
  | 0x50 => some [exchange 1 y,exchange 0 z]
  | 0x51 => some [exchange 0 y,push z]
  | 0x52 => some [push y,a,exchange 0 z]
  | 0x53 => some [push y,push (z+1)]
  | 0x54 =>
    match arg/4096 with
    | 0 => some [exchange 2 x,exchange 1 y,exchange 0 z]
    | 1 => some [exchange 1 x,exchange 0 y,push z]
    | 2 => some [exchange 1 x,push y,a,exchange 0 z]
    | 3 => some [exchange 0 x,push y,push (z+1)]
    | 4 => some [push x,exchange 2 0,exchange 1 y,exchange 0 z]
    | 5 => some [push x,a,exchange 0 y,push z]
    | 6 => some [push x,a,push y,a,exchange 0 z]
    | 7 => some [push x,push (y+1),push (z+2)]
    | _ => none
  | 0x55 => some (revSlots 0 (z+1) ++ revSlots (z+1) (y+1) ++ revSlots 0 (y+z+2))
  | 0x56 => some [push arg]
  | 0x57 => some [pop arg]
  | 0x58 => some [b,a]
  | 0x59 => some [a,b]
  | 0x5a => some [exchange 1 3,exchange 0 2]
  | 0x5b => some [pop 0,pop 0]
  | 0x5c => some [push 1,push 1]
  | 0x5d => some [push 3,push 3]
  | 0x5e => some (revSlots z (y+2))
  | 0x5f => some (if y = 0 then List.replicate z (pop 0) else List.replicate y (push z))
  | 0x66 => some [a,push 1]
  | 0x6c => if y > 0 then some ((List.replicate y (removeSlot z)).flatten) else none
  | _ => if 0x40 ≤ op ∧ op < 0x50 then some [exchange 2 x,exchange 1 y,exchange 0 z] else none

def baseGas (op : Nat) :=
  if op = 0x54 then 34 else if (0x58 ≤ op ∧ op ≤ 0x5d) ∨ op = 0x66 then 18 else 26

def compound (op arg n g : Nat) : Nat × Nat × List Nat :=
  let cost := baseGas op
  if g < cost then (14,cost,[cost]) else
    let result := (plan op arg).bind (sources · n)
    let total := cost + (if result.isSome then 5 else 50)
    if g < total then (14,total,[total]) else
      match result with
      | some xs => (0,total,xs)
      | none => (if (plan op arg).isSome then 2 else 6,total,[0])

theorem successOrigin (op arg n g : Nat) (ok : (compound op arg n g).1 = 0) :
    ∀ j ∈ (compound op arg n g).2.2, j < n := by
  unfold compound at *
  dsimp only at *
  cases hp : plan op arg with
  | none => simp [hp] at ok; repeat' first | split at ok | contradiction
  | some ss =>
    cases hs : sources ss n with
    | none => simp [hp,hs] at ok; repeat' first | split at ok | contradiction
    | some xs =>
      have valid := allWithin ss n xs hs
      simp [hp,hs] at ok ⊢
      by_cases h : g < baseGas op <;> by_cases h' : g < baseGas op + 5 <;>
        simp [h,h'] at ok ⊢ <;> exact valid

theorem compoundBoundary :
    compound 0x10 0 0 76 = (6,76,[0]) ∧
    compound 0x54 0x7000 1 39 = (0,39,[0,0,0,0]) ∧
    compound 0x57 255 255 75 = (14,76,[76]) ∧
    compound 0x6c 0x12 4 31 = (0,31,[0,1,3]) := by decide

end Machine
#print axioms Machine.allWithin
#print axioms Machine.successOrigin
#print axioms Machine.compoundBoundary
