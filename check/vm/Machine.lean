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

namespace Machine.Dynamic

-- Inputs have n tagged data slots below zero, one or two operands.
-- A missing operand wins over a type fault. For pairs inspect the top first.
def operand (x : Nat) := if x = 2147483646 then 7 else if x ≥ 2^30 then 5 else 0

def need (op x y : Nat) :=
  if op = 104 then 0 else if op = 99 ∨ op = 100 then x+y
  else if op ≤ 98 ∨ op = 103 then x+1 else x

def fault (op n x y missing : Nat) :=
  if op = 104 then 0 else if missing ≠ 0 then 2
  else if (op = 99 ∨ op = 100) ∧ operand y ≠ 0 then operand y
  else if operand x ≠ 0 then operand x else if n < need op x y then 2 else 0

def width (op n x : Nat) :=
  if op = 96 ∨ op = 104 then n+1 else if op = 101 then n-x
  else if op = 106 ∨ op = 107 then x else n

-- Output position to input position. DEPTH synthesizes the value n.
def slot (op n x y j : Nat) : Nat :=
  if op = 96 then if j = 0 then x else j-1
  else if op = 97 then if j = 0 then x else if j ≤ x then j-1 else j
  else if op = 98 then if j = x then 0 else if j < x then j+1 else j
  else if op = 99 then if j < x then y+j else if j < x+y then j-x else j
  else if op = 100 then if y ≤ j ∧ j < y+x then y+x-1-(j-y) else j
  else if op = 101 then j+x
  else if op = 103 then if j = 0 then x else if j = x then 0 else j
  else if op = 104 then if j = 0 then n else j-1
  else if op = 107 then n-x+j else j

theorem within (op n x y j : Nat) (ok : need op x y ≤ n) (h : j < width op n x) :
    slot op n x y j < n ∨ (op = 104 ∧ j = 0 ∧ slot op n x y j = n) := by
  unfold need at ok
  unfold width at h
  unfold slot
  repeat' first | omega | split | split at ok | split at h

theorem rollInverse (n x j : Nat) :
    slot 97 n x 0 (slot 98 n x 0 j) = j := by
  simp [slot]
  repeat' first | omega | split

def run (op n x y missing gas : Nat) : Nat × Nat × List Nat :=
  let f := fault op n x y missing
  let cost := if f = 0 then 23 else 68
  if gas < 18 then (14,18,[18]) else if gas < cost then (14,cost,[cost])
  else if f ≠ 0 then (f,68,[0])
  else (0,23,(List.range (width op n x)).map (slot op n x y))

theorem success (op n x y m g : Nat) :
    (run op n x y m g).1 = 0 ↔ fault op n x y m = 0 ∧ g ≥ 23 := by
  unfold run
  dsimp only
  by_cases h : fault op n x y m = 0 <;> simp [h] <;> repeat' first | omega | split

end Machine.Dynamic
#print axioms Machine.Dynamic.within
#print axioms Machine.Dynamic.rollInverse
#print axioms Machine.Dynamic.success

namespace Machine.Tuples

-- Bottom-first observations, with explicit tuple delimiters.
def wrap (xs : List Nat) := 1002 :: xs ++ [1003]
def nil := 1000
def truth := 1001

def update (xs : List Nat) (i v : Nat) :=
  if i ≥ xs.length ∧ v = nil then xs
  else (xs ++ List.replicate (i+1-xs.length) nil).set i v

theorem updateLength (xs : List Nat) (i v : Nat) :
    (update xs i v).length = if v = nil then xs.length else max xs.length (i+1) := by
  unfold update
  by_cases hv : v = nil <;> by_cases hi : i ≥ xs.length <;> simp [hv,hi] <;> omega

theorem quietNull (xs : List Nat) (i : Nat) (h : xs.length ≤ i) :
    update xs i nil = xs := by simp [update,h]

theorem packSplit (xs : List Nat) (n : Nat) :
    xs.take (xs.length-n) ++ xs.drop (xs.length-n) = xs := List.take_append_drop _ _

abbrev Trial := Nat × Nat × List Nat

def typed (k n i shape : Nat) : Trial :=
  let xs := List.range n
  let absent := shape = 1 ∨ shape = 5
  let invalid := absent ∨ shape = 2
  let v := if shape ≥ 4 then nil else 777
  if i > 255 ∨ (i = 255 ∧ (k = 1 ∨ 5 ≤ k ∧ k ≤ 7)) then (5,0,[])
  else if k = 9 then (0,0,[if invalid then truth else n])
  else if k = 10 then (0,0,[if invalid then 0 else truth])
  else if shape = 2 ∨ (absent ∧ k ≠ 6 ∧ k ≠ 7) then (7,0,[])
  else match k with
  | 0 => if i ≤ n then (0,i,xs.take (n-i) ++ wrap (xs.drop (n-i))) else (2,0,[])
  | 1 => if i < n then (0,0,[i]) else (5,0,[])
  | 2 => if n = i then (0,n,xs) else (7,0,[])
  | 3 => if n ≥ i then (0,i,xs.take i) else (7,0,[])
  | 4 => if n ≤ i then (0,n,xs ++ [n]) else (7,0,[])
  | 5 => if i < n then (0,n,wrap (xs.set i v)) else (5,0,[])
  | 6 => (0,0,[xs[i]?.getD nil])
  | 7 =>
    if n ≤ i ∧ v = nil then (0,0,if absent then [nil] else wrap xs)
    else let ys := update xs i v; (0,ys.length,wrap ys)
  | 8 => (0,0,[n])
  | 11 => if n > 0 then (0,0,[n-1]) else (7,0,[])
  | 12 => if n < 255 then (0,n+1,wrap (xs ++ [v])) else (7,0,[])
  | _ => if n > 0 then (0,n-1,wrap xs.dropLast ++ [n-1]) else (7,0,[])

def trial (op n arg shape : Nat) : Trial :=
  if op = 256 then (0,0,[nil])
  else if op = 0 ∧ shape = 3 then typed 0 0 0 0
  else if shape = 3 then (2,0,[])
  else if op = 257 then (0,0,[if shape = 1 then truth else 0])
  else if op ≥ 176 then
    let digits := if op < 192 then [op%16/4,op%4] else [op%64/16,op%16/4,op%4]
    if shape ≠ 0 then (7,0,[])
    else if digits.all (· < n) then (0,0,[digits.foldl (fun a x => 4*a+x) 0])
    else (5,0,[])
  else if op ≥ 160 then
    let rotate := op%4 ≥ 2
    if n = 0 ∨ (rotate ∧ n < 2) then (2,0,[])
    else if shape = 1 then (7,0,[])
    else
      let zeros := if (arg = 0) ↔ (op%2 = 1) then List.replicate (if op ≥ 164 then 2 else 1) nil else []
      let rest := if n = 2 then [777] else []
      (0,0,(if rotate then zeros ++ rest else rest ++ zeros) ++ [arg])
  else if op ≥ 128 then typed (op-128) n arg shape
  else typed (op/16) n (op%16) shape

def meter (base g : Nat) (t : Trial) : Trial :=
  let (f,extra,values) := t
  let cost := base + extra
  let total := if f = 0 then cost+5 else base+50
  if g < base then (14,base,[base])
  else if g < cost then (14,cost,[cost])
  else if g < total then (14,total,[total])
  else if f ≠ 0 then (f,total,[0]) else (0,total,values)

theorem completes (base g extra : Nat) (xs : List Nat) :
    (meter base g (0,extra,xs)).1 = 0 ↔ base + extra + 5 ≤ g := by
  simp [meter]
  repeat' first | omega | split

theorem exception (base g f : Nat) (xs : List Nat) (h : f ≠ 0) (ok : base + 50 ≤ g) :
    meter base g (f,0,xs) = (f,base+50,[0]) := by
  simp [meter,h,show ¬g < base by omega,show ¬g < base+50 by omega]

end Machine.Tuples
#print axioms Machine.Tuples.updateLength
#print axioms Machine.Tuples.quietNull
#print axioms Machine.Tuples.packSplit
#print axioms Machine.Tuples.completes
#print axioms Machine.Tuples.exception

open Machine.Tuples in
theorem Machine.Tuples.emptyPack :
    meter 26 31 (trial 0 0 0 3) = (0,31,wrap []) := by rfl
#print axioms Machine.Tuples.emptyPack

namespace Machine.Literal

-- None represents NaN. The signed value is checked at the push boundary.
def signed (x half : Nat) : Int :=
  if x < half then x else (x : Int) - 2 * half

def tiny (x : Nat) : Int := if x < 11 then x else (x : Int) - 16

def push (x : Int) : Nat × Option Int :=
  if -(2^256) ≤ x ∧ x < 2^256 then (0,some x) else (4,none)

def read (op : Nat) (args : List Nat) : Nat × Option Int :=
  let a := args.headD 0
  if op < 128 then push (tiny (op-112))
  else if args.isEmpty then (6,none)
  else if op = 128 then push (signed a 128)
  else if op = 129 then
    if args.length ≠ 2 then (6,none)
    else push (signed (a*256+args[1]!) 32768)
  else if op = 130 then
    let n := a/8+2
    if n > 32 ∨ args.length ≠ n+1 then (6,none)
    else push (signed (args.tail.foldl (fun acc b => acc*256+b) (a%8)) (4*256^n))
  else if op = 131 then if a = 255 then (0,none) else push (2^(a+1))
  else if op = 132 then push (2^(a+1)-1)
  else push (-(2^(a+1)))

def base (op : Nat) (args : List Nat) : Nat :=
  if op < 128 then 18 else if op = 129 then 34 else if op = 130 then
    if args.headD 0 ≥ 248 then 10 else 23
  else 26

def run (cost budget : Nat) (result : Nat × Option Int) : Nat × Nat × Option Int :=
  let total := cost + if result.1 = 0 then 5 else 50
  if budget < cost then (14,cost,some cost)
  else if budget < total then (14,total,some total)
  else if result.1 = 0 then (0,total,result.2) else (result.1,total,some 0)

theorem signedRange (x h : Nat) (ok : x < 2*h) :
    -(h : Int) ≤ signed x h ∧ signed x h < h := by
  unfold signed; split <;> omega

theorem inverse (x h : Nat) (ok : x < 2*h) :
    (if signed x h < 0 then signed x h + 2*h else signed x h) = x := by
  unfold signed; split <;> split <;> omega

theorem nibble (x : Nat) (ok : x < 16) :
    tiny x = ((x+5)%16 : Nat) - (5 : Int) := by
  unfold tiny; split <;> omega

theorem fits (x : Int) : (push x).1 = 0 ↔ -(2^256) ≤ x ∧ x < 2^256 := by
  unfold push; split <;> simp_all

theorem pushed (c g : Nat) (x : Option Int) (enough : c+5 ≤ g) :
    run c g (0,x) = (0,c+5,x) := by
  simp [run,show ¬g < c by omega,show ¬g < c+5 by omega]

theorem fault (c g f : Nat) (x : Option Int) (bad : f ≠ 0) (enough : c+50 ≤ g) :
    run c g (f,x) = (f,c+50,some 0) := by
  simp [run,bad,show ¬g < c by omega,show ¬g < c+50 by omega]

end Machine.Literal
#print axioms Machine.Literal.signedRange
#print axioms Machine.Literal.inverse
#print axioms Machine.Literal.nibble
#print axioms Machine.Literal.fits
#print axioms Machine.Literal.pushed
#print axioms Machine.Literal.fault

namespace Machine.Arithmetic

def eval (op a : Nat) (x y : Int) : Int :=
  let k := Literal.signed a 128
  match op with
  | 0 => x + y
  | 1 => x - y
  | 2 => y - x
  | 3 => -y
  | 4 => y + 1
  | 5 => y - 1
  | 6 => y + k
  | _ => if op = 7 then y*k else x*y

def result (quiet : Bool) (n : Option Int) : Nat × Option Int :=
  match n with
  | none => (if quiet then 0 else 4,none)
  | some x =>
    let r := Literal.push x
    if quiet then (0,r.2) else r

def step (op a left top : Nat) (x y : Int) (quiet : Bool) : Nat × Option Int :=
  let binary := op ≤ 2 ∨ op = 8
  if top = 0 ∨ (binary ∧ left = 0) then (2,none)
  else if top = 1 ∨ (binary ∧ left = 1) then (7,none)
  else result quiet (if top = 2 ∨ (binary ∧ left = 2) then none else some (eval op a x y))

theorem normal (x : Int) :
    (result false (some x)).1 = 0 ↔ -(2^256) ≤ x ∧ x < 2^256 := by
  exact Literal.fits x

theorem quietValue (x : Int) :
    (result true (some x)).2 = some x ↔ -(2^256) ≤ x ∧ x < 2^256 := by
  simp [result,Literal.push]; split <;> simp_all

theorem quietSuccess (x : Option Int) : (result true x).1 = 0 := by
  cases x <;> rfl

theorem reverse (a : Nat) (x y : Int) : eval 2 a x y = eval 1 a y x := rfl

theorem cancel (a : Nat) (x y : Int) : eval 1 a (eval 0 a x y) y = x := by
  simp [eval]

theorem underflow (op a tag : Nat) (x y : Int) (q : Bool) (binary : op ≤ 2 ∨ op = 8) :
    step op a 0 tag x y q = (2,none) := by
  simp [step,binary]

end Machine.Arithmetic
#print axioms Machine.Arithmetic.normal
#print axioms Machine.Arithmetic.quietValue
#print axioms Machine.Arithmetic.quietSuccess
#print axioms Machine.Arithmetic.reverse
#print axioms Machine.Arithmetic.cancel
#print axioms Machine.Arithmetic.underflow

namespace Machine.Comparison

def sign (x y : Int) : Int := if x < y then -1 else if y < x then 1 else 0
def flag (p : Prop) [Decidable p] : Int := if p then -1 else 0

def eval (op a : Nat) (x y : Int) : Int :=
  let k := Literal.signed a 128
  match op with
  | 24 => sign y 0
  | 25 => flag (x < y)
  | 26 => flag (x = y)
  | 27 => flag (x ≤ y)
  | 28 => flag (x > y)
  | 29 => flag (x ≠ y)
  | 30 => flag (x ≥ y)
  | 31 => sign x y
  | 32 => flag (y = k)
  | 33 => flag (y < k)
  | 34 => flag (y > k)
  | 35 => flag (y ≠ k)
  | 36 => 0
  | _ => y

def step (op a left top : Nat) (x y : Int) (quiet : Bool) : Nat × Option Int :=
  let binary := 25 ≤ op ∧ op ≤ 31
  if top = 0 ∨ (binary ∧ left = 0) then (2,none)
  else if top = 1 ∨ (binary ∧ left = 1) then (7,none)
  else if op = 36 then (0,some (flag (top = 2)))
  else if top = 2 ∨ (binary ∧ left = 2) then (if quiet then 0 else 4,none)
  else (0,some (eval op a x y))

theorem opposite (x y : Int) : sign x y = -sign y x := by
  unfold sign
  repeat' split
  all_goals omega

theorem zero (x y : Int) : sign x y = 0 ↔ x = y := by
  unfold sign
  repeat' split
  all_goals omega

theorem less (x y : Int) : sign x y = -1 ↔ x < y := by
  unfold sign
  repeat' split
  all_goals omega

theorem complements (x y : Int) : eval 27 0 x y + eval 28 0 x y = -1 := by
  simp only [eval,flag]
  repeat' split
  all_goals omega

theorem immediate (a : Nat) (x : Int) :
    eval 33 a 0 x = eval 25 0 x (Literal.signed a 128) := rfl

theorem detect : step 36 0 0 2 0 0 false = (0,some (-1)) := rfl

theorem check (x : Int) : step 37 0 0 3 0 x false = (0,some x) := rfl

end Machine.Comparison
#print axioms Machine.Comparison.opposite
#print axioms Machine.Comparison.zero
#print axioms Machine.Comparison.less
#print axioms Machine.Comparison.complements
#print axioms Machine.Comparison.immediate
#print axioms Machine.Comparison.detect
#print axioms Machine.Comparison.check

namespace Machine.Bits

def logic (op : Nat) (a b : BitVec 257) : BitVec 257 :=
  match op with
  | 16 => a &&& b
  | 17 => a ||| b
  | 18 => a ^^^ b
  | _ => ~~~b

def width (signed : Bool) (x : Int) : Nat :=
  let n := if x < 0 then (-x-1).toNat else x.toNat
  (if n = 0 then 0 else n.log2 + 1) + (if signed ∧ x ≠ 0 then 1 else 0)

def fits (signed : Bool) (n : Nat) (x : Int) : Prop :=
  if signed then -(2^n) ≤ 2*x ∧ 2*x < 2^n else 0 ≤ x ∧ x < 2^n

def step (op a left top : Nat) (x y : Int) (quiet : Bool) : Nat × Option Int := by
  let dynamic := op = 40 ∨ op = 41
  let binary := dynamic ∨ (16 ≤ op ∧ op ≤ 18)
  let invalid := (if quiet then 0 else 5, @none Int)
  let failed := Arithmetic.result quiet none
  letI (s : Bool) (n : Nat) (v : Int) : Decidable (fits s n v) := by unfold fits; split <;> infer_instance
  exact if top = 0 ∨ (binary ∧ left = 0) then (2,none)
    else if top = 1 then (7,none)
    else if dynamic ∧ (top = 2 ∨ y < 0 ∨ y > 1023) then (5,none)
    else if binary ∧ left = 1 then (7,none)
    else if op ≥ 42 then
      if top = 2 ∨ (op = 43 ∧ y < 0) then invalid
      else (0,some (width (op == 42) y : Nat))
    else if top = 2 ∨ (binary ∧ left = 2) then failed
    else if op ≤ 19 then (0,some (logic op (.ofInt 257 x) (.ofInt 257 y)).toInt)
    else
      let z := if dynamic then x else y
      let limit := if dynamic then y.toNat else a+1
      if fits (op == 20 || op == 40) limit z then (0,some z) else failed

theorem selfAnd (x : BitVec 257) : logic 16 x x = x := BitVec.and_self
theorem selfOr (x : BitVec 257) : logic 17 x x = x := BitVec.or_self
theorem selfXor (x : BitVec 257) : logic 18 x x = 0 := BitVec.xor_self
theorem twice (x : BitVec 257) : logic 19 x (logic 19 x x) = x := BitVec.not_not

theorem signedZero (x : Int) : fits true 0 x ↔ x = 0 := by
  simp [fits]; omega

theorem unsignedZero (x : Int) : fits false 0 x ↔ x = 0 := by
  simp [fits]; omega

theorem rejectNegative (n : Nat) (x : Int) (h : x < 0) : ¬fits false n x := by
  simp [fits]; omega

theorem limit (q : Bool) (x y : Int) (h : 1023 < y) :
    step 40 0 1 3 x y q = (5,none) := by
  simp [step,h]

end Machine.Bits
#print axioms Machine.Bits.selfAnd
#print axioms Machine.Bits.selfOr
#print axioms Machine.Bits.selfXor
#print axioms Machine.Bits.twice
#print axioms Machine.Bits.signedZero
#print axioms Machine.Bits.unsignedZero
#print axioms Machine.Bits.rejectNegative
#print axioms Machine.Bits.limit

namespace Machine.Shift

def value (op n : Nat) (v : Int) : Int :=
  if op = 11 ∨ op = 13 then v / 2^n else v * 2^n

def step (op a left top : Nat) (x y : Int) (quiet : Bool) : Nat × Option Int :=
  let binary := op = 12 ∨ op = 13
  let bad := op ≥ 12 ∧ (top = 2 ∨ y < 0 ∨ y > 1023)
  if top = 0 ∨ (binary ∧ left = 0) then (2,none)
  else if top = 1 then (7,none)
  else if bad ∧ ¬quiet then (5,none)
  else if binary ∧ left = 1 then (7,none)
  else if bad ∨ top = 2 ∨ (binary ∧ left = 2) then Arithmetic.result quiet none
  else
    let n := if op ≥ 12 then y.toNat else a+1
    let v := if op = 14 then 1 else if binary then x else y
    -- Versions 16 and 17 reject even zero once the five native words
    -- cannot hold the shift. Keep value as the mathematical operation.
    if op = 12 ∧ v = 0 ∧ n ≥ 260 then Arithmetic.result quiet none
    else Arithmetic.result quiet (some (value op n v))

theorem cancel (n : Nat) (x : Int) : value 13 n (value 12 n x) = x := by
  simp [value, Int.mul_ediv_cancel, show (2:Int)^n ≠ 0 from Int.ne_of_gt (Int.pow_pos (by decide))]

theorem right (n : Nat) (x : Int) : value 11 n x = value 13 n x := by simp [value]
theorem left (n : Nat) (x : Int) : value 10 n x = value 12 n x := by simp [value]
theorem floorNegative : value 13 1 (-3) = -2 := by decide
theorem zero (n : Nat) : value 12 n 0 = 0 := by simp [value]
theorem rangeBeforeNull (x y : Int) (h : y > 1023) :
    step 12 0 1 3 x y false = (5,none) := by simp [step,h]
theorem quietNull (x y : Int) : step 12 0 1 3 x y true = (7,none) := by simp [step]

theorem storedZero (n : Nat) (lo : 260 ≤ n) (hi : n ≤ 1023) (q : Bool) :
    step 12 0 3 3 0 n q = (if q then 0 else 4,none) := by
  have h : ¬ (n : Int) > 1023 := by omega
  have nonnegative : ¬ (n : Int) < 0 := by omega
  simp [step, h, nonnegative, lo, Arithmetic.result]

set_option exponentiation.threshold 260 in
theorem lastZero : step 12 0 3 3 0 259 false = (0,some 0) := by decide

end Machine.Shift
#print axioms Machine.Shift.cancel
#print axioms Machine.Shift.right
#print axioms Machine.Shift.left
#print axioms Machine.Shift.floorNegative
#print axioms Machine.Shift.zero
#print axioms Machine.Shift.rangeBeforeNull
#print axioms Machine.Shift.quietNull
#print axioms Machine.Shift.storedZero
#print axioms Machine.Shift.lastZero

namespace Machine.Extrema

def step (op _a left top : Nat) (x y : Int) (quiet : Bool) : Nat × Option Int :=
  let binary := op ≠ 51
  if top = 0 ∨ (binary ∧ left = 0) then (2,none)
  else if top = 1 ∨ (binary ∧ left = 1) then (7,none)
  else if top = 2 ∨ (binary ∧ left = 2) then Arithmetic.result quiet none
  else Arithmetic.result quiet (some (if op = 51 then (y.natAbs : Int)
    else if op = 49 then max x y else min x y))

def pair (l t : Nat) (x y : Int) (q : Bool) :=
  (step 50 0 l t x y q, step 49 0 l t x y q)

theorem ordered (x y : Int) : min x y ≤ max x y := by omega

theorem permutation (x y : Int) :
    (min x y, max x y) = (x,y) ∨ (min x y, max x y) = (y,x) := by
  simp; omega

theorem both (x y : Int) (q : Bool) (a : -(2^256) ≤ x) (b : x < 2^256)
    (c : -(2^256) ≤ y) (d : y < 2^256) :
    pair 3 3 x y q = ((0,some (min x y)),(0,some (max x y))) := by
  have lo : -(2^256) ≤ min x y ∧ min x y < 2^256 := by omega
  have hi : -(2^256) ≤ max x y ∧ max x y < 2^256 := by omega
  have pl : Literal.push (min x y) = (0,some (min x y)) := ite_eq_left lo
  have ph : Literal.push (max x y) = (0,some (max x y)) := ite_eq_left hi
  cases q <;> simp [pair, step, Arithmetic.result, pl, ph]

theorem quietPair (x y : Int) :
    pair 2 3 x y true = ((0,none),(0,none)) ∧
    pair 3 2 x y true = ((0,none),(0,none)) := by
  simp [pair, step, Arithmetic.result]

theorem absLimit (x : Int) :
    step 51 0 0 3 0 x false = (0,some (x.natAbs : Int)) ↔
      -(2^256) < x ∧ x < 2^256 := by
  simp [step, Arithmetic.result, Literal.push]
  omega

theorem absQuiet : step 51 0 0 3 0 (-(2^256)) true = (0,none) := by decide

end Machine.Extrema
#print axioms Machine.Extrema.ordered
#print axioms Machine.Extrema.permutation
#print axioms Machine.Extrema.both
#print axioms Machine.Extrema.quietPair
#print axioms Machine.Extrema.absLimit
#print axioms Machine.Extrema.absQuiet

namespace Machine.Slices

def flag (p : Bool) : Int := if p then -1 else 0

def edge (proper : Bool) (a b : List Nat) : Bool :=
  a.isPrefixOf b && (!proper || a.length < b.length)

def eval (op refs : Nat) (x y : List Nat) : Int :=
  if op = 0 then flag (y.isEmpty && refs == 0)
  else if op = 1 then flag y.isEmpty
  else if op = 2 then flag (refs == 0)
  else if op = 3 then flag (y.head? == some 1)
  else if op = 4 then (if x < y then -1 else if y < x then 1 else 0)
  else if op = 5 then flag (x == y)
  else if op ≥ 16 then
    let a := if op < 18 then y else y.reverse
    (a.takeWhile (· == op%2)).length
  else
    let a := if op%2 = 0 then x else y
    let b := if op%2 = 0 then y else x
    flag (if op ≥ 12 then edge (decide (op%4 ≥ 2)) a.reverse b.reverse
      else edge (decide (op%4 ≥ 2)) a b)

def step (op l t refs : Nat) (x y : List Nat) : Nat × Option Int :=
  let binary := 4 ≤ op ∧ op < 16
  if t = 0 ∨ (binary ∧ l = 0) then (2,none)
  else if t = 1 ∨ (binary ∧ l = 1) then (7,none)
  else (0,some (eval op refs x y))

theorem properShorter (a b : List Nat) (ok : edge true a b = true) :
    a.length < b.length := by
  simp [edge] at ok
  exact ok.2

theorem prefixSelf (a : List Nat) : edge false a a = true := by
  simp [edge]

theorem suffixSelf (a : List Nat) (r : Nat) : eval 12 r a a = -1 := by
  simp [eval, prefixSelf, flag]

theorem properSelf (a : List Nat) (r : Nat) : eval 10 r a a = 0 := by
  simp [eval, edge, flag]

theorem emptyRefs (r : Nat) (a : List Nat) :
    eval 0 r a [] = -1 ↔ r = 0 := by
  simp [eval, flag]

theorem reversePrefix (x y : List Nat) (r : Nat) :
    eval 9 r x y = eval 8 r y x := by rfl

theorem reverseSuffix (x y : List Nat) (r : Nat) :
    eval 15 r x y = eval 14 r y x := by rfl

theorem underflow (x y : List Nat) (r : Nat) :
    step 5 0 1 r x y = (2,none) := by rfl

end Machine.Slices
#print axioms Machine.Slices.properShorter
#print axioms Machine.Slices.prefixSelf
#print axioms Machine.Slices.suffixSelf
#print axioms Machine.Slices.properSelf
#print axioms Machine.Slices.emptyRefs
#print axioms Machine.Slices.reversePrefix
#print axioms Machine.Slices.reverseSuffix
#print axioms Machine.Slices.underflow

namespace Machine.Capacity

-- The fixture tags encode missing, null, negative and then n + 3 for n ≥ 0.
def arg (tag limit : Nat) : Nat :=
  if tag = 1 then 7 else if tag < 3 ∨ tag > limit + 3 then 5 else 0

def check (quiet : Bool) (bits refs data links : Nat) : Nat × List Int :=
  if data ≤ bits ∧ links ≤ refs then (0, if quiet then [-1] else [])
  else if quiet then (0, [0]) else (9, [])

def step (k tag bits refs x y : Nat) : Nat × List Int :=
  let mode := k % 4
  let pair := k < 8 ∧ mode = 3
  if tag = 0 ∨ (k < 8 ∧ x = 0) ∨ (pair ∧ y = 0) then (2, [])
  else if pair ∧ arg y 4 ≠ 0 then (arg y 4, [])
  else if k < 8 ∧ arg x 1023 ≠ 0 then (arg x 1023, [])
  else if tag ≠ 2 then (7, [])
  else if k ≥ 9 then
    (0, (if mode = 2 then [] else [Int.ofNat bits]) ++
        (if mode = 1 then [] else [Int.ofNat refs]))
  else check (decide (k > 4)) bits refs (if mode = 2 then 0 else x - 3)
         (if mode = 1 then 0 else if mode = 2 then x - 3 else y - 3)

def run (budget : Nat) (out : Nat × List Int) : Nat × Nat × List Int :=
  let (code,gas,_) := Literal.run 26 budget (out.1, none)
  (code,gas,if code = 0 then out.2 else if code = 14 then [Int.ofNat gas] else [0])

theorem range (v limit : Nat) : arg (v+3) limit = 0 ↔ v ≤ limit := by
  unfold arg
  split <;> try omega
  split <;> omega

theorem sufficient (b r x y : Nat) :
    check false b r x y = (0,[]) ↔ x ≤ b ∧ y ≤ r := by
  simp [check]

theorem quiet (b r x y : Nat) :
    check true b r x y = (0, [if x ≤ b ∧ y ≤ r then -1 else 0]) := by
  unfold check
  split <;> simp_all

theorem shortage (b r x y : Nat) (h : b < x ∨ r < y) :
    check false b r x y = (9,[]) := by
  simp [check, show ¬ (x ≤ b ∧ y ≤ r) by omega]

theorem order (b r : Nat) : step 11 2 b r 0 0 = (0, [Int.ofNat b, Int.ofNat r]) := by rfl

theorem topFirst (b r : Nat) : step 7 1 b r 1 8 = (5, []) := by rfl

theorem underflow (b r x : Nat) : step 3 2 b r x 0 = (2, []) := by
  simp [step]

theorem exhausted (out : Nat × List Int) (budget : Nat) (h : budget < 26) :
    run budget out = (14,26,[26]) := by
  simp [run, Literal.run, h]

end Machine.Capacity
#print axioms Machine.Capacity.range
#print axioms Machine.Capacity.sufficient
#print axioms Machine.Capacity.quiet
#print axioms Machine.Capacity.shortage
#print axioms Machine.Capacity.order
#print axioms Machine.Capacity.topFirst
#print axioms Machine.Capacity.underflow
#print axioms Machine.Capacity.exhausted

namespace Machine.Windows

-- Absolute half-open intervals. The replay starts with both origins zero.
structure Span where
  start : Nat
  size : Nat
  deriving DecidableEq, Repr

def Span.stop (s : Span) := s.start + s.size

def cut (mode : Nat) (s : Span) (x y : Nat) : Span :=
  match mode with
  | 0 => ⟨s.start, x⟩
  | 1 => ⟨s.start + x, s.size - x⟩
  | 2 => ⟨s.stop - x, x⟩
  | 3 => ⟨s.start, s.size - x⟩
  | _ => ⟨s.start + x, y⟩

def frame (b r : Span) : List Int :=
  [Int.ofNat b.start, Int.ofNat b.stop, Int.ofNat r.start, Int.ofNat r.stop]

def applyCut (k : Nat) (b r : Span) (x y z w : Nat) : Nat × List Int :=
  if x + z ≤ b.size ∧ y + w ≤ r.size then
    if k = 0x36 ∨ k = 0x37 then
      (0, frame (cut 0 b x 0) (cut 0 r y 0) ++ frame (cut 1 b x 0) (cut 1 r y 0) ++
          (if k = 0x37 then [-1] else []))
    else (0, frame (cut (k % 16) b x z) (cut (k % 16) r y w))
  else if k = 0x37 then (0, frame b r ++ [0]) else (9, [])

-- Four operand slots stand for the bit and reference offsets, then widths.
-- Tags follow Capacity.arg. Unused slots have tag zero.
def step (k tag bits refs a b c d : Nat) : Nat × List Int :=
  let pair := k ≥ 0x30
  let both := k = 0x34
  if tag = 0 ∨ a = 0 ∨ (pair ∧ b = 0) ∨ ((both ∨ k = 0x24) ∧ c = 0) ∨ (both ∧ d = 0)
    then (2, [])
  else if both ∧ Capacity.arg d 4 ≠ 0 then (Capacity.arg d 4, [])
  else if (both ∨ k = 0x24) ∧ Capacity.arg c 1023 ≠ 0 then (Capacity.arg c 1023, [])
  else if pair ∧ Capacity.arg b 4 ≠ 0 then (Capacity.arg b 4, [])
  else if Capacity.arg a 1023 ≠ 0 then (Capacity.arg a 1023, [])
  else if tag ≠ 2 then (7, [])
  else applyCut k ⟨0,bits⟩ ⟨0,refs⟩ (a-3) (if pair then b-3 else 0)
         (if both ∨ k = 0x24 then c-3 else 0) (if both then d-3 else 0)

theorem inside (s : Span) (m x y : Nat) (h : x + y ≤ s.size) :
    s.start ≤ (cut m s x y).start ∧ (cut m s x y).stop ≤ s.stop := by
  unfold cut
  split <;> simp only [Span.stop] <;> omega

theorem suffixAnchor (s : Span) : cut 2 s 0 0 = ⟨s.stop, 0⟩ := by rfl

theorem suffixWindow (b r : Span) (x : Nat) (h : x ≤ b.size) :
    applyCut 0x22 b r x 0 0 0 =
      (0,[Int.ofNat (b.stop - x), Int.ofNat b.stop, Int.ofNat r.stop, Int.ofNat r.stop]) := by
  simp [applyCut, h, frame, cut, Span.stop, Nat.sub_add_cancel (show x ≤ b.start + b.size by omega)]

theorem splitAdjacent (s : Span) (x : Nat) :
    (cut 0 s x 0).stop = (cut 1 s x 0).start := by rfl

theorem splitConserves (s : Span) (x : Nat) (h : x ≤ s.size) :
    (cut 0 s x 0).size + (cut 1 s x 0).size = s.size ∧
    (cut 1 s x 0).stop = s.stop := by
  simp only [cut, Span.stop]
  omega

theorem substring (s : Span) (x y : Nat) :
    cut 4 s x y = cut 0 (cut 1 s x 0) y 0 := by rfl

theorem subsliceFits (s : Span) (x y : Nat) :
    x + y ≤ s.size ↔ x ≤ s.size ∧ y ≤ (cut 1 s x 0).size := by
  simp only [cut]
  omega

theorem quietRestore (b r : Span) (x y : Nat) (h : b.size < x ∨ r.size < y) :
    applyCut 0x37 b r x y 0 0 = (0, frame b r ++ [0]) := by
  simp [applyCut, show ¬ (x ≤ b.size ∧ y ≤ r.size) by omega]

theorem strictShortage (b r : Span) (k x y z w : Nat) (hk : k ≠ 0x37)
    (h : b.size < x + z ∨ r.size < y + w) : applyCut k b r x y z w = (9, []) := by
  simp [applyCut, hk, show ¬ (x + z ≤ b.size ∧ y + w ≤ r.size) by omega]

theorem topFirst (b r : Nat) : step 0x34 1 b r 1 1 1 8 = (5, []) := by rfl

theorem missingFirst (b r a c d : Nat) : step 0x34 2 b r a 0 c d = (2, []) := by
  simp [step]

end Machine.Windows
#print axioms Machine.Windows.inside
#print axioms Machine.Windows.suffixAnchor
#print axioms Machine.Windows.suffixWindow
#print axioms Machine.Windows.splitAdjacent
#print axioms Machine.Windows.splitConserves
#print axioms Machine.Windows.substring
#print axioms Machine.Windows.subsliceFits
#print axioms Machine.Windows.quietRestore
#print axioms Machine.Windows.strictShortage
#print axioms Machine.Windows.topFirst
#print axioms Machine.Windows.missingFirst

namespace Machine.Begins

-- Drop the rightmost marker and its padding. All-zero fields encode empty.
def unpad (raw : List Nat) : List Nat :=
  ((raw.reverse.dropWhile (· == 0)).drop 1).reverse

def check (quiet : Bool) (data pat : List Nat) (refs : Nat) : Nat × List Int :=
  if pat.isPrefixOf data then
    (0, [Int.ofNat pat.length, Int.ofNat data.length, 0, Int.ofNat refs] ++
      (if quiet then [-1] else []))
  else if quiet then (0,[0,Int.ofNat data.length,0,Int.ofNat refs,0])
  else (9,[])

def step (imm quiet : Bool) (len tag top refs : Nat) (data field : List Nat) :
    Nat × List Int :=
  if imm && decide (field.length < 8*len + 3) then (6,[])
  else if tag = 0 ∨ (!imm && top == 0) then (2,[])
  else if tag = 1 ∨ (!imm && top == 1) then (7,[])
  else check quiet data (if imm then unpad field else field) refs

theorem unpadMarker (xs : List Nat) (n : Nat) :
    unpad (xs ++ [1] ++ List.replicate n 0) = xs := by
  simp [unpad]

theorem zeros (n : Nat) : unpad (List.replicate n 0) = [] := by
  simp [unpad]

theorem matching (pat rest : List Nat) (quiet : Bool) (refs : Nat) :
    check quiet (pat ++ rest) pat refs =
      (0, [Int.ofNat pat.length, Int.ofNat (pat.length + rest.length),0,Int.ofNat refs] ++
        (if quiet then [-1] else [])) := by
  simp [check]

theorem exact (pat data : List Nat) (refs : Nat) :
    (check false data pat refs).1 = 0 ↔ pat ++ data.drop pat.length = data := by
  constructor
  · intro ok
    unfold check at ok
    split at ok
    · rename_i hit
      obtain ⟨tail,rfl⟩ := List.isPrefixOf_iff_prefix.mp hit
      simp
    · contradiction
  · intro h
    have hit : pat.isPrefixOf data = true :=
      List.isPrefixOf_iff_prefix.mpr ⟨data.drop pat.length,h⟩
    simp [check,hit]

theorem quietMiss (x p : List Nat) (refs : Nat) (h : p.isPrefixOf x = false) :
    check true x p refs = (0,[0,Int.ofNat x.length,0,Int.ofNat refs,0]) := by
  simp [check,h]

theorem strictMiss (x p : List Nat) (refs : Nat) (h : p.isPrefixOf x = false) :
    check false x p refs = (9,[]) := by
  simp [check,h]

theorem shortFirst (quiet : Bool) (n a b r : Nat) (x p : List Nat)
    (h : p.length < 8*n + 3) : step true quiet n a b r x p = (6,[]) := by
  simp [step,h]

theorem missingFirst (q : Bool) (x p : List Nat) (r : Nat) :
    step false q 0 1 0 r x p = (2,[]) := by rfl

theorem samePrefix (q : Bool) (r n z : Nat) (x p : List Nat)
    (h : p.length + 1 + z = 8*n + 3) :
    step true q n 2 0 r x (p ++ [1] ++ List.replicate z 0) =
      step false q 0 2 2 r x p := by
  have hn : ¬ p.length + (z + 1) < 8*n + 3 := by omega
  simp only [step, unpadMarker]
  simp [hn]

end Machine.Begins
#print axioms Machine.Begins.unpadMarker
#print axioms Machine.Begins.zeros
#print axioms Machine.Begins.matching
#print axioms Machine.Begins.exact
#print axioms Machine.Begins.quietMiss
#print axioms Machine.Begins.strictMiss
#print axioms Machine.Begins.shortFirst
#print axioms Machine.Begins.missingFirst
#print axioms Machine.Begins.samePrefix

namespace Machine.Reads

def leading (b : Nat) (xs : List Nat) := (xs.takeWhile (· == b)).length

def run (b refs : Nat) (xs : List Nat) : Nat × List Int :=
  let n := Int.ofNat (leading b xs)
  (0,[n,n,Int.ofNat xs.length,0,Int.ofNat refs])

-- The first result is the slot in the original list of references.
def reference (load : Bool) (i refs bits : Nat) : Nat × List Int :=
  if i < refs then
    (0,[Int.ofNat i] ++ (if load then [0,Int.ofNat bits,1,Int.ofNat refs] else []))
  else (9,[])

def step (k tag top refs : Nat) (xs : List Nat) : Nat × List Int :=
  let dyn := k = 0x48 ∨ k = 0x62
  let err := Capacity.arg top (if k = 0x48 then 3 else 1)
  if tag = 0 ∨ (dyn ∧ top = 0) then (2,[])
  else if dyn ∧ err ≠ 0 then (err,[])
  else if tag ≠ 2 then (7,[])
  else if k = 0xd4 then reference true 0 refs xs.length
  else if k = 0x48 then reference false (top - 3) refs xs.length
  else if k < 0x60 then reference false (k - 0x4c) refs xs.length
  else run (if k = 0x62 then top - 3 else k - 0x60) refs xs

theorem bounded (b : Nat) (xs : List Nat) : leading b xs ≤ xs.length := by
  have h := congrArg List.length (List.takeWhile_append_dropWhile (p := (· == b)) (l := xs))
  rw [List.length_append] at h
  exact Nat.le.intro h

theorem allEqual (n b : Nat) : leading b (List.replicate n b) = n := by
  simp [leading]

theorem firstChange (n b c : Nat) (rest : List Nat) (h : c ≠ b) :
    leading b (List.replicate n b ++ c :: rest) = n := by
  simp [leading,h]

theorem reconstruct (b : Nat) (xs : List Nat) :
    List.replicate (leading b xs) b ++ xs.drop (leading b xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = b
    · subst x
      unfold leading at *
      simp [List.replicate_succ,ih]
    · simp [leading,h]

theorem preload (i refs n : Nat) (h : i < refs) :
    reference false i refs n = (0,[Int.ofNat i]) := by simp [reference,h]

theorem shortage (load : Bool) (i refs n : Nat) (h : refs ≤ i) :
    reference load i refs n = (9,[]) := by simp [reference,Nat.not_lt.mpr h]

theorem consume (refs : Nat) (xs : List Nat) :
    step 0xd4 2 0 (refs+1) xs =
      (0,[0,0,Int.ofNat xs.length,1,Int.ofNat (refs+1)]) := by rfl

theorem fixedIndex (i refs : Nat) (xs : List Nat) (h : i < 4) :
    step (0x4c + i) 2 0 refs xs = step 0x48 2 (3+i) refs xs := by
  have hi : 0x4c + i < 0x60 := by omega
  have ha : 0x4c + i ≠ 0x48 := by omega
  have hb : 0x4c + i ≠ 0x62 := by omega
  have hc : 0x4c + i ≠ 0xd4 := by omega
  have ht : Capacity.arg (3+i) 3 = 0 := by
    unfold Capacity.arg
    split
    · omega
    split <;> omega
  simp [step,ha,hb,hc,hi,ht]

theorem dynamicBit (b refs : Nat) (xs : List Nat) (h : b ≤ 1) :
    step 0x62 2 (3+b) refs xs = step (0x60+b) 2 0 refs xs := by
  have : b = 0 ∨ b = 1 := by omega
  rcases this with rfl|rfl <;> rfl

theorem missingFirst (r : Nat) (xs : List Nat) : step 0x48 1 0 r xs = (2,[]) := by rfl

theorem rangeFirst (r : Nat) (xs : List Nat) : step 0x62 1 5 r xs = (5,[]) := by rfl

end Machine.Reads
#print axioms Machine.Reads.bounded
#print axioms Machine.Reads.allEqual
#print axioms Machine.Reads.firstChange
#print axioms Machine.Reads.reconstruct
#print axioms Machine.Reads.preload
#print axioms Machine.Reads.shortage
#print axioms Machine.Reads.consume
#print axioms Machine.Reads.fixedIndex
#print axioms Machine.Reads.dynamicBit
#print axioms Machine.Reads.missingFirst
#print axioms Machine.Reads.rangeFirst

namespace Machine.Loads

def split (pre quiet : Bool) (n refs x : Nat) : Nat × List Int :=
  if x ≤ n then
    (0, [0,Int.ofNat x,0,0] ++
      (if pre then [] else [Int.ofNat x,Int.ofNat n,0,Int.ofNat refs]) ++
      (if quiet then [-1] else []))
  else if quiet then
    (0, (if pre then [] else [0,Int.ofNat n,0,Int.ofNat refs]) ++ [0])
  else (9,[])

-- arg is an encoded stack item in dynamic mode, an unsigned byte otherwise.
def step (dyn pre quiet : Bool) (tag n refs arg : Nat) : Nat × List Int :=
  if !dyn && decide (arg > 255) then (6,[]) else
  if tag = 0 ∨ (dyn ∧ arg = 0) then (2,[])
  else if dyn ∧ Capacity.arg arg 1023 ≠ 0 then (Capacity.arg arg 1023,[])
  else if tag ≠ 2 then (7,[])
  else split pre quiet n refs (if dyn then arg - 3 else arg + 1)

theorem partition (n refs x : Nat) (h : x ≤ n) :
    split false false n refs x =
      (0,[0,Int.ofNat x,0,0,Int.ofNat x,Int.ofNat n,0,Int.ofNat refs]) := by
  simp [split,h]

theorem preload (n refs x : Nat) (h : x ≤ n) :
    split true false n refs x = (0,[0,Int.ofNat x,0,0]) := by
  simp [split,h]

theorem quietSuccess (n refs x : Nat) (pre : Bool) (h : x ≤ n) :
    split pre true n refs x = (0,(split pre false n refs x).2 ++ [-1]) := by
  simp [split,h]

theorem strictShort (n refs x : Nat) (pre : Bool) (h : n < x) :
    split pre false n refs x = (9,[]) := by
  simp [split,Nat.not_le.mpr h]

theorem restore (n refs x : Nat) (h : n < x) :
    split false true n refs x = (0,[0,Int.ofNat n,0,Int.ofNat refs,0]) := by
  simp [split,Nat.not_le.mpr h]

theorem flagOnly (n refs x : Nat) (h : n < x) : split true true n refs x = (0,[0]) := by
  simp [split,Nat.not_le.mpr h]

theorem fixedIsDynamic (pre quiet : Bool) (n refs field : Nat) (h : field ≤ 255) :
    step false pre quiet 2 n refs field = step true pre quiet 2 n refs (field+4) := by
  have ok : ¬ field > 255 := by omega
  have arg : Capacity.arg (field+4) 1023 = 0 := by
    unfold Capacity.arg
    split
    · omega
    split <;> omega
  have eq : field+4-3 = field+1 := by omega
  simp [step,arg,eq,ok]

theorem zeroWidth (n refs : Nat) :
    step true false false 2 n refs 3 =
      (0,[0,0,0,0,0,Int.ofNat n,0,Int.ofNat refs]) := by
  exact partition n refs 0 (Nat.zero_le _)

theorem missingFirst (pre q : Bool) (n refs : Nat) :
    step true pre q 1 n refs 0 = (2,[]) := by rfl

theorem rangeFirst (pre q : Bool) (n refs : Nat) :
    step true pre q 1 n refs 1027 = (5,[]) := by rfl

theorem truncated (pre q : Bool) (tag n refs : Nat) :
    step false pre q tag n refs 256 = (6,[]) := by rfl

end Machine.Loads
#print axioms Machine.Loads.partition
#print axioms Machine.Loads.preload
#print axioms Machine.Loads.quietSuccess
#print axioms Machine.Loads.strictShort
#print axioms Machine.Loads.restore
#print axioms Machine.Loads.flagOnly
#print axioms Machine.Loads.fixedIsDynamic
#print axioms Machine.Loads.zeroWidth
#print axioms Machine.Loads.missingFirst
#print axioms Machine.Loads.rangeFirst
#print axioms Machine.Loads.truncated

namespace Machine.Numbers

def big (bits : List Nat) : Nat := bits.foldl (fun v b => 2*v + b) 0

def little (bytes : Nat) (bits : List Nat) : Nat :=
  (List.range bytes).foldr (fun i v => big ((bits.drop (8*i)).take 8) + 256*v) 0

def value (le signed : Bool) (n : Nat) (bits : List Nat) : Int :=
  let raw := if le then little (n/8) bits else big (bits.take n) * 2^(n-bits.length)
  if signed && n != 0 then Literal.signed raw (2^(n-1)) else Int.ofNat raw

-- The driver compares 33 big-endian bytes, even for a zero-bit integer.
def encode (x : Int) : List Int :=
  let word := (x % 256^33).toNat
  (List.range 33).reverse.map fun i => Int.ofNat (word / 256^i % 256)

def load (le signed pre quiet : Bool) (n refs : Nat) (bits : List Nat) :
    Nat × List Int :=
  let window := fun lo => if pre then [] else [Int.ofNat lo,Int.ofNat bits.length,0,Int.ofNat refs]
  if n ≤ bits.length then
    (0,encode (value le signed n bits) ++ window n ++ (if quiet then [-1] else []))
  else if quiet then (0,window 0 ++ [0])
  else (9,[])

def step (k tag refs t : Nat) (bits : List Nat) : Nat × List Int :=
  let signed := k % 2 == 0
  let littleEndian := 0x50 ≤ k ∧ k < 0x60
  let arg := Capacity.arg t (if signed then 257 else 256)
  if (k ≥ 0xd2 ∨ (8 ≤ k ∧ k < 16)) ∧ t = 260 then (6,[])
  else if tag = 0 ∨ (k < 8 ∧ t = 0) then (2,[])
  else if k < 8 ∧ arg ≠ 0 then (arg,[])
  else if tag ≠ 2 then (7,[])
  else if 16 ≤ k ∧ k < 24 then
    (0,[0,Int.ofNat bits.length,0,Int.ofNat refs] ++
      encode (value false false (32*(k-15)) bits))
  else if littleEndian then
    load true signed (k%8 ≥ 4) (k%16 ≥ 8) (if k%4 < 2 then 32 else 64) refs bits
  else
    let mode := if k ≥ 0xd2 then k%2 else k%8
    load false signed (mode%4 ≥ 2) (mode ≥ 4) (t-3) refs bits

theorem encodeWidth (x : Int) : (encode x).length = 33 := by simp [encode]

theorem signBoundary (x n : Nat) (h : 0 < n) (hx : x < 2^n) :
    -(2^(n-1) : Int) ≤ Literal.signed x (2^(n-1)) ∧
      Literal.signed x (2^(n-1)) < (2^(n-1) : Int) := by
  have hn : 2^n = 2 * 2^(n-1) := by
    conv => lhs; rw [← Nat.sub_add_cancel h, Nat.pow_succ, Nat.mul_comm]
  rw [hn] at hx
  simpa using Literal.signedRange x (2^(n-1)) hx

theorem zeroWidth (signed : Bool) (bits : List Nat) : value false signed 0 bits = 0 := by
  simp [value,big]

theorem padded (n : Nat) (bits : List Nat) (h : bits.length ≤ n) :
    value false false n bits = Int.ofNat (big bits * 2^(n-bits.length)) := by
  simp [value,List.take_of_length_le h]

theorem bigBound (bits : List Nat) (h : ∀ b ∈ bits, b < 2) :
    big bits < 2^bits.length := by
  suffices rev : ∀ ys : List Nat, (∀ b ∈ ys.reverse, b < 2) →
      big ys.reverse < 2^ys.reverse.length by
    apply (by simpa using rev bits.reverse : (∀ b ∈ bits, b < 2) → big bits < 2^bits.length) h
  intro ys
  induction ys with
  | nil => intro; decide
  | cons b ys ih =>
    rw [List.reverse_cons]
    intro h
    have last : b < 2 := h b (by simp)
    have bound := ih (fun i hi => h i (by simp [hi]))
    unfold big at *
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_cons,List.length_nil,Nat.pow_succ]
    omega

theorem littlePair (bits : List Nat) :
    little 2 bits = big (bits.take 8) + 256 * big ((bits.drop 8).take 8) := by
  simp [little,List.range_succ]

theorem strictMiss (le s p : Bool) (n r : Nat) (xs : List Nat) (h : xs.length < n) :
    load le s p false n r xs = (9,[]) := by simp [load,Nat.not_le.mpr h]

theorem quietRestore (le s : Bool) (n r : Nat) (xs : List Nat) (h : xs.length < n) :
    load le s false true n r xs = (0,[0,Int.ofNat xs.length,0,Int.ofNat r,0]) := by
  simp [load,Nat.not_le.mpr h]

theorem preloadMiss (le s : Bool) (n r : Nat) (xs : List Nat) (h : xs.length < n) :
    load le s true true n r xs = (0,[0]) := by simp [load,Nat.not_le.mpr h]

theorem unsignedLimit (xs : List Nat) : step 1 2 0 260 xs = (5,[]) := by rfl

theorem signedLimit (xs : List Nat) : step 0 2 0 260 xs = load false true false false 257 0 xs := by rfl

theorem truncated (tag r : Nat) (xs : List Nat) : step 0xd2 tag r 260 xs = (6,[]) := by rfl

end Machine.Numbers
#print axioms Machine.Numbers.encodeWidth
#print axioms Machine.Numbers.signBoundary
#print axioms Machine.Numbers.zeroWidth
#print axioms Machine.Numbers.padded
#print axioms Machine.Numbers.bigBound
#print axioms Machine.Numbers.littlePair
#print axioms Machine.Numbers.strictMiss
#print axioms Machine.Numbers.quietRestore
#print axioms Machine.Numbers.preloadMiss
#print axioms Machine.Numbers.unsignedLimit
#print axioms Machine.Numbers.signedLimit
#print axioms Machine.Numbers.truncated

namespace Machine.Metadata

def level (mask : Nat) : Nat :=
  if mask = 0 then 0 else if mask < 2 then 1 else if mask < 4 then 2 else 3

def rank (mask i : Nat) : Nat :=
  ((List.range i).filter fun b => mask.testBit b).length

def sliceDepth : List Nat → Nat
  | [] => 0
  | d :: rest => max (d+1) (sliceDepth rest)

def step (k tag t m : Nat) (children slots : List Nat) : Nat × List Nat :=
  let bad := if k ≥ 0x70 then Capacity.arg t 3 else 0
  if bad ≠ 0 then (bad, [])
  else if tag = 0 then (2, [])
  else if k = 0x64 then if tag = 2 then (0, [sliceDepth children]) else (7, [])
  else if k = 0x65 ∧ tag = 1 then (0, [0])
  else if tag ≠ 3 then (7, [])
  else if k = 0x66 then (0, [level m])
  else if k = 0x67 then (0, [m])
  else
    let i := if k ≥ 0x70 then t - 3 else if k = 0x65 then 3 else k % 4
    let entry := slots.drop (33 * rank m i)
    if k = 0x70 ∨ (0x68 ≤ k ∧ k < 0x6c) then (0, (entry.drop 1).take 32)
    else (0, entry.take 1)

theorem width (m : Nat) (h : m < 8) :
    m < 2^(level m) ∧ (m ≠ 0 → 2^(level m - 1) ≤ m) := by
  unfold level
  split <;> try split <;> try split
  all_goals simp_all <;> omega

theorem rankStep (m i : Nat) :
    rank m (i+1) = rank m i + if m.testBit i then 1 else 0 := by
  cases h : m.testBit i <;> simp [rank,List.range_succ,h]

theorem rankBound (m i : Nat) : rank m i ≤ i := by
  induction i with
  | zero => simp [rank]
  | succ i ih => rw [rankStep]; split <;> omega

theorem rankMonotone (m i j : Nat) (h : i ≤ j) : rank m i ≤ rank m j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rankStep]; omega

theorem gap : level 4 = 3 ∧ rank 4 3 = 1 := by decide

theorem dominates (ds : List Nat) (d : Nat) (h : d ∈ ds) : d < sliceDepth ds := by
  induction ds with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rw [sliceDepth]
    rcases h with rfl | h
    · omega
    · have := ih h
      omega

theorem depthBound (ds : List Nat) (n : Nat) (h : ∀ d ∈ ds, d < n) : sliceDepth ds ≤ n := by
  induction ds with
  | nil => simp [sliceDepth]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun d hd => h d (by simp [hd]))
    rw [sliceDepth]
    omega

theorem depthNull (m : Nat) (ds xs : List Nat) : step 0x65 1 0 m ds xs = (0,[0]) := by rfl

theorem typeFirst (m : Nat) (ds xs : List Nat) : step 0x70 0 1 m ds xs = (7,[]) := by rfl

theorem rangeFirst (m : Nat) (ds xs : List Nat) : step 0x71 0 7 m ds xs = (5,[]) := by rfl

theorem hashIndex (i m : Nat) (ds xs : List Nat) (h : i < 4) :
    step 0x70 3 (i+3) m ds xs = step (0x68+i) 3 0 m ds xs := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

theorem depthIndex (i m : Nat) (ds xs : List Nat) (h : i < 4) :
    step 0x71 3 (i+3) m ds xs = step (0x6c+i) 3 0 m ds xs := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

end Machine.Metadata
#print axioms Machine.Metadata.width
#print axioms Machine.Metadata.rankStep
#print axioms Machine.Metadata.rankBound
#print axioms Machine.Metadata.rankMonotone
#print axioms Machine.Metadata.gap
#print axioms Machine.Metadata.dominates
#print axioms Machine.Metadata.depthBound
#print axioms Machine.Metadata.depthNull
#print axioms Machine.Metadata.typeFirst
#print axioms Machine.Metadata.rangeFirst
#print axioms Machine.Metadata.hashIndex
#print axioms Machine.Metadata.depthIndex

namespace Machine.OpenCell

-- The boolean records a cold load, including a load that fails.
def step (k tag bits refs : Nat) (exotic : Bool) : Bool × Nat × List Int :=
  if tag = 0 then (false,2,[])
  else if k = 0xd1 ∨ k = 0xd5 then
    if tag ≠ 2 then (false,7,[])
    else if k = 0xd1 then (false, if bits + refs = 0 then 0 else 9, [])
    else if refs = 0 then (false,9,[])
    else (true,0,[2,Int.ofNat bits,Int.ofNat refs,1,3])
  else if tag ≠ 3 then (false,7,[])
  else if k = 0x39 then (true,0,[2,Int.ofNat bits,Int.ofNat refs,0,if exotic then -1 else 0])
  else if k = 0x3b then (true,0,if exotic then [0] else [1,-1])
  else if exotic then (true,9,[])
  else if k = 0x3a then (true,0,[1])
  else (true,0,[2,Int.ofNat bits,Int.ofNat refs,0])

def run (base budget : Nat) (s : Bool × Nat × List Int) : Nat × Nat × List Int :=
  let cost := if budget < base ∨ !s.1 then base else base + 100
  let (code, gas, _) := Literal.run cost budget (s.2.1,none)
  (code, gas, if code = 0 then s.2.2 else if code = 14 then [Int.ofNat gas] else [0])

theorem ends (bits refs : Nat) (e : Bool) :
    step 0xd1 2 bits refs e = (false,0,[]) ↔ bits = 0 ∧ refs = 0 := by
  simp [step]

theorem noChild (bits : Nat) : step 0xd5 2 bits 0 false = (false,9,[]) := by rfl

theorem childOrder (bits refs : Nat) :
    step 0xd5 2 bits (refs+1) false = (true,0,[2,Int.ofNat bits,Int.ofNat (refs+1),1,3]) := by rfl

theorem missing (k bits refs : Nat) (e : Bool) :
    step k 0 bits refs e = (false,2,[]) := by rfl

theorem quietType (bits refs : Nat) (e : Bool) : step 0x3b 1 bits refs e = (false,7,[]) := by rfl

theorem strictFailure (bits refs : Nat) : step 0x3a 3 bits refs true = (true,9,[]) := by rfl

theorem quietFailure (bits refs : Nat) : step 0x3b 3 bits refs true = (true,0,[0]) := by rfl

theorem specialSlice (bits refs : Nat) :
    step 0x39 3 bits refs true = (true,0,[2,Int.ofNat bits,Int.ofNat refs,0,-1]) := by rfl

theorem baseShort (b g : Nat) (s : Bool × Nat × List Int) (h : g < b) :
    run b g s = (14,b,[Int.ofNat b]) := by simp [run,h,Literal.run]

theorem coldShort (b g f : Nat) (xs : List Int) (h : b ≤ g) (u : g < b+100) :
    run b g (true,f,xs) = (14,b+100,[Int.ofNat (b+100)]) := by
  simp [run,Literal.run,Nat.not_lt.mpr h,u]

theorem quietGas (b g : Nat) (h : b+105 ≤ g) :
    run b g (true,0,[0]) = (0,b+105,[0]) := by
  simp [run,Literal.run,show ¬ g < b by omega, show ¬ g < b+100 by omega,
    show ¬ g < b+100+5 by omega]

theorem strictGas (b g : Nat) (h : b+150 ≤ g) :
    run b g (true,9,[]) = (9,b+150,[0]) := by
  simp [run,Literal.run,show ¬ g < b by omega, show ¬ g < b+100 by omega,
    show ¬ g < b+100+50 by omega]

end Machine.OpenCell
#print axioms Machine.OpenCell.ends
#print axioms Machine.OpenCell.noChild
#print axioms Machine.OpenCell.childOrder
#print axioms Machine.OpenCell.missing
#print axioms Machine.OpenCell.quietType
#print axioms Machine.OpenCell.strictFailure
#print axioms Machine.OpenCell.quietFailure
#print axioms Machine.OpenCell.specialSlice
#print axioms Machine.OpenCell.baseShort
#print axioms Machine.OpenCell.coldShort
#print axioms Machine.OpenCell.quietGas
#print axioms Machine.OpenCell.strictGas

namespace Machine.Builder

def fits (n r x y : Nat) : Prop := n+x ≤ 1023 ∧ r+y ≤ 4

instance (n r x y : Nat) : Decidable (fits n r x y) := by unfold fits; infer_instance

def check (q : Bool) (n r x y : Nat) : Nat × List Int :=
  if fits n r x y then (0, if q then [-1] else [])
  else if q then (0,[0]) else (8,[])

def append (n r x y : Nat) : Nat × List Int :=
  if fits n r x y then (0,[Int.ofNat (n+x),Int.ofNat (r+y)]) else (8,[])

def step (k tag n r x y : Nat) : Nat × List Int :=
  let mode := k%4
  let dyn := 0x38 ≤ k ∧ k < 0x40 ∧ mode ≠ 0
  if k = 0xc8 then (0,[0,0])
  else if k = 0xce then
    if tag < 2 ∨ tag = 4 then (2,[]) else if tag = 5 then (7,[]) else append n r x y
  else if (k = 0x38 ∨ k = 0x3c) ∧ x = 260 then (6,[])
  else if tag = 0 then (2,[])
  else if dyn ∧ mode ≥ 2 ∧ Capacity.arg y 7 ≠ 0 then (Capacity.arg y 7,[])
  else if dyn ∧ mode ≠ 2 ∧ Capacity.arg x 1023 ≠ 0 then (Capacity.arg x 1023,[])
  else if tag ≠ 2 then (7,[])
  else if k = 0xc9 ∨ k = 0x50 then (0,[Int.ofNat n,Int.ofNat r])
  else if k ≥ 0x38 then check (decide (0x3c ≤ k)) n r (x-3) (y-3)
  else if k = 0x30 then (0,[if r = 0 then 0 else 1])
  else
    let b := if k < 0x35 then n else 1023-n
    let a := if k < 0x35 then r else 4-r
    (0,(if mode = 2 then [] else [Int.ofNat b]) ++ (if mode = 1 then [] else [Int.ofNat a]))

def charges (k tag : Nat) : List Nat :=
  let prior := if tag = 2 then
      if k = 0xce then [18] else
      if 0x38 ≤ k ∧ k < 0x40 ∧ k%4 ≠ 0 then [18,18,18] else [18,18]
    else if tag = 3 then [18,18] else if tag ≥ 4 then [18] else []
  prior ++ [if k ≥ 0xc8 then 18 else if k = 0x38 ∨ k = 0x3c then 34 else 26]

def spend (budget used : Nat) : List Nat → Nat
  | [] => used
  | x :: rest => if used+x > budget then used+x else spend budget (used+x) rest

def run (k tag budget : Nat) (s : Nat × List Int) : Nat × Nat × List Int :=
  let alloc := if k = 0xc9 ∧ s.1 = 0 then [500] else []
  let total := spend budget 0 (charges k tag ++ alloc ++ [if s.1 = 0 then 5 else 50])
  if budget < total then (14,total,[Int.ofNat total])
  else (s.1,total,if s.1 = 0 then s.2 else [0])

theorem room (n r x y : Nat) (hn : n ≤ 1023) (hr : r ≤ 4) :
    fits n r x y ↔ x ≤ 1023-n ∧ y ≤ 4-r := by unfold fits; omega

theorem partition (n r : Nat) (hn : n ≤ 1023) (hr : r ≤ 4) :
    n + (1023-n) = 1023 ∧ r + (4-r) = 4 := by omega

theorem extend (n r x y b a : Nat) :
    (fits n r x y ∧ fits (n+x) (r+y) b a) ↔ fits n r (x+b) (y+a) := by
  unfold fits; omega

theorem appendAccepted (n r x y : Nat) :
    (append n r x y).1 = 0 ↔ fits n r x y := by
  unfold append; split <;> simp_all

theorem strict (n r x y : Nat) :
    check false n r x y = (0,[]) ↔ fits n r x y := by simp [check]

theorem quiet (n r x y : Nat) :
    check true n r x y = (0,[if fits n r x y then -1 else 0]) := by
  unfold check; split <;> simp_all

theorem overflow (n r x y : Nat) (h : ¬ fits n r x y) :
    append n r x y = (8,[]) ∧ check false n r x y = (8,[]) := by simp [append,check,h]

theorem refsAboveFour (n r x y : Nat) (h : y > 4) :
    check true n r x y = (0,[0]) := by
  have hf : ¬ fits n r x y := by unfold fits; omega
  simp [check,hf]

theorem truncated (tag n r : Nat) : step 0x38 tag n r 260 0 = (6,[]) := by rfl

theorem referenceFirst (n r : Nat) : step 0x3b 1 n r 1 11 = (5,[]) := by rfl

theorem fixedDynamic (n r : Nat) :
    step 0x38 2 n r 259 0 = step 0x39 2 n r 259 0 := by rfl

theorem spendCovered (budget used : Nat) (xs : List Nat) (h : used + xs.sum ≤ budget) :
    spend budget used xs = used + xs.sum := by
  induction xs generalizing used with
  | nil => simp [spend]
  | cons x xs ih =>
    simp only [List.sum_cons] at h ⊢
    rw [spend, ite_eq_right (by omega), ih (used+x) (by omega)]
    omega

theorem firstUnfunded (g n x : Nat) (xs : List Nat) (h : g < n+x) :
    spend g n (x :: xs) = n+x := by simp [spend,h]

theorem finalize (xs : List Int) : run 0xc9 2 559 (0,xs) = (0,559,xs) := by rfl

theorem finalizeShort (xs : List Int) :
    run 0xc9 2 553 (0,xs) = (14,554,[554]) := by rfl

theorem noFinalize (xs : List Int) : run 0x50 2 67 (0,xs) = (0,67,xs) := by rfl

end Machine.Builder
#print axioms Machine.Builder.room
#print axioms Machine.Builder.partition
#print axioms Machine.Builder.extend
#print axioms Machine.Builder.appendAccepted
#print axioms Machine.Builder.strict
#print axioms Machine.Builder.quiet
#print axioms Machine.Builder.overflow
#print axioms Machine.Builder.refsAboveFour
#print axioms Machine.Builder.truncated
#print axioms Machine.Builder.referenceFirst
#print axioms Machine.Builder.fixedDynamic
#print axioms Machine.Builder.spendCovered
#print axioms Machine.Builder.firstUnfunded
#print axioms Machine.Builder.finalize
#print axioms Machine.Builder.finalizeShort
#print axioms Machine.Builder.noFinalize

namespace Machine.Store
open Builder

-- Kinds 0..3 consume a cell, a builder by reference, a slice or an inline builder.
def room (kind n r x y : Nat) : Prop :=
  if kind < 2 then r < 4 else fits n r x y

instance (k n r x y : Nat) : Decidable (room k n r x y) := by
  unfold room
  split <;> infer_instance

def rollback (rev : Bool) : List Int := if rev then [1,0,-1] else [0,1,-1]

def store (kind : Nat) (rev q : Bool) (n r x y : Nat) : Nat × List Int :=
  if room kind n r x y then
    let result := if kind < 2 then [3,Int.ofNat n,Int.ofNat (r+1)]
      else [2,Int.ofNat (n+x),Int.ofNat (r+y)]
    (0, result ++ if q then [0] else [])
  else if q then (0,rollback rev) else (8,[])

def allocation (kind tag n r x y : Nat) : List Nat :=
  if tag = 3 ∧ kind = 1 ∧ room kind n r x y then [500] else []

def setup (tag kind : Nat) (rev : Bool) : Nat :=
  if tag ≤ 2 then 0 else if tag = 6 then 2 else
  let dest := if tag = 5 then 0 else 2
  if kind % 2 = 1 ∧ tag ≠ 4 then dest + (if rev then 3 else 4)
  else dest + (if rev then 1 else 0)

def step (tag kind : Nat) (rev q : Bool) (n r x y : Nat) : Nat × List Int :=
  if tag < 2 ∨ tag = 6 then (2,[])
  else if tag = 3 then store kind rev q n r x y else (7,[])

def run (k budget tag n r x y : Nat) : Nat × Nat × List Int :=
  let op := if k = 0xcc then 0 else if k = 0xcd then 5 else k-16
  let kind := op%4
  let rev := decide (op%8 ≥ 4)
  let s := step tag kind rev (decide (op ≥ 8)) n r x y
  let prior := List.replicate (setup tag kind rev) 18
  let cost := if k < 0xcc then 26 else 18
  let gas := spend budget 0 (prior ++ [cost] ++ allocation kind tag n r x y ++ [if s.1 = 0 then 5 else 50])
  if budget < gas then (14,gas,[Int.ofNat gas])
  else (s.1,gas,if s.1 = 0 then s.2 else [0])

theorem linked (k n r x y : Nat) (h : k < 2) (hn : n ≤ 1023) :
    room k n r x y ↔ fits n r 0 1 := by
  simp [room,h,fits,hn]
  omega

theorem inline (k n r x y : Nat) (h : 2 ≤ k) :
    room k n r x y ↔ fits n r x y := by simp [room,Nat.not_lt.mpr h]

theorem linkIndependent (k n r x y a b : Nat) (rev q : Bool) (h : k < 2) :
    store k rev q n r x y = store k rev q n r a b := by simp [store,room,h]

theorem linkSpace (k n r x y : Nat) (rev q : Bool) (h : k < 2) (hr : r < 4) :
    store k rev q n r x y = (0,[3,Int.ofNat n,Int.ofNat (r+1)] ++ if q then [0] else []) := by
  simp [store,room,h,hr]

theorem inlineSpace (k n r x y : Nat) (rev q : Bool) (h : 2 ≤ k) (ok : fits n r x y) :
    store k rev q n r x y = (0,[2,Int.ofNat (n+x),Int.ofNat (r+y)] ++ if q then [0] else []) := by
  simp [store,room,Nat.not_lt.mpr h,ok]

theorem hardFailure (k n r x y : Nat) (rev : Bool) (h : ¬room k n r x y) :
    store k rev false n r x y = (8,[]) := by simp [store,h]

theorem quietFailure (k n r x y : Nat) (rev : Bool) (h : ¬room k n r x y) :
    store k rev true n r x y = (0,rollback rev) := by simp [store,h]

theorem restoreOrder (rev : Bool) :
    (rollback rev).take 2 = (if rev then [1,0] else [0,1]) ∧
    (rollback rev).drop 2 = [-1] := by cases rev <;> decide

theorem allocationIff (k t n r x y : Nat) :
    allocation k t n r x y = [500] ↔ t = 3 ∧ k = 1 ∧ r < 4 := by
  by_cases hk : k = 1
  · subst k; simp [allocation,room]
  · simp [allocation,hk]

theorem overflowFree (k n r x y : Nat) (h : ¬room k n r x y) :
    allocation k 3 n r x y = [] := by simp [allocation,h]

theorem underflow (t k n r x y : Nat) (rev q : Bool) (h : t < 2 ∨ t = 6) :
    step t k rev q n r x y = (2,[]) := by simp [step,h]

theorem badType (t k n r x y : Nat) (rev q : Bool) (h : t = 2 ∨ t = 4 ∨ t = 5) :
    step t k rev q n r x y = (7,[]) := by rcases h with rfl|rfl|rfl <;> simp [step]

theorem setupBound (t k : Nat) (rev : Bool) : setup t k rev ≤ 6 := by
  unfold setup
  split <;> try omega
  split <;> try omega
  dsimp only
  split <;> split <;> split <;> omega

end Machine.Store
#print axioms Machine.Store.linked
#print axioms Machine.Store.inline
#print axioms Machine.Store.linkIndependent
#print axioms Machine.Store.linkSpace
#print axioms Machine.Store.inlineSpace
#print axioms Machine.Store.hardFailure
#print axioms Machine.Store.quietFailure
#print axioms Machine.Store.restoreOrder
#print axioms Machine.Store.allocationIff
#print axioms Machine.Store.overflowFree
#print axioms Machine.Store.underflow
#print axioms Machine.Store.badType
#print axioms Machine.Store.setupBound

namespace Machine.IntegerStore

local instance (s : Bool) (w : Nat) (x : Int) : Decidable (Bits.fits s w x) := by
  unfold Bits.fits
  split <;> infer_instance

def width (k t : Nat) : Nat :=
  if 40 ≤ k ∧ k ≤ 43 then (if k < 42 then 32 else 64) else t - 2

def index (little : Bool) (w i : Nat) : Nat :=
  if little then i / 8 * 8 + (7 - i % 8) else w - 1 - i

def payload (little : Bool) (w : Nat) (x : Int) : List Int :=
  let u := (x % 2^w).toNat
  (List.range w).map fun i => if u.testBit (index little w i) then 1 else 0

def reject (q rev : Bool) (code : Nat) : Nat × List Int :=
  if q then (0,(if code = 8 then -1 else 1) :: (if rev then [1,0] else [0,1]))
  else (code,[0])

def write (q rev little signed nan : Bool) (n w : Nat) (x : Int) : Nat × List Int :=
  if 1023 < n+w then reject q rev 8
  else if nan ∨ ¬Bits.fits signed w x then reject q rev 5
  else (0,0 :: (payload little w x ++ if q then [0] else []))

def step (k tag n t : Nat) (x : Int) : Nat × List Int :=
  if t = 261 then (6,[0])
  else if tag < 2 ∨ tag = 6 then (2,[0])
  else if k < 8 ∧ t = 0 then (7,[0])
  else if k < 8 ∧ (t < 2 ∨ t > 259-k%2) then (5,[0])
  else if tag = 3 ∨ tag = 4 then (7,[0])
  else write (decide (k < 16 ∧ k%8 ≥ 4)) (decide (k < 16 ∧ k%4 ≥ 2))
    (decide (40 ≤ k ∧ k ≤ 43)) (decide (k%2 = 0)) (tag == 5) n (width k t) x

def setup (k tag t : Nat) : List Nat :=
  if tag < 2 ∨ tag = 6 then [] else
    (if tag = 5 then [26,18] else []) ++ (if tag = 4 then [] else [18,18]) ++
    (if k < 16 ∧ k%4 ≥ 2 then [18] else []) ++
    (if k < 8 then [if t = 262 then 26 else 18] else [])

def run (k budget tag n t : Nat) (x : Int) : Nat × Nat × List Int :=
  let (code,stack) := step k tag n t x
  let base := if 8 ≤ k ∧ k < 16 then 34 else 26
  let gas := Builder.spend budget 0 (setup k tag t ++ [base,if code = 0 then 5 else 50])
  if budget < gas then (14,gas,[Int.ofNat gas]) else (code,gas,stack)

theorem dynamicWidth (k t : Nat) (h : k < 8) (ht : 2 ≤ t) (hu : t ≤ 259-k%2) :
    width k t + 2 = t ∧ width k t ≤ 257-k%2 := by
  simp only [width, ite_eq_right (show ¬(40 ≤ k ∧ k ≤ 43) by omega)]
  omega

theorem fixedWidth (k t : Nat) (h : 40 ≤ k ∧ k ≤ 43) :
    width k t = 32 ∨ width k t = 64 := by simp [width, h]; omega

theorem zeroFits (s : Bool) (x : Int) : Bits.fits s 0 x ↔ x = 0 := by
  cases s <;> simp [Bits.fits] <;> omega

theorem bigBounds (w i : Nat) (h : i < w) :
    index false w i < w ∧ index false w (index false w i) = i := by
  simp [index]; omega

theorem littleBounds (bytes i : Nat) (h : i < bytes*8) :
    index true (bytes*8) i < bytes*8 ∧ index true (bytes*8) i / 8 = i / 8 ∧
    index true (bytes*8) (index true (bytes*8) i) = i := by
  simp [index]; omega

theorem payloadLength (little : Bool) (w : Nat) (x : Int) :
    (payload little w x).length = w := by simp [payload]

theorem roundTrip (little : Bool) (w i : Nat) (x : Int) (hi : i < w)
    (h : little → w = w/8*8) :
    (payload little w x)[index little w i]? =
      some (if (x % 2^w).toNat.testBit i then 1 else 0) := by
  have inv : index little w i < w ∧ index little w (index little w i) = i := by
    cases little
    · exact bigBounds w i hi
    · have hw := h rfl
      have b := littleBounds (w/8) i (by omega)
      rw [← hw] at b
      exact ⟨b.1,b.2.2⟩
  simp [payload, inv.1, inv.2]

theorem overflowFirst (rev little s nan : Bool) (n w : Nat) (x : Int) (h : n+w > 1023) :
    write false rev little s nan n w x = (8,[0]) := by simp [write, h, reject]

theorem invalidValue (rev little s nan : Bool) (n w : Nat) (x : Int)
    (h : n+w ≤ 1023) (bad : nan ∨ ¬Bits.fits s w x) :
    write false rev little s nan n w x = (5,[0]) := by
  simp only [write, ite_eq_right (Nat.not_lt.mpr h), ite_eq_left bad]; rfl

theorem quietRestore (rev little s nan : Bool) (n w : Nat) (x : Int)
    (h : n+w > 1023 ∨ nan ∨ ¬Bits.fits s w x) :
    write true rev little s nan n w x =
      (0,(if 1023 < n+w then -1 else 1) :: (if rev then [1,0] else [0,1])) := by
  by_cases space : 1023 < n+w
  · simp [write, space, reject]
  · simp only [write, ite_eq_right space, ite_eq_left (h.resolve_left space)]; rfl

theorem accepted (q rev little s : Bool) (n w : Nat) (x : Int)
    (h : n+w ≤ 1023) (ok : Bits.fits s w x) :
    write q rev little s false n w x =
      (0,0 :: (payload little w x ++ if q then [0] else [])) := by
  simp [write, Nat.not_lt.mpr h, ok]

theorem truncated (k tag n : Nat) (x : Int) :
    step k tag n 261 x = (6,[0]) := by simp [step]

theorem invalidWidth (k tag n t : Nat) (x : Int) (hk : k < 8) (ht : tag ≥ 2)
    (full : tag ≠ 6) (valid : t ≠ 261) (nz : t ≠ 0) (bad : t < 2 ∨ t > 259-k%2) :
    step k tag n t x = (5,[0]) := by
  simp [step, valid, Nat.not_lt.mpr ht, full, hk, nz, bad]

theorem firstUnpaid (budget used charge : Nat) (rest : List Nat) (h : budget < used+charge) :
    Builder.spend budget used (charge :: rest) = used+charge := by simp [Builder.spend, h]

theorem emptyStackGas (k budget n t : Nat) (x : Int) (h : k < 8) (ht : t ≠ 261) :
    run k budget 0 n t x =
      if budget < 26 then (14,26,[26]) else if budget < 76 then (14,76,[76]) else (2,76,[0]) := by
  simp [run, step, ht, setup, Nat.not_le.mpr h, Builder.spend]
  split <;> simp_all <;> split <;> simp_all

end Machine.IntegerStore

#print axioms Machine.IntegerStore.dynamicWidth
#print axioms Machine.IntegerStore.fixedWidth
#print axioms Machine.IntegerStore.zeroFits
#print axioms Machine.IntegerStore.bigBounds
#print axioms Machine.IntegerStore.littleBounds
#print axioms Machine.IntegerStore.payloadLength
#print axioms Machine.IntegerStore.roundTrip
#print axioms Machine.IntegerStore.overflowFirst
#print axioms Machine.IntegerStore.invalidValue
#print axioms Machine.IntegerStore.quietRestore
#print axioms Machine.IntegerStore.accepted
#print axioms Machine.IntegerStore.truncated
#print axioms Machine.IntegerStore.invalidWidth
#print axioms Machine.IntegerStore.firstUnpaid
#print axioms Machine.IntegerStore.emptyStackGas

namespace Machine.BitStore

-- Delete the last one and every following zero. No marker means empty.
def trim (data : List Int) : List Int :=
  ((data.reverse.dropWhile (· == 0)).drop 1).reverse

def literal (words raw : Nat) : List Int :=
  let width := 2 + 8*words
  trim ((List.range width).reverse.map fun i => if raw.testBit i then 1 else 0)

-- The first field of each success is the count of appended references.
def append (n r refs : Nat) (xs : List Int) : Nat × List Int :=
  if Builder.fits n r xs.length refs then (0,Int.ofNat refs :: xs) else (8,[0])

def valueFault (t limit : Nat) : Nat :=
  if t = 0 then 7 else if t < 2 ∨ limit+2 < t then 5 else 0

def fill (k tag n r x y : Nat) : Nat × List Int :=
  if tag = 0 ∨ tag = 3 then (2,[0])
  else if k = 66 ∧ valueFault y 1 ≠ 0 then (valueFault y 1,[0])
  else if valueFault x 1023 ≠ 0 then (valueFault x 1023,[0])
  else if tag = 1 then (7,[0])
  else
    let bit := if k = 65 ∨ (k = 66 ∧ y = 3) then 1 else 0
    append n r 0 (List.replicate (x-2) bit)

def inline (k tag n r x y z raw : Nat) : Nat × List Int :=
  let refs := if k = 128 then y else k-31
  if z < refs ∨ (k = 128 ∧ 2^(2+8*x) ≤ raw) then (6,[0])
  else if tag = 0 then (2,[0])
  else if tag = 1 then (7,[0])
  else append n r refs (if k = 128 then literal x raw else [])

def run (k budget tag n r x y z raw : Nat) : Nat × Nat × List Int :=
  let repeatOp := decide (64 ≤ k ∧ k ≤ 66)
  let (code,stack) := if repeatOp then fill k tag n r x y else inline k tag n r x y z raw
  let setup := (if tag = 2 then [18,18] else []) ++
    (if repeatOp ∧ (tag = 1 ∨ tag = 2) then [18] else [])
  let gas := Builder.spend budget 0 (setup ++ [if k = 128 then 24 else 26,if code = 0 then 5 else 50])
  if budget < gas then (14,gas,[Int.ofNat gas]) else (code,gas,stack)

theorem marked (xs : List Int) (padding : Nat) :
    trim (xs ++ [1] ++ List.replicate padding 0) = xs := by simp [trim]

theorem blank (n : Nat) : trim (List.replicate n 0) = [] := by simp [trim]

theorem markerBound (xs : List Int) (h : 0 < xs.length) :
    (trim xs).length < xs.length := by
  have le := (List.dropWhile_suffix (l := xs.reverse) (fun x : Int => x == 0)).sublist.length_le
  rw [List.length_reverse] at le
  simp only [trim, List.length_reverse, List.length_drop]
  omega

theorem widthBound (words raw : Nat) :
    (literal words raw).length < 2+8*words := by
  let xs : List Int := (List.range (2+8*words)).reverse.map fun i => if raw.testBit i then 1 else 0
  have len : xs.length = 2+8*words := by simp [xs]
  exact len ▸ markerBound xs (by omega)

theorem byteWidth (words : Nat) (h : words < 8) :
    14 + (2+8*words) = 8*(2+words) ∧ 2 + 8*words ≤ 58 := by omega

theorem validValue (t limit : Nat) :
    valueFault t limit = 0 ↔ 2 ≤ t ∧ t-2 ≤ limit := by
  unfold valueFault
  split <;> try split
  all_goals omega

theorem successIff (n r refs : Nat) (xs : List Int) :
    (append n r refs xs).1 = 0 ↔ n+xs.length ≤ 1023 ∧ r+refs ≤ 4 := by
  unfold append
  split <;> simp_all [Builder.fits]

theorem fullRefs (n r refs : Nat) (xs : List Int) (h : r+refs > 4) :
    append n r refs xs = (8,[0]) := by simp [append,Builder.fits,Nat.not_le.mpr h]

theorem fillPayload (k n r x y : Nat) (hx : 2 ≤ x ∧ x ≤ 1025)
    (hy : k = 66 → 2 ≤ y ∧ y ≤ 3) (hr : r ≤ 4) (hn : n+(x-2) ≤ 1023) :
    fill k 2 n r x y =
    (0,0 :: List.replicate (x-2) (if k = 65 ∨ (k = 66 ∧ y = 3) then 1 else 0)) := by
  have ok : valueFault x 1023 = 0 := (validValue ..).2 (by omega)
  have bit : ¬(k = 66 ∧ valueFault y 1 ≠ 0) := by
    intro ⟨eq,ne⟩
    exact ne ((validValue ..).2 (by have := hy eq; omega))
  simp [fill, bit, ok, append, Builder.fits, hn, hr]

theorem fillUnderflow (k tag n r x y : Nat) (h : tag = 0 ∨ tag = 3) :
    fill k tag n r x y = (2,[0]) := by simp [fill, h]

theorem bitFirst (tag n r x y : Nat) (h : tag = 1 ∨ tag = 2) (hy : valueFault y 1 ≠ 0) :
    fill 66 tag n r x y = (valueFault y 1,[0]) := by
  rcases h with rfl | rfl <;> simp [fill,hy]

theorem sizeFirst (k n r x y : Nat) (h : k ≠ 66) (bad : x = 1 ∨ 1025 < x) :
    fill k 1 n r x y = (5,[0]) := by
  have fault : valueFault x 1023 = 5 := by
    unfold valueFault
    split
    · omega
    · split <;> omega
  simp [fill, h, fault]

theorem missingRefs (k tag n r x y z raw : Nat)
    (h : z < (if k = 128 then y else k-31)) :
    inline k tag n r x y z raw = (6,[0]) := by simp [inline,h]

theorem truncated (tag n r x y z raw : Nat) (h : 2^(2+8*x) ≤ raw) :
    inline 128 tag n r x y z raw = (6,[0]) := by simp [inline,h]

theorem refOnly (k n r z : Nat) (hk : k = 32 ∨ k = 33) (hz : k-31 ≤ z)
    (hn : n ≤ 1023) (hr : r+(k-31) ≤ 4) :
    inline k 2 n r 0 0 z 0 = (0,[Int.ofNat (k-31)]) := by
  have ne : k ≠ 128 := by rcases hk with rfl | rfl <;> decide
  simp [inline, ne, Nat.not_lt.mpr hz, append, Builder.fits, hn, hr]

theorem competingGas (k x g : Nat) (hk : k = 64 ∨ k = 65)
    (bad : x = 1 ∨ 1025 < x) (hg : 44 ≤ g) :
    run k g 1 0 0 x 0 0 0 = if g < 94 then (14,94,[94]) else (5,94,[0]) := by
  have h := sizeFirst k 0 0 x 0 (by omega) bad
  have fillOp : 64 ≤ k ∧ k ≤ 66 := by omega
  simp [run, fillOp, h, show k ≠ 128 by omega, Builder.spend, show ¬g < 18 by omega, Nat.not_lt.mpr hg]

end Machine.BitStore

#print axioms Machine.BitStore.marked
#print axioms Machine.BitStore.blank
#print axioms Machine.BitStore.markerBound
#print axioms Machine.BitStore.widthBound
#print axioms Machine.BitStore.byteWidth
#print axioms Machine.BitStore.validValue
#print axioms Machine.BitStore.successIff
#print axioms Machine.BitStore.fullRefs
#print axioms Machine.BitStore.fillPayload
#print axioms Machine.BitStore.fillUnderflow
#print axioms Machine.BitStore.bitFirst
#print axioms Machine.BitStore.sizeFirst
#print axioms Machine.BitStore.missingRefs
#print axioms Machine.BitStore.truncated
#print axioms Machine.BitStore.refOnly
#print axioms Machine.BitStore.competingGas

namespace Machine.SpecialEnd

def count (mask : Nat) := mask%2 + mask/2%2 + mask/4%2

def depths : List Nat → Bool
  | [] => true
  | hi :: lo :: xs => decide (hi*256+lo ≤ 1024) && depths xs
  | _ => false

def pruned (n refs mask : Nat) (xs : List Nat) : Bool :=
  decide (refs = 0 ∧ 1 ≤ mask ∧ mask ≤ 7 ∧ n = 16 + 272*count mask) &&
    depths (xs.drop (32*count mask))

-- These children have level and depth zero. The given byte list is their
-- concatenated representation hashes, in reference order.
def merkle (n refs arity : Nat) (xs hashes : List Nat) : Bool :=
  decide (refs = arity ∧ n = 8 + 272*arity ∧ xs = hashes ++ List.replicate (2*arity) 0)

def validate (n refs : Nat) (data hashes : List Nat) : Option Nat :=
  match data with
  | 1 :: mask :: xs => if pruned n refs mask xs then some mask else none
  | 2 :: _ => if n = 264 ∧ refs = 0 then some 0 else none
  | 3 :: xs => if merkle n refs 1 xs hashes then some 0 else none
  | 4 :: xs => if merkle n refs 2 xs hashes then some 0 else none
  | _ => none

def outcome (tag flag : Nat) (valid : Option Nat) : Nat × Nat :=
  if tag < 2 then (2,0) else
  if tag ≠ 4 ∨ flag = 0 then (7,0) else
  if flag = 1 then (0,0) else
  match valid with
  | none => (8,0)
  | some mask => (0,mask)

def run (budget tag flag : Nat) (valid : Option Nat) : Nat × Nat × Nat :=
  let (code,mask) := outcome tag flag valid
  let setup := if tag = 4 then [18,18,18] else []
  let create := if tag = 4 ∧ flag ≠ 0 then [500] else []
  let total := Builder.spend budget 0 (setup ++ [26] ++ create ++ [if code = 0 then 5 else 50])
  if budget < total then (14,total,total) else (code,total,mask)


theorem maskCount (mask : Nat) (h₁ : 1 ≤ mask) (h₂ : mask ≤ 7) :
    1 ≤ count mask ∧ count mask ≤ 3 := by unfold count; omega

theorem widthFits (mask : Nat) (h₁ : 1 ≤ mask) (h₂ : mask ≤ 7) :
    288 ≤ 16 + 272*count mask ∧ 16 + 272*count mask ≤ 1023 := by
  have := maskCount mask h₁ h₂
  omega

theorem depthPair (hi lo : Nat) (xs : List Nat) :
    depths (hi :: lo :: xs) = true ↔ hi*256 + lo ≤ 1024 ∧ depths xs = true := by
  simp [depths]

theorem depthSequence (xs ys : List Nat) (h : depths xs = true) :
    depths (xs ++ ys) = depths ys := by
  induction xs using depths.induct with
  | case1 => rfl
  | case2 hi lo xs ih =>
    rw [depthPair] at h
    simp [depths, h.1, ih h.2]
  | case3 => simp [depths] at h

theorem prunedSuccess (n refs mask : Nat) (xs hashes : List Nat) :
    validate n refs (1 :: mask :: xs) hashes = some mask ↔
      (refs = 0 ∧ 1 ≤ mask ∧ mask ≤ 7 ∧ n = 16 + 272*count mask) ∧
      depths (xs.drop (32*count mask)) = true := by simp [validate, pruned, and_assoc]

theorem library (n refs : Nat) (xs hashes : List Nat) :
    validate n refs (2 :: xs) hashes = some 0 ↔ n = 264 ∧ refs = 0 := by
  simp [validate]

theorem proofFields (n refs : Nat) (xs hashes : List Nat) :
    validate n refs (3 :: xs) hashes = some 0 ↔
    refs = 1 ∧ n = 280 ∧ xs = hashes ++ [0,0] := by simp [validate, merkle, List.replicate]

theorem updateFields (n refs : Nat) (xs hashes : List Nat) :
    validate n refs (4 :: xs) hashes = some 0 ↔
    refs = 2 ∧ n = 552 ∧ xs = hashes ++ [0,0,0,0] := by simp [validate, merkle, List.replicate]

theorem depthMismatch (arity : Nat) (hashes ds : List Nat)
    (h : ds ≠ List.replicate (2*arity) 0) :
    merkle (8 + 272*arity) arity arity (hashes ++ ds) hashes = false := by
  simp [merkle, h]

theorem ordinary (v : Option Nat) : outcome 4 1 v = (0,0) := by rfl

theorem underflow (tag flag : Nat) (v : Option Nat) (h : tag < 2) :
    outcome tag flag v = (2,0) := by simp [outcome, h]

theorem badFlag (v : Option Nat) : outcome 4 0 v = (7,0) := by rfl

theorem exoticSuccess (flag mask : Nat) (h : flag ≥ 2) :
    outcome 4 flag (some mask) = (0,mask) := by
  simp [outcome, show flag ≠ 0 by omega, show flag ≠ 1 by omega]

theorem allocationFirst (g flag : Nat) (v : Option Nat)
    (f : flag ≠ 0) (h : 80 ≤ g) (k : g < 580) :
    run g 4 flag v = (14,580,580) := by
  simp [run, Builder.spend, f, show ¬ 18 > g by omega, show ¬ 36 > g by omega,
    show ¬ 54 > g by omega, show ¬ 80 > g by omega, k]

theorem exoticFailure (g flag : Nat) (f : flag ≥ 2) (h : 580 ≤ g) :
    run g 4 flag none = if g < 630 then (14,630,630) else (8,630,0) := by
  simp [run, outcome, Builder.spend, show flag ≠ 0 by omega, show flag ≠ 1 by omega,
    show ¬ 18 > g by omega, show ¬ 36 > g by omega, show ¬ 54 > g by omega,
    show ¬ 80 > g by omega, show ¬ 580 > g by omega]

theorem completed (g flag mask : Nat) (f : flag ≥ 2) (h : 585 ≤ g) :
    run g 4 flag (some mask) = (0,585,mask) := by
  simp [run, exoticSuccess flag mask f, Builder.spend, show flag ≠ 0 by omega,
    show ¬ 18 > g by omega, show ¬ 36 > g by omega, show ¬ 54 > g by omega,
    show ¬ 80 > g by omega, show ¬ 580 > g by omega, show ¬ g < 585 by omega]

end Machine.SpecialEnd

#print axioms Machine.SpecialEnd.maskCount
#print axioms Machine.SpecialEnd.widthFits
#print axioms Machine.SpecialEnd.depthPair
#print axioms Machine.SpecialEnd.depthSequence
#print axioms Machine.SpecialEnd.prunedSuccess
#print axioms Machine.SpecialEnd.library
#print axioms Machine.SpecialEnd.proofFields
#print axioms Machine.SpecialEnd.updateFields
#print axioms Machine.SpecialEnd.depthMismatch
#print axioms Machine.SpecialEnd.ordinary
#print axioms Machine.SpecialEnd.underflow
#print axioms Machine.SpecialEnd.badFlag
#print axioms Machine.SpecialEnd.exoticSuccess
#print axioms Machine.SpecialEnd.allocationFirst
#print axioms Machine.SpecialEnd.exoticFailure
#print axioms Machine.SpecialEnd.completed

namespace Machine.DataPush

-- Header bits, total bytes (including header padding), required references.
def layout (k b c : Nat) : Nat × Nat × Nat :=
  if k < 139 then (8,1,1)
  else if k = 139 then (12,2 + b/16,0)
  else if k = 140 then (15,2 + b/2%32,1 + b/64)
  else if k = 141 then (18,3 + (256*b+c)/64%128,b/32)
  else if k < 144 then (16,2 + b%128,(k%2)*2 + b/128)
  else (8,1 + k%16,0)

def byteBits (x : Nat) : List Int :=
  (List.range 8).reverse.map fun i => if x.testBit i then 1 else 0

def window (header : Nat) (code : List Nat) : Nat :=
  header + (BitStore.trim ((code.flatMap byteBits).drop header)).length

-- Tokens 256+i denote reference i. Only tiny positive integers and PUSHREF
-- are executed by CALLX probes, with every saved reference consumed.
def execute (idx : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = 136 then (256+idx) :: execute (idx+1) xs
                else (x-112) :: execute idx xs

def probe (body : List Nat) (r : Nat) : Bool :=
  body.all (fun x => x == 136 || (112 ≤ x && x ≤ 122)) && body.count 136 == r

def run (g refs : Nat) (code : List Nat) : Option (Nat × Nat × List Nat) := do
  let k := code[0]?.getD 0
  let (head,size,r) := layout k (code[1]?.getD 0) (code[2]?.getD 0)
  if r > 4 then return ← none
  let base := 10 + head
  if code.length < size ∨ refs < r then
    let gas := Builder.spend g 0 [base,50]
    return if gas > g then (14,gas,[gas]) else (6,gas,[0])
  if refs ≠ r then return ← none
  let body := if k = 138 then [113] else (code.take size).drop (head/8)
  let saved := if k = 138 then 0 else r
  let cont := k = 138 || k ≥ 142
  let call := code.length > size
  if call && !(cont && code.drop size == [216] && probe body saved) then return ← none
  let load := if k = 137 ∨ k = 138 then [100] else []
  let extra := if call then 18 :: List.replicate body.length 18 ++ [5] else []
  let gas := Builder.spend g 0 ([base] ++ load ++ extra ++ [5])
  if gas > g then return (14,gas,[gas])
  let values := if call then 5 :: execute 0 body else if cont then 4 :: saved :: body
    else if k < 138 then [k-136] else [3,head,window head code,r]
  return (0,gas,values)



theorem shortSlice (x pad c : Nat) (p : pad < 16) :
    layout 139 (16*x + pad) c = (12,2+x,0) := by
  simp [layout]; omega

theorem midSlice (x r pad c : Nat) (h : x < 32) (p : pad < 2) :
    layout 140 (64*r + 2*x + pad) c = (15,2+x,r+1) := by
  simp [layout]; omega

theorem longSlice (x r pad : Nat) (h : x < 128) (p : pad < 64) :
    layout 141 (32*r + x/4) (64*(x%4) + pad) = (18,3+x,r) := by
  simp [layout]; omega

theorem longCont (x r c : Nat) (h : x < 128) (a : r < 4) :
    layout (142+r/2) (128*(r%2)+x) c = (16,2+x,r) := by
  unfold layout
  repeat' first | split | (simp <;> omega)

theorem shortCont (x b c : Nat) (h : x < 16) :
    layout (144+x) b c = (8,1+x,0) := by
  unfold layout
  repeat' first | split | (simp <;> omega)

theorem bounds (k b c : Nat) (hb : b < 256) :
    let header := (layout k b c).1
    let size := (layout k b c).2.1
    header ≤ 8*size ∧ size ≤ 130 := by
  unfold layout
  repeat' first | split | (simp <;> omega)

theorem bitWidth (code : List Nat) :
    (code.flatMap byteBits).length = code.length*8 := by
  induction code with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have hb : (byteBits a).length = 8 := by simp [byteBits]
    omega

theorem windowBounds (h : Nat) (code : List Nat) (a : h < code.length*8) :
    h ≤ window h code ∧ window h code < code.length*8 := by
  have len : ((code.flatMap byteBits).drop h).length = code.length*8-h := by
    rw [List.length_drop, bitWidth]
  have := BitStore.markerBound ((code.flatMap byteBits).drop h) (by omega)
  unfold window
  omega

theorem savedLength (h n : Nat) (code : List Nat) (a : n ≤ code.length) :
    ((code.take n).drop h).length = n-h := by simp [List.length_take, a]

theorem callLength (xs : List Nat) (idx : Nat) :
    (execute idx xs).length = xs.length := by
  induction xs generalizing idx with
  | nil => rfl
  | cons a l ih => simp only [execute]; split <;> simp [ih]

theorem callAppend (xs ys : List Nat) (idx : Nat) :
    execute idx (xs ++ ys) = execute idx xs ++ execute (idx + xs.count 136) ys := by
  induction xs generalizing idx with
  | nil => simp [execute]
  | cons a l ih =>
    by_cases eq : a = 136
    · simp [eq, execute, ih, Nat.add_assoc, Nat.add_comm 1]
    · simp [eq, execute, ih]

theorem callCharge (n price budget : Nat) (h : price+28+18*n ≤ budget) :
    Builder.spend budget 0 ([price,18] ++ List.replicate n 18 ++ [5,5]) =
      price+28+18*n := by
  have s : ([price,18] ++ List.replicate n 18 ++ [5,5]).sum = price+28+18*n := by
    simp [Nat.mul_comm n]; omega
  rw [Builder.spendCovered _ _ _ (by omega), s, Nat.zero_add]

theorem noRef (g : Nat) (h : 68 ≤ g) :
    run g 0 [137] = some (6,68,[0]) := by
  simp [run, layout, Builder.spend, show ¬ 18 > g by omega, show ¬ 68 > g by omega]

theorem coldCharge (g : Nat) (h : 18 ≤ g) (a : g < 118) :
    run g 1 [137] = some (14,118,[118]) := by
  simp [run, layout, Builder.spend, show ¬ 18 > g by omega, a]

theorem coldReady (g : Nat) (h : 123 ≤ g) :
    run g 1 [137] = some (0,123,[1]) := by
  simp [run, layout, Builder.spend, show ¬ 18 > g by omega, show ¬ 118 > g by omega,
    show ¬ 123 > g by omega]

theorem referencedCall : run 164 1 [138,216] = some (0,164,[5,1]) := by rfl

end Machine.DataPush

#print axioms Machine.DataPush.shortSlice
#print axioms Machine.DataPush.midSlice
#print axioms Machine.DataPush.longSlice
#print axioms Machine.DataPush.longCont
#print axioms Machine.DataPush.shortCont
#print axioms Machine.DataPush.bounds
#print axioms Machine.DataPush.bitWidth
#print axioms Machine.DataPush.windowBounds
#print axioms Machine.DataPush.savedLength
#print axioms Machine.DataPush.callLength
#print axioms Machine.DataPush.callAppend
#print axioms Machine.DataPush.callCharge
#print axioms Machine.DataPush.noRef
#print axioms Machine.DataPush.coldCharge
#print axioms Machine.DataPush.coldReady
#print axioms Machine.DataPush.referencedCall

namespace Machine.Flow

-- Stack is bottom first. 3 denotes null. 7, 8 and 9 are literal markers.
def conts (k : Nat) : Nat :=
  if k = 13 then 2 else if k < 2 ∨ 9 ≤ k ∧ k ≤ 12 then 1 else 0

def args (k : Nat) : Nat := if k < 4 then 0 else if k < 14 then 1 else 3

def fault (k count : Nat) (xs : List Nat) : Nat :=
  if xs.length + count < args k + conts k then 2
  else if count ≠ conts k then 7
  else if k < 4 then 0
  else if k = 15 ∧ ((xs.getLast?.getD 0) = 3 ↔ (xs[xs.length-2]?.getD 0) ≠ 3) then 7
  else if (xs[xs.length - args k]?.getD 0) = 3 then 7 else 0

inductive Path where
  | fall | ret | alt | callA | jumpA | callB | first | second
  deriving DecidableEq, Repr

open Path

def route (k : Nat) (yes : Bool) : Path :=
  match k with
  | 0 => callA
  | 1 => jumpA
  | 2 => ret
  | 3 => alt
  | 4 => if yes then ret else alt
  | 5 => if yes then ret else fall
  | 6 => if yes then fall else ret
  | 7 => if yes then alt else fall
  | 8 => if yes then fall else alt
  | 9 => if yes then callA else fall
  | 10 => if yes then fall else callA
  | 11 => if yes then jumpA else fall
  | 12 => if yes then fall else jumpA
  | 13 => if yes then callA else callB
  | _ => if yes then first else second

def markers (p : Path) (x y : Nat) : List Nat :=
  match p with
  | ret | alt => []
  | fall => [9]
  | callA => [7,9]
  | jumpA => [7]
  | callB => [8,9]
  | first => [x,9]
  | second => [y,9]

def suffix (p : Path) : List Nat :=
  match p with
  | ret | alt => []
  | callA | callB => [18,5,18,5]
  | _ => [18,5]

def width (k : Nat) : Nat := if k ≥ 14 ∨ k = 7 ∨ k = 8 ∨ 2 ≤ k ∧ k ≤ 4 then 26 else 18

def run (g k count : Nat) (xs : List Nat) : Nat × Nat × List Nat :=
  let err := fault k count xs
  let atArg := xs.length - args k
  let p := route k (xs[atArg]?.getD 0 != 0)
  let tail := if err = 0 then suffix p else [50]
  let gas := Builder.spend g 0 (List.replicate count 18 ++ [width k] ++ tail)
  if gas > g then (14,gas,[gas])
  else if err ≠ 0 then (err,gas,[0])
  else (if p = alt then 1 else 0,gas,
        xs.take atArg ++ markers p (xs[atArg+1]?.getD 0) (xs[atArg+2]?.getD 0))

theorem short (k c : Nat) (xs : List Nat) (h : xs.length + c < args k + conts k) :
    fault k c xs = 2 := by simp [fault,h]

theorem wrongCont (k c : Nat) (xs : List Nat) (h : args k + conts k ≤ xs.length+c)
    (hc : c ≠ conts k) : fault k c xs = 7 := by
  simp [fault,Nat.not_lt.mpr h,hc]

theorem retBool (b : Bool) : route 4 b = (if b then ret else alt) := by cases b <;> rfl

theorem invertRet (b : Bool) : route 5 b = route 6 (!b) := by cases b <;> rfl

theorem invertAlt (b : Bool) : route 7 b = route 8 (!b) := by cases b <;> rfl

theorem invertCall (b : Bool) : route 9 b = route 10 (!b) := by cases b <;> rfl

theorem invertJump (b : Bool) : route 11 b = route 12 (!b) := by cases b <;> rfl

theorem branchOrder (b : Bool) (x y : Nat) :
    markers (route 13 b) x y = [if b then 7 else 8,9] := by cases b <;> rfl

theorem selectOrder (b : Bool) (x y : Nat) :
    markers (route 14 b) x y = [if b then x else y,9] := by cases b <;> rfl

theorem selectSame (b : Bool) : route 14 b = route 15 b := by rfl

theorem jumpSuffix (x y : Nat) : markers callA x y = markers jumpA x y ++ [9] := by rfl

theorem jumpCost : (suffix callA).sum = (suffix jumpA).sum + 23 := by rfl

theorem altKeepsStack (xs : List Nat) (g : Nat) (h : 26 ≤ g) :
    run g 3 0 xs = (1,26,xs) := by
  simp [run, args, fault, conts, width, route, markers, suffix, Builder.spend, Nat.not_lt.mpr h]

theorem retKeepsStack (xs : List Nat) (g : Nat) (h : 26 ≤ g) :
    run g 2 0 xs = (0,26,xs) := by
  simp [run, args, fault, conts, width, route, markers, suffix, Builder.spend, Nat.not_lt.mpr h]

theorem noBudget (xs : List Nat) (g : Nat) (h : g < 18) :
    run g 0 1 xs = (14,18,[18]) := by
  simp [run, Builder.spend, h]

theorem checkedType : run 76 15 0 [1,3,1] = (7,76,[0]) := by rfl

theorem uncheckedType : run 49 14 0 [1,3,1] = (0,49,[3,9]) := by rfl

end Machine.Flow
#print axioms Machine.Flow.short
#print axioms Machine.Flow.wrongCont
#print axioms Machine.Flow.retBool
#print axioms Machine.Flow.invertRet
#print axioms Machine.Flow.invertAlt
#print axioms Machine.Flow.invertCall
#print axioms Machine.Flow.invertJump
#print axioms Machine.Flow.branchOrder
#print axioms Machine.Flow.selectOrder
#print axioms Machine.Flow.selectSame
#print axioms Machine.Flow.jumpSuffix
#print axioms Machine.Flow.jumpCost
#print axioms Machine.Flow.altKeepsStack
#print axioms Machine.Flow.retKeepsStack
#print axioms Machine.Flow.noBudget
#print axioms Machine.Flow.checkedType
#print axioms Machine.Flow.uncheckedType

namespace Machine.RefFlow

-- Routes distinguish inline, first and second child markers.
inductive Route where
  | done | skip | callFirst | callSecond | jumpFirst | callInline | jumpInline
  deriving DecidableEq, Repr

open Route

def need (k : Nat) : Nat :=
  if k = 11 then 2 else if k = 0 ∨ k = 4 ∨ k = 12 then 0 else 1

def takes (k : Nat) : Bool := k == 0 || k == 9 || k == 10 || k == 12

def fault (k refs cont n tag : Nat) : Nat :=
  if refs < need k then 6
  else if n + cont < (takes k).toNat + (if k ≥ 5 then 1 else 0) then 2
  else if cont ≠ (takes k).toNat ∨ k ≥ 5 ∧ tag = 2 then 7 else 0

def bit (m pos : Nat) (neg : Bool) : Bool :=
  let x : Int := if neg then -(m : Int) else m
  (x / (2 ^ pos : Int)) % 2 == 1

def branch (m sub tag : Nat) : Bool :=
  bit m (sub % 32) (tag == 1) != (sub ≥ 32)

def route (k : Nat) (b : Bool) : Route :=
  match k with
  | 0 => jumpInline
  | 1 => callFirst
  | 2 | 3 => jumpFirst
  | 4 => done
  | 5 => if b then callFirst else skip
  | 6 => if b then skip else callFirst
  | 7 => if b then jumpFirst else skip
  | 8 => if b then skip else jumpFirst
  | 9 => if b then callFirst else callInline
  | 10 => if b then callInline else callFirst
  | 11 => if b then callFirst else callSecond
  | 12 => if b then jumpInline else skip
  | _ => if b then jumpFirst else skip

def markers : Route → List Nat
  | done => []
  | skip => [9]
  | callFirst => [7,9]
  | jumpFirst => [7]
  | callSecond => [8,9]
  | callInline => [6,9]
  | jumpInline => [6]

def charge (r : Route) : List Nat :=
  let load := if r = callFirst ∨ r = callSecond ∨ r = jumpFirst then [100] else []
  load ++ (markers r).flatMap fun _ => [18,5]

def view (k : Nat) : List Nat :=
  match k with
  | 0 => [32,0]
  | 3 => [16,1]
  | 4 => [16,0]
  | _ => [0,0]

def run (g k sub refs cont n tag m : Nat) : Nat × Nat × List Nat :=
  let err := fault k refs cont n tag
  let r := route k (if k ≥ 12 then branch m sub tag else m != 0)
  let steps := if err = 0 then charge r else [50]
  let used := Builder.spend g 0 (List.replicate cont 18 ++ [26] ++ steps)
  let keep := if k ≥ 5 ∧ k ≤ 11 then n-1 else n
  if used > g then (14,used,[used])
  else if err ≠ 0 then (err,used,[0])
  else (0,used,keep :: (view k ++ markers r))

theorem missing (k r c n tag : Nat) (h : r < need k) :
    fault k r c n tag = 6 := by simp [fault,h]

theorem missingSecond (n tag : Nat) : fault 11 1 0 n tag = 6 := by rfl

theorem shortBeforeType (tag : Nat) : fault 12 0 0 1 tag = 2 := by rfl

theorem wrongBeforeBranch (tag : Nat) : fault 9 1 0 2 tag = 7 := by rfl

theorem inverseCall (b : Bool) : route 5 b = route 6 (!b) := by cases b <;> rfl

theorem inverseJump (b : Bool) : route 7 b = route 8 (!b) := by cases b <;> rfl

theorem inverseMixed (b : Bool) : route 9 b = route 10 (!b) := by cases b <;> rfl

theorem childOrder (b : Bool) :
    markers (route 11 b) = [if b then 7 else 8,9] := by cases b <;> rfl

theorem bitInverse (m sub tag : Nat) (h : sub < 32) :
    branch m (sub+32) tag = (!(branch m sub tag)) := by
  simp [branch, Nat.add_mod_right, show ¬ sub ≥ 32 by omega]

theorem coldCall : (charge (route 9 true)).sum = (charge (route 9 false)).sum + 100 := by rfl

theorem noRead : charge (route 7 false) = [18,5] := by rfl

theorem bitSkip : charge (route 13 false) = charge (route 12 false) := by rfl

theorem jumpData (n tag m : Nat) (g : Nat) (h : 149 ≤ g) :
    run g 3 0 1 0 n tag m = (0,149,[n,16,1,7]) := by
  simp [run, fault, need, takes, route, charge, markers, view, Builder.spend,
    show ¬ g < 26 by omega, show ¬ g < 126 by omega, show ¬ g < 144 by omega,
    show ¬ g < 149 by omega]

theorem returnData (n tag m : Nat) (g : Nat) (h : 26 ≤ g) :
    run g 4 0 0 0 n tag m = (0,26,[n,16,0]) := by
  simp [run, fault, need, takes, route, charge, markers, view, Builder.spend, Nat.not_lt.mpr h]

theorem firstLoad (n tag m g : Nat) (lo : 26 ≤ g) (hi : g < 126) :
    run g 1 0 1 0 n tag m = (14,126,[126]) := by
  simp [run, fault, need, takes, route, charge, markers, Builder.spend, Nat.not_lt.mpr lo,hi]

theorem noMarkers (n tag m g : Nat) (h : g < 26) :
    run g 4 0 0 0 n tag m = (14,26,[26]) := by simp [run, Builder.spend,h]

end Machine.RefFlow
#print axioms Machine.RefFlow.missing
#print axioms Machine.RefFlow.missingSecond
#print axioms Machine.RefFlow.shortBeforeType
#print axioms Machine.RefFlow.wrongBeforeBranch
#print axioms Machine.RefFlow.inverseCall
#print axioms Machine.RefFlow.inverseJump
#print axioms Machine.RefFlow.inverseMixed
#print axioms Machine.RefFlow.childOrder
#print axioms Machine.RefFlow.bitInverse
#print axioms Machine.RefFlow.coldCall
#print axioms Machine.RefFlow.noRead
#print axioms Machine.RefFlow.bitSkip
#print axioms Machine.RefFlow.jumpData
#print axioms Machine.RefFlow.returnData
#print axioms Machine.RefFlow.firstLoad
#print axioms Machine.RefFlow.noMarkers

namespace Machine.ArgFlow

-- Tokens 256..259 denote -1, -2, null and a missing operand respectively.
def count (x depth : Nat) : Nat := if x = 256 then depth else x
def bad (x : Nat) : Nat := if x = 258 then 7 else if x = 255 ∨ x = 257 then 5 else 0
def capture (k : Nat) : Bool := k == 4 || k == 5 || k == 9
def returns (k : Nat) : Bool := k == 3 || k == 7
def jumps (k : Nat) : Bool := k == 2 || k == 8
def fault (k p r c n : Nat) : Nat :=
  if p = 259 ∨ (c = 0 ∧ n = 0 ∧ ¬returns k) then 2
  else if bad r ≠ 0 then bad r
  else if bad p ≠ 0 then bad p
  else if c = 0 ∧ ¬returns k then
    if (k = 5 ∨ k = 8 ∨ k = 9) ∧ p ≠ 256 ∧ n ≤ p then 2 else 7
  else if count p n > n then 2 else 0

def literal (x : Nat) : Nat := if 10 < x ∧ x < 256 then 34 else 18
def charges (k p r c : Nat) : List Nat :=
  let args := if k < 6 ∨ p = 259 then [] else if k = 6 ∨ k = 9 then
    [literal p,literal r] else [literal p]
  (if c = 0 then [] else [18]) ++ args ++ [if k = 5 then 34 else 26]

-- Only actual stack copies pay for entries beyond the first 32.
def entry (k p n : Nat) : Nat :=
  if p = 256 then 0 else if k = 0 ∨ k = 1 ∨ k = 6 ∨ p < n then p - 32 else 0

def restore (saved available takeN : Nat) : Nat :=
  if saved > 0 ∨ takeN < available then saved + takeN - 32 else 0

-- Keep a saved bottom prefix, then a suffix from the passed inputs,
-- followed by any surviving callee and caller markers.
def plan (k p r c n : Nat) : Nat × List Nat × List Nat :=
  let a := count p n
  let e := fault k p r c n
  let pre := charges k p r c
  let costs := pre ++ [entry k p n]
  if e ≠ 0 then (e,pre ++ [50],[0])
  else if returns k then (0,costs,[0,a])
  else if jumps k then (0,costs ++ [18,5],[0,a,7])
  else if c = 2 then (0,costs ++ [18,18,5],[0,a,7])
  else
    let saved := n - a
    let available := if capture k then a else a+1
    let t := count r available
    let invoke := costs ++ (if capture k then [18] else [18,5])
    if t > available then (2,invoke ++ [50],[0])
    else
      let marks := if capture k ∨ t = 0 then [9] else [7,9]
      let suffix := if capture k then t else t - 1
      (0,invoke ++ [restore saved available t,18,5],saved :: suffix :: marks)

def run (g k p r c n : Nat) : Nat × Nat × List Nat :=
  let (e,steps,vals) := plan k p r c n
  let used := Builder.spend g 0 steps
  if used > g then (14,used,[used]) else (e,used,vals)


theorem allArgs (n : Nat) : count 256 n = n := by rfl

theorem boundedArgs (p n : Nat) (hp : p ≤ 254) : count p n = p := by
  simp [count, show p ≠ 256 by omega]

theorem preservesDepth (p n : Nat) (h : count p n ≤ n) :
    n - count p n + count p n = n := Nat.sub_add_cancel h

theorem savedAndSuffix (n a t : Nat) (h : a ≤ n) (ht : t ≤ a+1) :
    n-a+(t-1) ≤ n := by omega

theorem returnPriority (p n : Nat) : fault 6 p 258 1 n = if p = 259 then 2 else 7 := by
  unfold fault
  by_cases h : p = 259 <;> simp [h,bad]

theorem missingCount (k r c n : Nat) : fault k 259 r c n = 2 := by simp [fault]

theorem immediateType (n : Nat) (hn : 0 < n) : fault 0 15 0 0 n = 7 := by
  simp [fault,bad,returns,Nat.ne_of_gt hn]

theorem earlyDepth (n : Nat) (h : n ≤ 15) : fault 5 15 0 0 n = 2 := by
  by_cases z : n = 0 <;> simp [fault,bad,returns,z,h]

theorem rangeEnds : bad 254 = 0 ∧ bad 255 = 5 ∧ bad 256 = 0 ∧ bad 257 = 5 := by decide

theorem freeSplit (k p n : Nat) (h : p ≤ 32) : entry k p n = 0 := by
  unfold entry
  split <;> try rfl
  split <;> omega

theorem fullMove (n : Nat) : entry 9 n n = 0 := by simp [entry]

theorem copyCost (p n : Nat) (h : p ≤ 254) : entry 6 p n = p - 32 := by
  simp [entry, show p ≠ 256 by omega]

theorem freeReturn (t : Nat) : restore 0 t t = 0 := by simp [restore]

theorem chargedReturn (s a t : Nat) (h : s > 0) :
    restore s a t = s + t - 32 := by simp [restore,h]

theorem calleeDropsPrefix : run 85 4 256 256 2 3 = (0,85,[0,3,7]) := by rfl

theorem captureResumes : run 93 5 2 1 1 3 = (0,93,[1,1,9]) := by rfl

theorem callResumes : run 90 0 2 1 1 3 = (0,90,[1,0,7,9]) := by rfl

theorem lateShort : run 117 0 2 4 1 3 = (2,117,[0]) := by rfl

theorem lateExhausted : run 116 0 2 4 1 3 = (14,117,[117]) := by rfl

theorem returnSuffix : run 26 3 2 256 0 3 = (0,26,[0,2]) := by rfl
end Machine.ArgFlow
#print axioms Machine.ArgFlow.allArgs
#print axioms Machine.ArgFlow.boundedArgs
#print axioms Machine.ArgFlow.preservesDepth
#print axioms Machine.ArgFlow.savedAndSuffix
#print axioms Machine.ArgFlow.returnPriority
#print axioms Machine.ArgFlow.missingCount
#print axioms Machine.ArgFlow.immediateType
#print axioms Machine.ArgFlow.earlyDepth
#print axioms Machine.ArgFlow.rangeEnds
#print axioms Machine.ArgFlow.freeSplit
#print axioms Machine.ArgFlow.fullMove
#print axioms Machine.ArgFlow.copyCost
#print axioms Machine.ArgFlow.freeReturn
#print axioms Machine.ArgFlow.chargedReturn
#print axioms Machine.ArgFlow.calleeDropsPrefix
#print axioms Machine.ArgFlow.captureResumes
#print axioms Machine.ArgFlow.callResumes
#print axioms Machine.ArgFlow.lateShort
#print axioms Machine.ArgFlow.lateExhausted
#print axioms Machine.ArgFlow.returnSuffix

namespace Machine.ThrowFlow

-- Six-bit immediates, eleven-bit immediates and dynamic numbers.
def price (k : Nat) : Nat := if 3 ≤ k ∧ k ≤ 8 then 34 else 26
def hasArg (k : Nat) : Bool := [4,6,8,10,12,14].contains k
def takeBranch (k f : Nat) : Bool :=
  if [1,5,6,11,12].contains k then f != 0
  else if [2,7,8,13,14].contains k then f == 0 else true

-- The condition is read first. Even a skipped dynamic throw checks its number.
def fault (x f : Nat) : Nat :=
  if f = 65539 then 2 else if f = 65538 ∨ x = 65538 then 7
  else if x > 65535 then 5 else 0

def plan (k x f n : Nat) : Nat × List Nat × List Nat :=
  let a := price k
  if fault x f ≠ 0 then (fault x f,[a,50],[0])
  else if takeBranch k f then (x,[a,50],[if hasArg k then 42 else 0])
  else (0,[a,18,5],(if n = 0 then [] else [100]) ++ [9])

-- 65536 is outside every possible explicit exit, including THROW 14.
def run (g k x f n : Nat) : Nat × Nat × List Nat :=
  let (code,charges,values) := plan k x f n
  let used := Builder.spend g 0 charges
  if g < used then (65536,used,[used]) else (code,used,values)

theorem shortOperand (x : Nat) : fault x 65539 = 2 := by rfl

theorem nullBeforeRange (x : Nat) : fault x 65538 = 7 := by simp [fault]

theorem numberRange (x : Nat) (h : 65535 < x) (hn : x ≠ 65538) :
    fault x 0 = 5 := by simp [fault,h,hn]

theorem validCode (x : Nat) (h : x ≤ 65535) : fault x 0 = 0 := by
  simp [fault, show x ≠ 65538 by omega, Nat.not_lt.mpr h]

theorem skippedRange (n : Nat) : plan 12 65536 0 n = (5,[26,50],[0]) := by rfl

theorem dynamicValue (x n : Nat) (h : x ≤ 65535) :
    plan 10 x 0 n = (x,[26,50],[42]) := by
  simp only [plan,validCode x h]
  rfl

theorem skipArgument (x : Nat) (h : x ≤ 2047) :
    plan 6 x 0 1 = (0,[34,18,5],[100,9]) := by
  simp only [plan,validCode x (by omega)]
  rfl

theorem inverted (f : Nat) : takeBranch 14 f = !(takeBranch 12 f) := by
  cases f <;> rfl

theorem immediateCost (k : Nat) (h : 3 ≤ k ∧ k ≤ 8) : price k = 34 := by
  simp [price,h.1,h.2]

theorem explicitFourteen : run 76 12 14 1 1 = (14,76,[42]) := by rfl

theorem exhaustedFourteen : run 75 12 14 1 1 = (65536,76,[76]) := by rfl

theorem zeroArgument : run 84 4 0 0 1 = (0,84,[42]) := by rfl

theorem maxDynamic : run 76 9 65535 0 1 = (65535,76,[0]) := by rfl

theorem implicitReturn : run 48 11 0 0 0 = (65536,49,[49]) := by rfl

end Machine.ThrowFlow
#print axioms Machine.ThrowFlow.shortOperand
#print axioms Machine.ThrowFlow.nullBeforeRange
#print axioms Machine.ThrowFlow.numberRange
#print axioms Machine.ThrowFlow.validCode
#print axioms Machine.ThrowFlow.skippedRange
#print axioms Machine.ThrowFlow.dynamicValue
#print axioms Machine.ThrowFlow.skipArgument
#print axioms Machine.ThrowFlow.inverted
#print axioms Machine.ThrowFlow.immediateCost
#print axioms Machine.ThrowFlow.explicitFourteen
#print axioms Machine.ThrowFlow.exhaustedFourteen
#print axioms Machine.ThrowFlow.zeroArgument
#print axioms Machine.ThrowFlow.maxDynamic
#print axioms Machine.ThrowFlow.implicitReturn

namespace Machine.LoopFlow

-- k is in opcode order, first the eight ordinary loops, then their BRK forms.
def setup (k : Nat) : List Nat :=
  (if k%8/2 = 2 then [18] else []) ++ (if k%2 = 0 then [18] else []) ++
  [if k < 8 then 18 else 26]

-- Maximum positive count and divergent countdowns need only a gas-bounded prefix.
def count (n : Nat) : Nat :=
  if n < 33 then n else if n = 35 then 2147483647 else 0

def fault (n : Nat) : Nat :=
  if n = 39 then 2 else if n = 38 then 7 else if n = 36 ∨ n = 37 then 5 else 0

def cycles (n : Nat) (xs : List Nat) : List Nat :=
  (List.replicate n xs).flatten

def work (g f n : Nat) : List Nat :=
  if f = 0 then cycles (min (count n) (g/23+1)) [18,5]
  else if f = 2 then cycles n [18,5,18,5] ++ [18,5]
  else if n = 0 then cycles (g/67+1) [18,18,26,5]
  else cycles (n-1) [18,18,26,5] ++ (if f = 1 then [18,18,26,5] else [18,18,26])

def plan (g k m n p : Nat) : Nat × List Nat × List Nat :=
  let f := k%8/2
  let pre := setup k
  let err := if f = 0 then fault n else 0
  let skip := (f = 0 ∧ count n = 0) ∨ (f = 2 ∧ n = 0)
  let early := m ≠ 0 ∧ ¬skip
  let entry := pre ++ (if f = 2 then [18,5] else [])
  let val := if f = 0 then 42 else n
  let saved := List.replicate p 100
  if err ≠ 0 then (err,pre ++ [50],[0])
  else if early ∧ m = 2 then (11,entry ++ [26,50],[0])
  else
    let alt := k < 8 ∧ (early ∨ f = 3)
    let after := k%2 = 0 ∧ ¬alt
    let charges := if early then entry ++ [26] else pre ++ work g f n
    let final := if early then val else if f = 0 then 42 + count n else 0
    (if alt then 1 else 0, charges ++ (if after then [18,5] else []),
      saved ++ [final] ++ (if after then [9] else []))

def run (g k m n p : Nat) : Nat × Nat × List Nat :=
  let (code,charges,values) := plan g k m n p
  let used := Builder.spend g 0 charges
  if g < used then (14,used,[used]) else (code,used,values)

theorem cycleSum (n : Nat) (xs : List Nat) :
    (cycles n xs).sum = n * xs.sum := by
  induction n with
  | zero => simp [cycles]
  | succ n ih =>
    simp only [cycles,List.replicate_succ,List.flatten_cons,List.sum_append] at *
    rw [ih,Nat.succ_mul,Nat.add_comm]

theorem repeatBound (g : Nat) : g < (cycles (g/23+1) [18,5]).sum := by
  rw [cycleSum]
  simp
  omega

theorem divergent (g : Nat) : g < (cycles (g/67+1) [18,18,26,5]).sum := by
  rw [cycleSum]
  simp
  omega

theorem whileTest (g n : Nat) : (work g 2 n).sum = n*46 + 23 := by
  simp [work,cycleSum]

theorem untilCost (g n : Nat) : (work g 1 (n+1)).sum = n*67 + 67 := by
  simp [work,cycleSum]

theorem againCost (g n : Nat) : (work g 3 (n+1)).sum = n*67 + 62 := by
  simp [work,cycleSum]

theorem repeatCost (g n : Nat) (h : n ≤ 32) (hg : n*23 ≤ g) :
    (work g 0 n).sum = n*23 := by
  simp [work,cycleSum,count,show n < 33 by omega,show n ≤ g/23 + 1 by omega]

theorem ordinaryCount (n : Nat) (h : n ≤ 35) : fault n = 0 := by
  unfold fault
  repeat first | split | omega

theorem negativeSkip (g : Nat) : work g 0 34 = [] := by simp [work,count,cycles]
theorem endZero : run 18 1 2 0 0 = (0,18,[42]) := by rfl
theorem whileZero : run 100 4 2 0 0 = (0,100,[0,9]) := by rfl
theorem earlyExit : run 62 2 1 2 1 = (1,62,[100,2]) := by rfl
theorem resume : run 93 10 1 2 1 = (0,93,[100,2,9]) := by rfl
theorem rollback : run 112 0 2 1 1 = (11,112,[0]) := by rfl
theorem exhausted : run 111 0 2 1 1 = (14,112,[112]) := by rfl
theorem rangeCheck : run 86 0 0 36 1 = (5,86,[0]) := by rfl

end Machine.LoopFlow
#print axioms Machine.LoopFlow.cycleSum
#print axioms Machine.LoopFlow.repeatBound
#print axioms Machine.LoopFlow.divergent
#print axioms Machine.LoopFlow.whileTest
#print axioms Machine.LoopFlow.untilCost
#print axioms Machine.LoopFlow.againCost
#print axioms Machine.LoopFlow.repeatCost
#print axioms Machine.LoopFlow.ordinaryCount
#print axioms Machine.LoopFlow.negativeSkip
#print axioms Machine.LoopFlow.endZero
#print axioms Machine.LoopFlow.whileZero
#print axioms Machine.LoopFlow.earlyExit
#print axioms Machine.LoopFlow.resume
#print axioms Machine.LoopFlow.rollback
#print axioms Machine.LoopFlow.exhausted
#print axioms Machine.LoopFlow.rangeCheck

namespace Machine.Register

-- A fresh reader continuation exposes its saved register after the live
-- register has been replaced. A set bit retains the original value.
def saved (mask i : Nat) : Bool := (mask / 2^i) % 2 == 1
def legal (i : Nat) : Bool := i < 6 || i == 7
def reader (i : Nat) : List Nat :=
  if i < 4 then [18,18,18,18] else if i = 7 then [26,18,18] else [18,18]
def value (i : Nat) (alt : Bool) : List Nat :=
  if i ≠ 7 then [18] else if alt then [18,26,1] else [26]
def tag (i : Nat) (alt : Bool) : Nat :=
  (if i < 4 then 7 else if i = 7 then 0 else 10) + (if alt then 1 else 0)

def op (k i x : Nat) : List Nat :=
  if k < 9 then [26] else if k = 12 then [34] else
    [if (if k = 13 then x else i) ≤ 10 then 18 else 34,26]

-- Mode 2 lacks the value or destination, mode 3 supplies a non-continuation.
-- The dynamic mask form checks stack depth before rejecting bit six.
def fault (k i x m : Nat) : Nat :=
  if m = 2 ∧ k ≠ 12 then 2
  else if (9 ≤ k ∧ k ≤ 11 ∧ !legal i) ∨ (12 ≤ k ∧ saved x 6) then 5
  else if m = 2 then 2 else if m = 3 ∨ (m = 1 ∧ k ≠ 8) then 7 else 0

def selfSave (k i m : Nat) : Bool :=
  (k == 6 && i == 0) || (k == 7 && i == 1) || (k == 8 && i == m)

def before (k i m : Nat) : List Nat :=
  if m = 4 then List.replicate (k-9) 18
  else if m = 2 then []
  else if m = 3 then (if k ≥ 12 then [18] else [18,18])
  else if m = 1 ∧ k ≠ 8 then (if k = 2 ∨ k = 11 then [18,18] else [18])
  else if selfSave k i m then []
  else if k = 0 ∨ k = 9 then [26] ++ value i true ++ [26]
  else if k = 1 ∨ k = 10 ∨ (k = 5 ∧ i = 0) then [26] ++ value i false
  else if k = 2 ∨ k = 11 then [26] ++ value i false ++ [18]
  else if k ≥ 12 then [26] ++ value i false ++ [26,18]
  else [26,18,26] ++ value i false ++
    (if k = 5 then [26] ++ value i true else if 6 ≤ k then [26] else [])

def after (k i : Nat) : List Nat :=
  let read := [26] ++ reader i
  if k = 0 ∨ k = 9 then reader i
  else if k = 1 ∨ k = 10 ∨ (k = 5 ∧ i = 0) then read
  else if k = 5 then [26,18] ++ read
  else (if 3 ≤ k ∧ k ≤ 8 then [26] else []) ++ value i true ++ [26,18] ++ read

def plan (g k i x m : Nat) : Nat × List Nat × List Nat :=
  let a := before k i m ++ op k i x
  let e := fault k i x m
  if e ≠ 0 then
    -- The installed c2 marker attempts JMPX on an integer, reentering c2.
    let recur := k ≥ 12 ∧ i = 2 ∧ m = 0
    (e,a ++ [50] ++ (if recur then LoopFlow.cycles (g/104+1) [18,18,18,50] else []),[0])
  else if selfSave k i m then (i,a ++ [26,18],[])
  else
    let alt := k == 0 || k == 9 || (k ≥ 12 && !saved x i)
    (0,a ++ after k i,[tag i alt])

def run (g k i x m : Nat) : Nat × Nat × List Nat :=
  let (code,charges,values) := plan g k i x m
  let used := Builder.spend g 0 charges
  if g < used then (14,used,[used]) else (code,used,values)

theorem savedBit (x i : Nat) : saved x i = true ↔ x / 2^i % 2 = 1 := by simp [saved]
theorem validIndex (i : Nat) : legal i = true ↔ i < 6 ∨ i = 7 := by simp [legal]
theorem missingVar (i x : Nat) : fault 13 i x 2 = 2 := by rfl
theorem missingImm (i x : Nat) (h : saved x 6 = true) : fault 12 i x 2 = 5 := by
  simp [fault,h]
theorem badIndex (i : Nat) (h : legal i = false) : fault 11 i 0 4 = 5 := by
  simp [fault,h]
theorem maskCost (i x : Nat) : op 12 i x = [34] := by rfl
theorem longMask (i x : Nat) (h : 10 < x) : op 13 i x = [34,26] := by
  simp [op,Nat.not_le.mpr h]
theorem tupleSize : value 7 true = [18,26,1] := by rfl
theorem reentryBound (g : Nat) : g < (LoopFlow.cycles (g/104+1) [18,18,18,50]).sum := by
  rw [LoopFlow.cycleSum]
  simp
  omega
theorem popSave : run 300 5 3 0 0 = (0,300,[7]) := by rfl
theorem selfAlt : run 70 8 1 0 1 = (1,70,[]) := by rfl
theorem oldCell : run 246 12 4 16 0 = (0,246,[10]) := by rfl
theorem newCell : run 246 12 4 32 0 = (0,246,[11]) := by rfl
theorem tupleGas : run 70 0 7 0 0 = (14,71,[71]) := by rfl
theorem reentry : run 252 13 2 64 0 = (14,302,[302]) := by rfl
theorem typeError : run 112 2 4 0 3 = (7,112,[0]) := by rfl

end Machine.Register
#print axioms Machine.Register.savedBit
#print axioms Machine.Register.validIndex
#print axioms Machine.Register.missingVar
#print axioms Machine.Register.missingImm
#print axioms Machine.Register.badIndex
#print axioms Machine.Register.maskCost
#print axioms Machine.Register.longMask
#print axioms Machine.Register.tupleSize
#print axioms Machine.Register.reentryBound
#print axioms Machine.Register.popSave
#print axioms Machine.Register.selfAlt
#print axioms Machine.Register.oldCell
#print axioms Machine.Register.newCell
#print axioms Machine.Register.tupleGas
#print axioms Machine.Register.reentry
#print axioms Machine.Register.typeError

namespace Machine.ExitFlow

-- A return consumes its chosen slot. Only an alternate return can leave
-- the first slot installed for the next ordinary return.
def slot (k m r : Nat) : Nat :=
  if m = 1 then 9 else if k = 2 ∨ k = r then 8 else 0

def route (k a m : Nat) : List Nat :=
  let first := slot k m a
  let second := slot k m 0
  if first = 0 then [] else if a = 1 ∧ second ≠ 0 then [first,second] else [first]

def saved (k r : Nat) : Bool := k == 5 || k == 3+r
def hook (k m : Nat) : Bool := (k == 3) == (m == 0)
def extra (k a m : Nat) : List Nat :=
  if m = 6 ∧ !saved k a then [8+a] else []
def same (k a m : Nat) : List Nat :=
  if a = 0 then [7] else if m = 1 ∧ k = 10 then [8] else []
def resumes (k a m : Nat) : Bool :=
  a == 0 && (k < 14 || (k == 15 && m == 0))
def price (k : Nat) : Nat := if k ≥ 13 then 34 else 26
def markers (xs : List Nat) : List Nat := xs.flatMap (fun _ => [18,26])

def dict (k a m i : Nat) : Nat × List Nat × List Nat :=
  let suffix := if resumes k a m then [9] else []
  (a,[18,26,price k] ++ (if k = 15 then [18] else []) ++ markers (7::suffix),i::7::suffix)

def plan (k a m i : Nat) : Nat × List Nat × List Nat :=
  if 2 ≤ m ∧ m ≤ 5 then
    let depth := min 2 (m-2)
    (if depth < (if k < 3 then 2 else 1) then 2 else 7,
      List.replicate depth 18 ++ [26,50],[0])
  else if k < 3 then
    let rest := route k a m
    (if rest.isEmpty then a else 0,
      [18] ++ (if m = 1 then [18,26] else []) ++ [18,26,18] ++ markers (7::rest),7::rest)
  else if k < 6 then
    let start := [18,26,26]
    let patch := if m = 6 then [18,26,18,26,18] else []
    let result := 7::extra k a m
    if m = 6 ∨ hook k m then (a,start ++ patch ++ markers result,result) else (m,start,[])
  else if k < 8 then (if k = 7 then 1 else a,[18,26,18,18,26],[7])
  else if k = 8 then (1-a,[26,26],[])
  else if k = 9 then (0,[18,26,18,26,18,18,26],[7,a,9])
  else if k < 12 then
    let result := 7::same k a m
    (a,[18,26,26,26] ++ (if m = 1 then [18,26,18] else []) ++ markers result,result)
  else dict k a m i

def run (g k a m i : Nat) : Nat × Nat × List Nat :=
  let (code,charges,values) := plan k a m i
  let cost := Builder.spend g 0 charges
  if g < cost then (14,cost,[cost]) else (code,cost,values)

theorem occupied (k r : Nat) : slot k 1 r = 9 := by simp [slot]
theorem bothAlt : route 2 1 0 = [8,8] := by decide
theorem bothRet : route 2 0 0 = [8] := by decide
theorem andMiss : route 0 1 0 = [] := by decide
theorem orHit : route 1 1 0 = [8] := by decide
theorem hookBypass (a i : Nat) : plan 3 a 1 i = (1,[18,26,26],[]) := by rfl
theorem restored (a : Nat) : extra 5 a 6 = [] := by simp [extra,saved]
theorem changedNormal : extra 4 0 6 = [8] := by decide
theorem changedAlternate : extra 3 1 6 = [9] := by decide
theorem thenAlt (a i : Nat) : (plan 7 a 0 i).1 = 1 := by rfl
theorem inverse (a : Nat) (h : a ≤ 1) : 1-(1-a) = a := by omega
theorem evaluate (a i : Nat) : (plan 9 a 0 i).2.2 = [7,a,9] := by rfl
theorem saveAlt (m : Nat) : same 11 1 m = [] := by simp [same]
theorem liveAlt : same 10 1 1 = [8] := by decide
theorem selector (k a m i : Nat) : (dict k a m i).2.2.head? = some i := by rfl
theorem jump (a m i : Nat) : (dict 14 a m i).2.2 = [i,7] := by simp [dict,resumes]
theorem call (i : Nat) : (dict 13 0 0 i).2.2 = [i,7,9] := by rfl
theorem prepared (i : Nat) : (dict 15 0 0 i).2.2 = (dict 13 0 0 i).2.2 := by rfl
theorem shortCall (i : Nat) : run 158 12 0 0 i = (0,158,[i,7,9]) := by rfl
theorem longExhausted (i : Nat) : run 165 13 0 0 i = (14,166,[166]) := by rfl

end Machine.ExitFlow
#print axioms Machine.ExitFlow.occupied
#print axioms Machine.ExitFlow.bothAlt
#print axioms Machine.ExitFlow.bothRet
#print axioms Machine.ExitFlow.andMiss
#print axioms Machine.ExitFlow.orHit
#print axioms Machine.ExitFlow.hookBypass
#print axioms Machine.ExitFlow.restored
#print axioms Machine.ExitFlow.changedNormal
#print axioms Machine.ExitFlow.changedAlternate
#print axioms Machine.ExitFlow.thenAlt
#print axioms Machine.ExitFlow.inverse
#print axioms Machine.ExitFlow.evaluate
#print axioms Machine.ExitFlow.saveAlt
#print axioms Machine.ExitFlow.liveAlt
#print axioms Machine.ExitFlow.selector
#print axioms Machine.ExitFlow.jump
#print axioms Machine.ExitFlow.call
#print axioms Machine.ExitFlow.prepared
#print axioms Machine.ExitFlow.shortCall
#print axioms Machine.ExitFlow.longExhausted

namespace Machine.VarInteger

local instance (s : Bool) (w : Nat) (x : Int) : Decidable (Bits.fits s w x) := by
  unfold Bits.fits
  split <;> infer_instance

def width (k : Nat) : Nat := if k < 4 then 4 else 5

def lengthFor (s : Bool) (w : Nat) (x : Int) : Option Nat :=
  (List.range (2^w)).find? fun m => decide (Bits.fits s (8*m) x)

def read (s : Bool) (w r : Nat) (bits : List Nat) : Nat × List Int :=
  let size := Numbers.big (bits.take w)
  let n := 8 * size
  if w+n > bits.length then (9,[0])
  else (0,Numbers.encode (Numbers.value false s n (bits.drop w)) ++
    [Int.ofNat (w+n), Int.ofNat bits.length, 0, Int.ofNat r])

def store (s : Bool) (w used : Nat) (x : Int) : Nat × List Int :=
  match lengthFor s w x with
  | none => (5,[0])
  | some m =>
    if used + w + 8*m > 1023 then (8,[0])
    else (0,IntegerStore.payload false w m ++ IntegerStore.payload false (8*m) x)

def step (k tag n r : Nat) (x : Int) (bits : List Nat) : Nat × List Int :=
  let s := k%2 == 1
  if k%4 < 2 then
    if tag = 0 then (2,[0]) else if tag = 1 then (7,[0]) else read s (width k) r bits
  else if tag < 2 then (2,[0])
  else if tag = 3 ∨ tag = 4 then (7,[0])
  else if tag = 5 then (5,[0])
  else store s (width k) n x

def setup (k tag : Nat) : List Nat :=
  if k%4 < 2 ∨ tag < 2 then []
  else if tag = 4 then [18] else if tag = 5 then [18,18,26] else [18,18,18]

def run (k budget tag n r : Nat) (x : Int) (bits : List Nat) : Nat × Nat × List Int :=
  let (code,values) := step k tag n r x bits
  let gas := Builder.spend budget 0 (setup k tag ++ [26,if code = 0 then 5 else 50])
  if budget < gas then (14,gas,[Int.ofNat gas]) else (code,gas,values)

theorem shortest (s : Bool) (w m : Nat) (x : Int) :
    lengthFor s w x = some m ↔ Bits.fits s (8*m) x ∧ m < 2^w ∧
      ∀ j < m, ¬ Bits.fits s (8*j) x := by
  simp [lengthFor, List.find?_eq_some_iff_getElem]

theorem impossible (s : Bool) (w : Nat) (x : Int) :
    lengthFor s w x = none ↔ ∀ m < 2^w, ¬ Bits.fits s (8*m) x := by
  simp [lengthFor]

theorem minimalZero (s : Bool) (w : Nat) (x : Int) :
    lengthFor s w x = some 0 ↔ x = 0 := by
  simp [shortest, IntegerStore.zeroFits, Nat.two_pow_pos]

theorem limit (s : Bool) (k m : Nat) (x : Int) (h : lengthFor s (width k) x = some m) :
    8*m ≤ (if k < 4 then 120 else 248) := by
  have b := ((shortest ..).mp h).2.1
  by_cases hk : k < 4 <;> simp [width, hk] at b ⊢ <;> omega

theorem truncation (s : Bool) (w r : Nat) (bits : List Nat)
    (h : bits.length < w + 8 * Numbers.big (bits.take w)) :
    read s w r bits = (9,[0]) := by simp [read,h]

theorem shortHeader (s : Bool) (w r : Nat) (bits : List Nat) (h : bits.length < w) :
    read s w r bits = (9,[0]) := by apply truncation; omega

theorem remainder (s : Bool) (w r m : Nat) (bits : List Nat)
    (size : Numbers.big (bits.take w) = m) (h : w+8*m ≤ bits.length) :
    read s w r bits = (0,Numbers.encode (Numbers.value false s (8*m) (bits.drop w)) ++
      [Int.ofNat (w+8*m), Int.ofNat bits.length, 0, Int.ofNat r]) := by
  simp [read, size, Nat.not_lt.mpr h]

theorem rangeFirst (s : Bool) (w used : Nat) (x : Int) (h : lengthFor s w x = none) :
    store s w used x = (5,[0]) := by simp [store,h]

theorem noRoom (s : Bool) (w used m : Nat) (x : Int)
    (h : lengthFor s w x = some m) (no : used+w+8*m > 1023) :
    store s w used x = (8,[0]) := by simp [store,h,no]

theorem exactSize (s : Bool) (w used m : Nat) (x : Int)
    (h : lengthFor s w x = some m) (room : used+w+8*m ≤ 1023) :
    (store s w used x).1 = 0 ∧ (store s w used x).2.length = w+8*m := by
  simp [store,h,Nat.not_lt.mpr room,IntegerStore.payloadLength]

theorem prefixBits (s : Bool) (w used m i : Nat) (x : Int)
    (h : lengthFor s w x = some m) (room : used+w+8*m ≤ 1023) (hi : i < w) :
    (store s w used x).2[IntegerStore.index false w i]? =
      some (if ((Int.ofNat m) % 2^w).toNat.testBit i then 1 else 0) := by
  simp only [store,h,ite_eq_right (Nat.not_lt.mpr room)]
  rw [List.getElem?_append_left (by rw [IntegerStore.payloadLength]; exact (IntegerStore.bigBounds w i hi).1)]
  exact IntegerStore.roundTrip false w i m hi (by simp)

theorem payloadBits (s : Bool) (w used m i : Nat) (x : Int)
    (h : lengthFor s w x = some m) (room : used+w+8*m ≤ 1023) (hi : i < 8*m) :
    (store s w used x).2[w + IntegerStore.index false (8*m) i]? =
      some (if (x % 2^(8*m)).toNat.testBit i then 1 else 0) := by
  simp only [store,h,ite_eq_right (Nat.not_lt.mpr room)]
  rw [List.getElem?_append_right (by rw [IntegerStore.payloadLength]; omega),
    IntegerStore.payloadLength, Nat.add_sub_cancel_left]
  exact IntegerStore.roundTrip false (8*m) i x hi (by simp)

theorem nan (k n r : Nat) (x : Int) (bits : List Nat) (h : 2 ≤ k%4) :
    step k 5 n r x bits = (5,[0]) := by simp [step,Nat.not_lt.mpr h]

theorem noOperands (k n r : Nat) (x : Int) (bits : List Nat) :
    run k 1000 0 n r x bits = (2,76,[0]) := by
  by_cases h : k%4 < 2 <;> simp [run,setup,step,h,Builder.spend]

theorem loadBudget (k n r : Nat) (x : Int) (bits : List Nat) (h : k%4 < 2) :
    run k 25 2 n r x bits = (14,26,[26]) := by simp [run, setup, h, Builder.spend]

theorem storeBudget (k n r : Nat) (x : Int) (bits : List Nat) (h : 2 ≤ k%4) :
    run k 79 2 n r x bits = (14,80,[80]) := by
  simp [run, setup, Nat.not_lt.mpr h, Builder.spend]

end Machine.VarInteger
#print axioms Machine.VarInteger.shortest
#print axioms Machine.VarInteger.impossible
#print axioms Machine.VarInteger.minimalZero
#print axioms Machine.VarInteger.limit
#print axioms Machine.VarInteger.truncation
#print axioms Machine.VarInteger.shortHeader
#print axioms Machine.VarInteger.remainder
#print axioms Machine.VarInteger.rangeFirst
#print axioms Machine.VarInteger.noRoom
#print axioms Machine.VarInteger.exactSize
#print axioms Machine.VarInteger.prefixBits
#print axioms Machine.VarInteger.payloadBits
#print axioms Machine.VarInteger.nan
#print axioms Machine.VarInteger.noOperands
#print axioms Machine.VarInteger.loadBudget
#print axioms Machine.VarInteger.storeBudget

namespace Machine.Page

-- CP0 with logging disabled. x is the available byte count for FE,
-- or the biased signed operand for SETCPX.
def payload (op : Nat) : Nat := if 240 ≤ op then op % 16 + 1 else 0

def immediate (byte : Nat) : Int :=
  if byte < 240 then (byte : Int) else (byte : Int) - 256

def stackPage (tag x : Nat) : Nat :=
  match tag with
  | 0 => 2
  | 1 => if (x : Int) - 32768 = 0 then 0 else 6
  | 3 => 7
  | _ => 5

def fault (op tag x : Nat) : Nat :=
  if op < 256 then if x < payload op then 6 else 0
  else if op = 496 then stackPage tag x
  else if immediate (op - 256) = 0 then 0 else 6

def charge (g used : Nat) : List Nat → Nat
  | [] => used
  | c :: cs => if g < used+c then used+c else charge g (used+c) cs

def run (op tag x g : Nat) : Nat × Nat × List Nat :=
  let code := fault op tag x
  let before := if tag = 4 then [26] else []
  let after := if code ≠ 0 then [50] else if tag = 5 then [5] else [18,5]
  let used := charge g 0 (before ++ [26] ++ after)
  if used > g then (14,used,[used])
  else if code ≠ 0 then (code,used,[0])
  else (0,used,if tag = 5 then [] else [7])

theorem plain (op : Nat) (h : op < 240) : payload op = 0 := by
  simp [payload,Nat.not_le.mpr h]

theorem length (op : Nat) (lo : 240 ≤ op) (hi : op < 256) : payload op = op-239 := by
  simp only [payload,ite_eq_left lo]
  omega

theorem truncated (op tag n : Nat) (h : op < 256) (short : n < payload op) :
    fault op tag n = 6 := by simp [fault,h,short]

theorem complete (op tag n : Nat) (h : op < 256) (ok : payload op ≤ n) :
    fault op tag n = 0 := by simp [fault,h,Nat.not_lt.mpr ok]

theorem negative (byte : Nat) (lo : 240 < byte) (hi : byte < 256) :
    -15 ≤ immediate byte ∧ immediate byte < 0 := by
  unfold immediate
  split <;> omega

theorem direct (byte : Nat) (hi : byte < 256) (valid : byte ≠ 240) :
    fault (256+byte) 0 0 = if byte = 0 then 0 else 6 := by
  unfold fault immediate
  have eq : (if 256+byte-256 < 240 then ((256+byte-256 : Nat) : Int) else ((256+byte-256 : Nat) : Int)-256) = 0 ↔ byte = 0 := by
    split <;> omega
  simp only [ite_eq_right (show ¬256+byte < 256 by omega),ite_eq_right (show 256+byte ≠ 496 by omega),eq]

theorem dynamic (x : Nat) : fault 496 1 x = 0 ↔ x = 32768 := by
  simp [fault,stackPage]
  omega

theorem empty : fault 496 0 0 = 2 := by decide
theorem wrongType : fault 496 3 0 = 7 := by decide
theorem outside (x : Nat) : fault 496 2 x = 5 := by rfl
theorem nan : fault 496 4 0 = 5 := by decide

theorem firstCharge (op x g : Nat) (h : g < 26) :
    run op 0 x g = (14,26,[26]) := by simp [run,charge,h]

theorem noFault (op x g : Nat) (ok : fault op 0 x = 0) (h : 49 ≤ g) :
    run op 0 x g = (0,49,[7]) := by
  simp [run,ok,charge,show ¬g < 26 by omega,show ¬g < 44 by omega,show ¬g < 49 by omega]

theorem returnCost (op x g : Nat) (ok : fault op 0 x = 0) (lo : 44 ≤ g) (hi : g < 49) :
    run op 0 x g = (14,49,[49]) := by
  simp [run,ok,charge,show ¬g < 26 by omega,Nat.not_lt.mpr lo,hi]

theorem stringEnd (op x : Nat) (h : op < 256) (n : x = payload op) :
    run op 5 x 31 = (0,31,[]) := by simp [run,complete op 5 x h (by omega),charge]

theorem refused (op x g : Nat) (bad : fault op 0 x ≠ 0) (h : 76 ≤ g) :
    run op 0 x g = (fault op 0 x,76,[0]) := by
  simp [run,bad,charge,show ¬g < 26 by omega,Nat.not_lt.mpr h]

theorem exceptionCost (op x g : Nat) (bad : fault op 0 x ≠ 0) (lo : 26 ≤ g) (hi : g < 76) :
    run op 0 x g = (14,76,[76]) := by
  simp [run,bad,charge,Nat.not_lt.mpr lo,hi]

theorem nanCost : run 496 4 0 102 = (5,102,[0]) := by decide
end Machine.Page
#print axioms Machine.Page.plain
#print axioms Machine.Page.length
#print axioms Machine.Page.truncated
#print axioms Machine.Page.complete
#print axioms Machine.Page.negative
#print axioms Machine.Page.direct
#print axioms Machine.Page.dynamic
#print axioms Machine.Page.empty
#print axioms Machine.Page.wrongType
#print axioms Machine.Page.outside
#print axioms Machine.Page.nan
#print axioms Machine.Page.firstCharge
#print axioms Machine.Page.noFault
#print axioms Machine.Page.returnCost
#print axioms Machine.Page.stringEnd
#print axioms Machine.Page.refused
#print axioms Machine.Page.exceptionCost
#print axioms Machine.Page.nanCost

namespace Machine.CatchFlow

-- Stack lists have the top on the right. k=256 denotes TRY.
def params (k : Nat) := if k < 256 then k / 16 else 0

def arity (k n : Nat) := if k < 256 then k % 16 else n

def added (m : Nat) := if m < 7 then 2 else 8-m

def entry (k n m : Nat) : Nat :=
  if n + added m < params k + 2 then 2 else if m < 5 then 0 else 7

def saved (k n : Nat) := if k < 256 then n - params k else 0

def stack (n : Nat) : List Nat := (List.range n).map (100 + ·)

def tailValues (k : Nat) (xs : List Nat) :=
  xs.drop (xs.length - arity k xs.length)

def handler (k : Nat) (why : Nat) : Nat × List Nat × List Nat :=
  if arity k 3 > 3 then (2,[50,18,5,50],[])
  else (0,[50,18,5],tailValues k [0,why,8])

def protectedBody (k n m : Nat) : Nat × List Nat × List Nat :=
  if m = 2 then (12,[26,50,26,50],[])
  else if m = 1 ∨ m = 4 then
    let (e,steps,out) := handler k 11
    (e,26 :: steps,out)
  else
    let xs := ((stack n).drop (saved k n)) ++ [7]
    if arity k xs.length > xs.length then
      let (e,steps,out) := handler k 2
      (e,18 :: 5 :: steps,out)
    else (0,[18,5],tailValues k xs)

def execute (k n m : Nat) : Nat × List Nat × List Nat :=
  let setup := List.replicate (added m) 18 ++ [26]
  let fault := entry k n m
  if fault ≠ 0 then (fault,setup ++ [50],[0])
  else
    let (e,steps,out) := protectedBody k n m
    if e ≠ 0 then (e,setup ++ steps,[0])
    else if m = 3 ∨ m = 4 then (13,setup ++ steps ++ [26,50],[0])
    else (0,setup ++ steps ++ [18,5],(stack n).take (saved k n) ++ out ++ [9])

def run (k n m g : Nat) : Nat × Nat × List Nat :=
  let (e,steps,out) := execute k n m
  let gas := Page.charge g 0 steps
  if gas ≤ g then (e,gas,out) else (14,gas,[gas])

theorem missing (k n m : Nat) (h : n + added m < params k + 2) :
    entry k n m = 2 := by simp [entry,h]

theorem wrong (k n m : Nat) (h : params k + 2 ≤ n + added m) (bad : 5 ≤ m) :
    entry k n m = 7 := by simp [entry,Nat.not_lt.mpr h,Nat.not_lt.mpr bad]

theorem valid (k n m : Nat) (ok : m < 5) :
    entry k n m = 0 ↔ params k ≤ n := by
  simp [entry,added,ok,show m < 7 by omega]

theorem keepAll (xs : List Nat) : tailValues 256 xs = xs := by simp [tailValues,arity]

theorem savedLength (k n : Nat) (ok : params k ≤ n) (fixed : k < 256) :
    saved k n + params k = n := by simp [saved,fixed,Nat.sub_add_cancel ok]

theorem savedBound (k n : Nat) : saved k n ≤ n := by
  unfold saved
  split <;> omega

theorem bodySize (k n : Nat) (fixed : k < 256) (ok : params k ≤ n) :
    (((stack n).drop (saved k n)) ++ [7]).length = params k + 1 := by
  simp [stack,saved,fixed]
  omega

theorem returnCount (k : Nat) (xs : List Nat) (ok : arity k xs.length ≤ xs.length) :
    (tailValues k xs).length = arity k xs.length := by
  simp [tailValues]
  omega

theorem nested (k n : Nat) : protectedBody k n 2 = (12,[26,50,26,50],[]) := by
  simp [protectedBody]

theorem caught (k why : Nat) (ok : arity k 3 ≤ 3) :
    handler k why = (0,[50,18,5],tailValues k [0,why,8]) := by
  simp [handler,Nat.not_lt.mpr ok]

theorem handlerUnderflow (k why : Nat) (bad : arity k 3 > 3) :
    handler k why = (2,[50,18,5,50],[]) := by simp [handler,bad]

theorem normal (n : Nat) : run 256 n 0 108 = (0,108,stack n ++ [7] ++ [9]) := by
  simp [run,execute,entry,params,added,protectedBody,saved,arity,tailValues,Page.charge]

theorem caughtStack (n : Nat) : run 256 n 1 184 = (0,184,[0,11,8,9]) := by
  simp [run,execute,entry,params,added,protectedBody,saved,arity,tailValues,handler,Page.charge]

theorem returnCaught : run 19 3 0 181 = (0,181,[100,101,0,2,8,9]) := by decide

theorem handlerRestored : run 256 3 2 214 = (12,214,[0]) := by decide

theorem callerRestored : run 256 3 4 237 = (13,237,[0]) := by decide

theorem unpaid (k n m g : Nat) (h : g < Page.charge g 0 (execute k n m).2.1) :
    (run k n m g).1 = 14 := by simp [run,Nat.not_le.mpr h]

theorem exhausted : run 256 3 1 137 = (14,138,[138]) := by decide

end Machine.CatchFlow
#print axioms Machine.CatchFlow.missing
#print axioms Machine.CatchFlow.wrong
#print axioms Machine.CatchFlow.valid
#print axioms Machine.CatchFlow.keepAll
#print axioms Machine.CatchFlow.savedLength
#print axioms Machine.CatchFlow.savedBound
#print axioms Machine.CatchFlow.bodySize
#print axioms Machine.CatchFlow.returnCount
#print axioms Machine.CatchFlow.nested
#print axioms Machine.CatchFlow.caught
#print axioms Machine.CatchFlow.handlerUnderflow
#print axioms Machine.CatchFlow.normal
#print axioms Machine.CatchFlow.caughtStack
#print axioms Machine.CatchFlow.returnCaught
#print axioms Machine.CatchFlow.handlerRestored
#print axioms Machine.CatchFlow.callerRestored
#print axioms Machine.CatchFlow.unpaid
#print axioms Machine.CatchFlow.exhausted

namespace Machine.ClosureFlow

-- Operands 256..260 denote -1, -2, null, missing and 256.
-- The two RETURN instructions use DEPTH to observe the retained arguments.
def returning (k : Nat) : Bool := k == 1 || k == 2

def literal (x : Nat) : List Nat :=
  if x = 259 then [] else if x ≤ 10 ∨ (256 ≤ x ∧ x ≤ 258) then [18] else [34]

def setup (k p r m n : Nat) : List Nat :=
  let code := if returning k || m == 1 then []
    else if k ≥ 5 then [22] else if m = 2 then [18,26] else [18]
  let args := match k with
    | 2 => literal p
    | 3 | 6 => literal p ++ literal r
    | 4 => literal r
    | _ => []
  List.replicate (n-255) 34 ++ code ++ args ++ [26]

def operand (x limit : Nat) := if x = 258 then 7 else if x > limit then 5 else 0

def entry (k p r m n : Nat) : Nat :=
  if p = 259 ∨ (k = 4 ∧ m = 1 ∧ n = 0) then 2
  else if operand r 256 ≠ 0 then operand r 256
  else if operand p 255 ≠ 0 then operand p 255
  else if n < p + (if m = 1 then 1 else 0) then 2
  else if m = 1 then 7
  else if m = 2 ∧ p > 1 then 3
  else 0

-- m=2 applies a second constraint to a continuation needing one item.
-- Tightening the bound below its remaining demand delays failure until JMPX.
def need (p r m n : Nat) : Nat :=
  if m = 2 then if r < 1-p then n+1 else 1-p
  else if r = 256 then n-p else r

def bound (xs : List Nat) (p extra : Nat) :=
  let free := xs.take (xs.length-p)
  xs.drop (xs.length-p) ++ free.drop (free.length-extra)

def spill (depth : Nat) := depth - 32

def execute (k p r m n : Nat) : Nat × List Nat × List Nat :=
  let before := setup k p r m n
  let fault := entry k p r m n
  let xs := CatchFlow.stack n
  if fault ≠ 0 then (fault,before ++ [50],[0])
  else if returning k then
    let after := if n = p then [18,5] else [spill (n-p),18,5,spill (n+1)]
    (0,before ++ after,xs ++ [p])
  else
    let extra := need p r m n
    let jump := before ++ [spill p,18]
    if extra > n-p then (2,jump ++ [50],[0])
    else
      let call := if p = 0 ∧ extra = n then 0 else spill (p+extra)
      (0,jump ++ [call,18,5],bound xs p extra ++ [7])

def run (k p r m n g : Nat) : Nat × Nat × List Nat :=
  let (status,steps,out) := execute k p r m n
  let cost := Page.charge g 0 steps
  if cost > g then (14,cost,[cost]) else (status,cost,out)

theorem operandOK (x limit : Nat) (h : limit < 258) :
    operand x limit = 0 ↔ x ≤ limit := by
  unfold operand
  repeat' split
  all_goals omega

theorem noOperand (k r m n : Nat) : entry k 259 r m n = 2 := by simp [entry]

theorem noContinuation (r : Nat) : entry 4 0 r 1 0 = 2 := by simp [entry]

theorem topFirst (p : Nat) (ok : p ≠ 259) (m n : Nat) :
    entry 3 p 258 m n = 7 := by simp [entry,ok,operand]

theorem rangeFirst (m n : Nat) : entry 6 258 260 m n = 5 := by simp [entry,operand]

theorem copyBound (k p r m n : Nat) (ok : entry k p r m n = 0) : p ≤ n := by
  unfold entry at ok
  repeat' split at ok
  all_goals omega

theorem invalidType (p n : Nat) (v : p ≤ 255) (room : p < n) :
    entry 0 p 256 1 n = 7 := by
  simp [entry,operand,show p ≠ 259 by omega,show p ≠ 258 by omega,Nat.not_lt.mpr v]
  omega

theorem overbound (p : Nat) (h : p > 1) (v : p ≤ 15) (n : Nat) (enough : p ≤ n) :
    entry 0 p 256 2 n = 3 := by
  simp [entry,operand,h,show p ≠ 259 by omega,show p ≠ 258 by omega,
    show ¬ p > 255 by omega,Nat.not_lt.mpr enough]

theorem unrestricted (p n : Nat) : need p 256 0 n = n-p := by simp [need]

theorem fixed (p r n : Nat) (h : r < 256) : need p r 0 n = r := by
  simp [need,Nat.ne_of_lt h]

theorem delayed (n : Nat) : need 0 0 2 n > n := by simp [need]

theorem alreadyBound (r n : Nat) : need 1 r 2 n = 0 := by simp [need]

theorem boundSize (xs : List Nat) (p extra : Nat) (fit : p + extra ≤ xs.length) :
    (bound xs p extra).length = p+extra := by
  simp [bound]
  omega

theorem noCopy (xs : List Nat) (extra : Nat) :
    bound xs 0 extra = xs.drop (xs.length-extra) := by simp [bound]

theorem onlyCopy (xs : List Nat) (p : Nat) :
    bound xs p 0 = xs.drop (xs.length-p) := by simp [bound]

theorem noExtraCost (d : Nat) : spill d = 0 ↔ d ≤ 32 := by unfold spill; omega

theorem returnOrder (k p r m n : Nat) (h : returning k = true) (ok : entry k p r m n = 0) :
    (execute k p r m n).2.2 = CatchFlow.stack n ++ [p] := by simp [execute,ok,h]

theorem unpaid (k p r m n g : Nat) (h : g < Page.charge g 0 (execute k p r m n).2.1) :
    (run k p r m n g).1 = 14 := by simp [run,h]

theorem rotation : run 0 1 2 0 4 85 = (0,85,[103,101,102,7]) := by decide

theorem delayedGas : run 0 0 0 2 4 137 = (14,138,[138]) := by decide

end Machine.ClosureFlow
#print axioms Machine.ClosureFlow.operandOK
#print axioms Machine.ClosureFlow.noOperand
#print axioms Machine.ClosureFlow.noContinuation
#print axioms Machine.ClosureFlow.topFirst
#print axioms Machine.ClosureFlow.rangeFirst
#print axioms Machine.ClosureFlow.copyBound
#print axioms Machine.ClosureFlow.invalidType
#print axioms Machine.ClosureFlow.overbound
#print axioms Machine.ClosureFlow.unrestricted
#print axioms Machine.ClosureFlow.fixed
#print axioms Machine.ClosureFlow.delayed
#print axioms Machine.ClosureFlow.alreadyBound
#print axioms Machine.ClosureFlow.boundSize
#print axioms Machine.ClosureFlow.noCopy
#print axioms Machine.ClosureFlow.onlyCopy
#print axioms Machine.ClosureFlow.noExtraCost
#print axioms Machine.ClosureFlow.returnOrder
#print axioms Machine.ClosureFlow.unpaid
#print axioms Machine.ClosureFlow.rotation
#print axioms Machine.ClosureFlow.delayedGas

namespace Machine.DataSize

-- The chain has identifiers 0..d-1. The two branches use d and d+1,
-- except when their representations coincide. The root is separate.
def branches (s d : Nat) : List Nat :=
  if s < 6 then [] else if s = 8 then [d,d] else if s = 7 then [d,d+1,d,d+1] else [d,d+1]

def rootRefs (s d : Nat) : List Nat :=
  if s < 5 then List.replicate s 0 else if s = 5 then [0,1,2,3] else branches s d

def distinct (s d : Nat) := (branches s d).eraseDups.length

def cells (t s d : Nat) :=
  if t = 1 then 0 else d + distinct s d + (if t = 3 then 1 else 0)

def bits (t s w d : Nat) := if t = 1 then 0 else w + distinct s d

def refs (t s d : Nat) :=
  if t = 1 then 0 else (rootRefs s d).length + distinct s d + (d-1)

def entry (op t x : Nat) :=
  if t = 0 ∨ x = 43 then 2
  else if x = 42 then 7
  else if (if op < 2 then t ≠ 1 ∧ t ≠ 3 else t ≠ 4) then 7
  else if x = 41 ∨ x = 44 then 5 else 0

def visits (n x : Nat) := if x = 40 then n else min x n

def execute (op t s w d x : Nat) : Nat × List Nat × List Nat :=
  let setup := if x = 44 then [26,26] else [26]
  let fault := entry op t x
  if fault ≠ 0 then (fault,setup ++ [50],[0])
  else
    let n := cells t s d
    let k := visits n x
    let scan := setup ++ List.replicate k 100
    let quiet := op % 2 = 0
    if k < n then
      if quiet then (0,scan ++ [5],[0]) else (8,scan ++ [50],[0])
    else (0,scan ++ [5],[n,bits t s w d,refs t s d] ++ (if quiet then [1] else []))

def run (op t s w d x g : Nat) : Nat × Nat × List Nat :=
  let (status,steps,out) := execute op t s w d x
  let cost := Page.charge g 0 steps
  if cost > g then (14,cost,[cost]) else (status,cost,out)

theorem ordinary (s d : Nat) (h : s < 6) : distinct s d = 0 := by simp [distinct,branches,h]

theorem equalChildren (d : Nat) : distinct 8 d = 1 := by
  simp [distinct,branches,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]

theorem differentChildren (d : Nat) : distinct 6 d = 2 := by
  simp [distinct,branches,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop,
    show (d+1 == d) = false by simp]

theorem repeatedChildren (d : Nat) : distinct 7 d = 2 := by
  simp [distinct,branches,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop,
    show (d+1 == d) = false by simp, show (d == d+1) = false by simp]

theorem countRoot (s d : Nat) : cells 3 s d = cells 4 s d + 1 := by simp [cells]

theorem sameBits (s w d : Nat) : bits 3 s w d = bits 4 s w d := by simp [bits]

theorem sameRefs (s d : Nat) : refs 3 s d = refs 4 s d := by simp [refs]

theorem repeatCells (t d : Nat) : cells t 7 d = cells t 6 d := by
  simp [cells,repeatedChildren,differentChildren]

theorem repeatRefs (t d : Nat) (h : t ≠ 1) : refs t 7 d = refs t 6 d + 2 := by
  simp [refs,h,repeatedChildren,differentChildren,rootRefs,branches]
  omega

theorem nullTotals (s w d : Nat) : (cells 1 s d,bits 1 s w d,refs 1 s d) = (0,0,0) := by
  simp [cells,bits,refs]

theorem noLimit (op t : Nat) : entry op t 43 = 2 := by simp [entry]

theorem typeFirst (op : Nat) : entry op 2 41 = 7 := by
  unfold entry
  split <;> simp_all

theorem sliceNull (x : Nat) (h : x ≠ 43) : entry 2 1 x = 7 := by simp [entry,h]

theorem bounded (n x : Nat) : visits n x ≤ n := by simp [visits]; split <;> omega

theorem complete (n x : Nat) : visits n x = n ↔ x = 40 ∨ n ≤ x := by
  unfold visits
  split <;> omega

theorem quietFail (t s w d x : Nat) (ok : entry 0 t x = 0)
    (small : visits (cells t s d) x < cells t s d) :
    (execute 0 t s w d x).2.2 = [0] := by simp [execute,ok,small]

theorem loudFail (t s w d x : Nat) (ok : entry 3 t x = 0)
    (small : visits (cells t s d) x < cells t s d) :
    (execute 3 t s w d x).1 = 8 := by simp [execute,ok,small]

theorem unpaid (op t s w d x g : Nat)
    (h : g < Page.charge g 0 (execute op t s w d x).2.1) :
    (run op t s w d x g).1 = 14 := by simp [run,h]

theorem boundary : run 0 3 8 7 1 3 331 = (0,331,[3,8,3,1]) := by decide

theorem shortGas : run 1 3 4 1 2 2 225 = (14,226,[226]) := by decide

end Machine.DataSize
#print axioms Machine.DataSize.ordinary
#print axioms Machine.DataSize.equalChildren
#print axioms Machine.DataSize.differentChildren
#print axioms Machine.DataSize.repeatedChildren
#print axioms Machine.DataSize.countRoot
#print axioms Machine.DataSize.sameBits
#print axioms Machine.DataSize.sameRefs
#print axioms Machine.DataSize.repeatCells
#print axioms Machine.DataSize.repeatRefs
#print axioms Machine.DataSize.nullTotals
#print axioms Machine.DataSize.noLimit
#print axioms Machine.DataSize.typeFirst
#print axioms Machine.DataSize.sliceNull
#print axioms Machine.DataSize.bounded
#print axioms Machine.DataSize.complete
#print axioms Machine.DataSize.quietFail
#print axioms Machine.DataSize.loudFail
#print axioms Machine.DataSize.unpaid
#print axioms Machine.DataSize.boundary
#print axioms Machine.DataSize.shortGas

namespace Machine.GasFlow

-- Program fragments are executed with zero gas credit. The first field
-- after the charge in each receipt is the committed bit.
abbrev Receipt := Nat × Nat × List Nat

def outOfGas (cost c : Nat) : Receipt := (14,cost,[c,cost])

def operand (p x : Nat) :=
  if p = 3 then 4 else if x = 0 then 2 else if x = 1 then 7 else 0

def budget (op x g m : Nat) :=
  if op = 0 then m else if op = 1 then if x = 3 then m else min (x-4) m else g

def prelude (p : Nat) : List Nat :=
  if p = 0 then [] else if p = 1 then [26,18] else [26]

def raise (n b c code : Nat) : Receipt :=
  if n+50 > b then outOfGas (n+50) c else (code,n+50,[c,0])

def finish (t n b c : Nat) (stack : List Nat) : Receipt :=
  if t < 2 then
    if n+5 > b then outOfGas (n+5) c else (0,n+5,1::stack)
  else if n+26 > b then outOfGas (n+26) c else raise (n+26) b c 16

def suffix (t n b c : Nat) (stack : List Nat) : Receipt :=
  if t = 0 ∨ t = 2 then finish t n b c stack
  else if n+26 > b then outOfGas (n+26) c
  else if t = 4 then finish t (n+26) b 1 stack
  else finish t (n+26) b c (stack ++ [n+26])

def run (op x p t g m : Nat) : Receipt :=
  let start := Page.charge g 0 (prelude p)
  if start > g then outOfGas start 0
  else
    let before := if p = 2 then 1 else 0
    let n := start + 26
    let b := budget op x g m
    if n > g then outOfGas n before
    else if op = 1 ∧ operand p x ≠ 0 then raise n g before (operand p x)
    else if n > b then outOfGas n before
    else suffix t n b (if op = 3 then 1 else before) (if op = 2 then [n] else [])

theorem accept (x g m : Nat) : budget 0 x g m = m := by simp [budget]

theorem wide (g m : Nat) : budget 1 3 g m = m := by simp [budget]

theorem negative (g m : Nat) : budget 1 2 g m = 0 := by simp [budget]

theorem bounded (x g m : Nat) : budget 1 x g m ≤ m := by
  simp [budget]
  split <;> omega

theorem exact (x g m : Nat) (h : x ≤ m) : budget 1 (x+4) g m = x := by
  simp [budget,show x+4 ≠ 3 by omega,Nat.min_eq_left h]

theorem unchanged (op x g m : Nat) (h : op ≥ 2) : budget op x g m = g := by
  simp [budget,show op ≠ 0 by omega,show op ≠ 1 by omega]

theorem nonfinite (x : Nat) : operand 3 x = 4 := by simp [operand]

theorem missing (p : Nat) (h : p ≠ 3) : operand p 0 = 2 := by simp [operand,h]

theorem wrongType (p : Nat) (h : p ≠ 3) : operand p 1 = 7 := by simp [operand,h]

theorem dropCost (g : Nat) (h : g ≥ 26) : Page.charge g 0 (prelude 1) = 44 := by
  simp [prelude,Page.charge,Nat.not_lt.mpr h]

theorem commitSurvives (n b code : Nat) : (raise n b 1 code).2.2.head? = some 1 := by
  unfold raise
  split <;> rfl

theorem failedThrow (n b c : Nat) (xs : List Nat) (h : n+26 > b) :
    finish 2 n b c xs = outOfGas (n+26) c := by simp [finish,h]

theorem failedHandler (n b c : Nat) (xs : List Nat) (h : n+26 ≤ b) (l : b < n+76) :
    finish 2 n b c xs = outOfGas (n+76) c := by
  simp [finish,raise,Nat.not_lt.mpr h,Nat.add_assoc,l]

theorem committedThrow (n b c : Nat) (xs : List Nat) (h : n+102 ≤ b) :
    suffix 4 n b c xs = (16,n+102,[1,0]) := by
  simp [suffix,finish,raise,Nat.add_assoc,show ¬ b < n+26 by omega,
    show ¬ b < n+52 by omega,Nat.not_lt.mpr h]

theorem returnCost (n b c : Nat) (xs : List Nat) (h : n+5 ≤ b) :
    finish 0 n b c xs = (0,n+5,1::xs) := by simp [finish,Nat.not_lt.mpr h]

theorem unpaidCommit : run 3 0 0 0 25 300 = outOfGas 26 0 := by decide

theorem paidCommit : run 3 0 0 0 26 300 = outOfGas 31 1 := by decide

theorem restoredBudget : run 0 0 0 1 26 300 = (0,57,[1,52]) := by decide

theorem tooSmall : run 1 5 2 0 250 300 = outOfGas 52 1 := by decide

theorem measurements : run 2 0 1 1 101 101 = (0,101,[1,70,96]) := by decide

end Machine.GasFlow
#print axioms Machine.GasFlow.accept
#print axioms Machine.GasFlow.wide
#print axioms Machine.GasFlow.negative
#print axioms Machine.GasFlow.bounded
#print axioms Machine.GasFlow.exact
#print axioms Machine.GasFlow.unchanged
#print axioms Machine.GasFlow.nonfinite
#print axioms Machine.GasFlow.missing
#print axioms Machine.GasFlow.wrongType
#print axioms Machine.GasFlow.dropCost
#print axioms Machine.GasFlow.commitSurvives
#print axioms Machine.GasFlow.failedThrow
#print axioms Machine.GasFlow.failedHandler
#print axioms Machine.GasFlow.committedThrow
#print axioms Machine.GasFlow.returnCost
#print axioms Machine.GasFlow.unpaidCommit
#print axioms Machine.GasFlow.paidCommit
#print axioms Machine.GasFlow.restoredBudget
#print axioms Machine.GasFlow.tooSmall
#print axioms Machine.GasFlow.measurements

namespace Machine.ParamRead

-- A register has a distinguished null, an integer, or indexed tuple entries.
-- The projected programs return a scalar and leave the bottom witness intact.
inductive Entry where
  | null
  | num (n : Nat)
  | tuple (xs : List Entry)

def get (e : Entry) (i : Nat) : Except Nat Entry :=
  match e with
  | .tuple xs => match xs[i]? with | some x => .ok x | none => .error 5
  | _ => .error 7

def slot (k : Nat) :=
  if k < 17 then k else if k = 17 then 9 else if k < 273 then k - 18 else 17

def read (k : Nat) (outer : Entry) : Except Nat Entry := do
  let params ← get outer 0
  let item ← get params (slot k)
  if k < 273 then return item else get item (k - 273)

def leading (start n : Nat) : List Entry :=
  (List.range n).map (fun i => .num (start + i))

def input (k s : Nat) : Entry :=
  let incoming := leading 2000 (k-273) ++
    (if s = 6 then [] else if s = 7 then [.null] else [.num (2000 + (k-273))])
  let items := leading 1000 (slot k) ++
    (if s = 3 then [] else if s = 4 then [.null] else if s = 5 then [.num (1000 + slot k)]
     else [.tuple incoming])
  .tuple (if s = 0 then [] else if s = 1 then [.null] else if s = 2 then [.num 42]
          else [.tuple items])

def price (k : Nat) := if 18 ≤ k ∧ k < 273 then 34 else 26

abbrev Receipt := Nat × Nat × List Nat

def finish (g cost code : Nat) (stack : List Nat) : Receipt :=
  if g < cost then (14,cost,[cost]) else (code,cost,stack)

def execute (k g : Nat) (c7 : Entry) : Receipt :=
  let n := price k
  if g < n then (14,n,[n]) else
  match read k c7 with
  | .error code => finish g (n+50) code [0]
  | .ok e =>
    let scalar := match e with | .null => 0 | .num x => x | .tuple _ => 1
    finish g (n+5) 0 ([55,scalar] ++ (if k = 17 then [32] else []))

def run (k s g : Nat) := execute k g (input k s)

theorem empty (k : Nat) : read k (.tuple []) = .error 5 := by rfl

theorem nullParent (k : Nat) : read k (.tuple [.null]) = .error 7 := by rfl

theorem numberParent (k x : Nat) : read k (.tuple [.num x]) = .error 7 := by rfl

theorem shortTuple (xs : List Entry) (i : Nat) (h : xs.length ≤ i) :
    get (.tuple xs) i = .error 5 := by simp [get, List.getElem?_eq_none h]

theorem lastEntry (xs : List Entry) (x : Entry) :
    get (.tuple (xs ++ [x])) xs.length = .ok x := by simp [get]

theorem shortParameters (k : Nat) (xs : List Entry) (h : xs.length ≤ slot k) :
    read k (.tuple [.tuple xs]) = .error 5 := by
  change (get (.tuple xs) (slot k) >>= _) = _
  rw [shortTuple xs _ h]
  rfl

theorem direct (k : Nat) (xs : List Entry) (x : Entry) (h : xs.length = slot k)
    (small : k < 273) : read k (.tuple [.tuple (xs ++ [x])]) = .ok x := by
  simp [read, get, ← h, small, Bind.bind, Except.bind]
  rfl

theorem nested (j : Nat) (xs : List Entry) (x : Entry) (h : xs.length = 17) :
    read (273+j) (.tuple [.tuple (xs ++ [x])]) = get x j := by
  have a : slot (273+j) = xs.length := by unfold slot; repeat' first | omega | split
  simp [read, get, a, show ¬273+j < 273 by omega, Bind.bind, Except.bind]

theorem incomingShort (j : Nat) (xs ys : List Entry) (h : xs.length = 17) (e : ys.length ≤ j) :
    read (273+j) (.tuple [.tuple (xs ++ [.tuple ys])]) = .error 5 := by
  rw [nested j xs _ h, shortTuple ys j e]

theorem incomingLast (xs ys : List Entry) (h : xs.length = 17) (x : Entry) :
    read (273+ys.length) (.tuple [.tuple (xs ++ [.tuple (ys ++ [x])])]) = .ok x := by
  rw [nested _ xs _ h, lastEntry]

theorem incomingNull (xs : List Entry) (h : xs.length = 17) (j : Nat) :
    read (273+j) (.tuple [.tuple (xs ++ [.null])]) = .error 7 := by
  rw [nested j xs _ h]
  rfl

theorem longIndex (j : Nat) (h : j < 255) : slot (18+j) = j := by
  unfold slot
  repeat' first | omega | split

theorem longPrice (j : Nat) (h : j < 255) : price (18+j) = 34 := by
  unfold price
  split <;> omega

theorem shortPrice (k : Nat) (h : k ≤ 17) : price k = 26 := by
  unfold price
  split <;> omega

theorem unpaid (k g : Nat) (c7 : Entry) (h : g < price k) :
    execute k g c7 = (14,price k,[price k]) := by simp [execute, h]

theorem handler (k g code : Nat) (c7 : Entry) (e : read k c7 = .error code)
    (h : price k + 50 ≤ g) : execute k g c7 = (code,price k + 50,[0]) := by
  simp [execute, finish, e, show ¬g < price k by omega, Nat.not_lt.mpr h]

theorem unpaidHandler (k g code : Nat) (c7 : Entry) (e : read k c7 = .error code)
    (h : price k ≤ g) (b : g < price k + 50) :
    execute k g c7 = (14,price k + 50,[price k + 50]) := by
  simp [execute, finish, e, Nat.not_lt.mpr h, b]

theorem unpaidReturn (k g : Nat) (c7 x : Entry) (e : read k c7 = .ok x)
    (h : price k ≤ g) (b : g < price k + 5) :
    execute k g c7 = (14,price k + 5,[price k + 5]) := by
  simp [execute, finish, e, Nat.not_lt.mpr h, b]

theorem configDict (g x : Nat) (c7 : Entry) (e : read 17 c7 = .ok (.num x))
    (h : 31 ≤ g) : execute 17 g c7 = (0,31,[55,x,32]) := by
  simp [execute, price, finish, e, show ¬g < 26 by omega, Nat.not_lt.mpr h]

theorem nullValue (k g : Nat) (c7 : Entry) (e : read k c7 = .ok .null) (ne : k ≠ 17)
    (h : price k + 5 ≤ g) : execute k g c7 = (0,price k+5,[55,0]) := by
  simp [execute, finish, e, ne, show ¬g < price k by omega, Nat.not_lt.mpr h]

end Machine.ParamRead
#print axioms Machine.ParamRead.empty
#print axioms Machine.ParamRead.nullParent
#print axioms Machine.ParamRead.numberParent
#print axioms Machine.ParamRead.shortTuple
#print axioms Machine.ParamRead.lastEntry
#print axioms Machine.ParamRead.shortParameters
#print axioms Machine.ParamRead.direct
#print axioms Machine.ParamRead.nested
#print axioms Machine.ParamRead.incomingShort
#print axioms Machine.ParamRead.incomingLast
#print axioms Machine.ParamRead.incomingNull
#print axioms Machine.ParamRead.longIndex
#print axioms Machine.ParamRead.longPrice
#print axioms Machine.ParamRead.shortPrice
#print axioms Machine.ParamRead.unpaid
#print axioms Machine.ParamRead.handler
#print axioms Machine.ParamRead.unpaidHandler
#print axioms Machine.ParamRead.unpaidReturn
#print axioms Machine.ParamRead.configDict
#print axioms Machine.ParamRead.nullValue

namespace Machine.GlobalReg

-- Zero represents null. All integers in the projected c7 tuple are positive.
-- Before the operation slot j holds j+1. SET writes null or 999.
def charge (k i n s : Nat) :=
  if k < 2 then 0 else if i < n then n else if s = 1 then 0 else i + 1

def size (k i n s : Nat) := max n (charge k i n s)

def old (n j : Nat) := if j < n then j+1 else 0

def item (k i n s j : Nat) :=
  if k ≥ 2 ∧ i = j then (if s = 1 then 0 else 999) else old n j

def values (k i n s : Nat) : List Nat :=
  (List.range (size k i n s)).map (item k i n s)

def stack (k i n s : Nat) : List Nat :=
  let xs := values k i n s
  let output := xs.length :: xs
  if k < 2 then old n i :: output else output

-- Shapes 2..4 encode a null, a negative and a too-large index. Shapes
-- 5 and 6 omit all operands or supply only the index for SETGLOBVAR.
def fault (s : Nat) :=
  if s ≥ 5 then 2 else if s = 2 then 7 else if s ≥ 3 then 5 else 0

abbrev Receipt := Nat × Nat × List Nat

def run (k i n s g : Nat) : Receipt :=
  if g < 26 then (14,26,[26])
  else if fault s ≠ 0 then
    if g < 76 then (14,76,[76]) else (fault s,76,[0])
  else
    let paid := 26 + charge k i n s
    if g < paid then (14,paid,[paid])
    else if g < paid+26 then (14,paid+26,[paid+26])
    else if g < paid+31 then (14,paid+31,[paid+31])
    else (0,paid+31,stack k i n s)

theorem width (k i n s : Nat) : (values k i n s).length = size k i n s := by
  simp [values]

theorem getSize (k i n s : Nat) (h : k < 2) : size k i n s = n := by
  simp [size, charge, h]

theorem getUnchanged (k i n s : Nat) (h : k < 2) :
    values k i n s = (List.range n).map (old n) := by
  simp [values, item, getSize k i n s h, show ¬k ≥ 2 by omega]

theorem getMissing (n i : Nat) (h : n ≤ i) : old n i = 0 := by
  simp [old, Nat.not_lt.mpr h]

theorem getPresent (n i : Nat) (h : i < n) : old n i = i+1 := by
  simp [old, h]

theorem replaceCharge (k i n s : Nat) (h : k ≥ 2) (present : i < n) :
    charge k i n s = n := by simp [charge, Nat.not_lt.mpr h, present]

theorem extend (k i n : Nat) (h : k ≥ 2) (outside : n ≤ i) :
    size k i n 0 = i+1 := by
  simp [size, charge, Nat.not_lt.mpr h, Nat.not_lt.mpr outside]
  omega

theorem nullOutside (k i n : Nat) (h : k ≥ 2) (outside : n ≤ i) :
    charge k i n 1 = 0 ∧ size k i n 1 = n := by
  simp [size, charge, Nat.not_lt.mpr h, Nat.not_lt.mpr outside]

theorem untouched (k i n s j : Nat) (other : i ≠ j) :
    item k i n s j = old n j := by simp [item, other]

theorem padding (k i n s j : Nat) (a : n ≤ j) (b : j < i) :
    item k i n s j = 0 := by
  rw [untouched _ _ _ _ _ (by omega), getMissing _ _ a]

theorem replacement (k i n s : Nat) (h : k ≥ 2) :
    item k i n s i = if s = 1 then 0 else 999 := by simp [item,h]

theorem atIndex (k i n s j : Nat) (h : j < size k i n s) :
    (values k i n s)[j]? = some (item k i n s j) := by
  simp [values, h]

theorem bounded (k i n s : Nat) (a : i < 255) (b : n ≤ 255) :
    size k i n s ≤ 255 := by
  unfold size charge
  repeat' first | omega | split

theorem underflow (s : Nat) (h : 5 ≤ s) : fault s = 2 := by simp [fault,h]

theorem badType : fault 2 = 7 := by decide

theorem badIndex : fault 3 = 5 ∧ fault 4 = 5 := by decide

theorem unpaid (k i n s g : Nat) (h : g < 26) : run k i n s g = (14,26,[26]) := by
  simp [run,h]

theorem failedHandler (k i n s g : Nat) (e : fault s ≠ 0) (a : 26 ≤ g) (b : g < 76) :
    run k i n s g = (14,76,[76]) := by simp [run,e,Nat.not_lt.mpr a,b]

theorem failedWrite (k i n s g : Nat) (e : fault s = 0) (a : 26 ≤ g)
    (b : g < 26 + charge k i n s) :
    run k i n s g = (14,26 + charge k i n s,[26 + charge k i n s]) := by
  simp [run,e,Nat.not_lt.mpr a,b]

theorem exactReturn (k i n s : Nat) (e : fault s = 0) :
    run k i n s (26 + charge k i n s + 31) =
      (0,26 + charge k i n s + 31,stack k i n s) := by
  simp [run,e]
  repeat' first | omega | split | rfl

end Machine.GlobalReg
#print axioms Machine.GlobalReg.width
#print axioms Machine.GlobalReg.getSize
#print axioms Machine.GlobalReg.getUnchanged
#print axioms Machine.GlobalReg.getMissing
#print axioms Machine.GlobalReg.getPresent
#print axioms Machine.GlobalReg.replaceCharge
#print axioms Machine.GlobalReg.extend
#print axioms Machine.GlobalReg.nullOutside
#print axioms Machine.GlobalReg.untouched
#print axioms Machine.GlobalReg.padding
#print axioms Machine.GlobalReg.replacement
#print axioms Machine.GlobalReg.atIndex
#print axioms Machine.GlobalReg.bounded
#print axioms Machine.GlobalReg.underflow
#print axioms Machine.GlobalReg.badType
#print axioms Machine.GlobalReg.badIndex
#print axioms Machine.GlobalReg.unpaid
#print axioms Machine.GlobalReg.failedHandler
#print axioms Machine.GlobalReg.failedWrite
#print axioms Machine.GlobalReg.exactReturn

namespace Machine.Address

-- h is the leading eleven bits padded on the right. n is the actual
-- slice length. The three-bit 101 and two-bit 11 tags are forbidden.
def span (h : Nat) :=
  if h < 512 then 2 else if h < 1024 then 11 + h % 512 else if h < 1280 then 267 else 0

def load (k : Nat) : Bool := k < 2 || (8 ≤ k && k < 12)

def accepted (k h : Nat) : Bool :=
  if h < 512 then k < 4 || k == 10 || k == 11
  else if h < 1024 then k < 4 else h < 1280

def fits (k h n r : Nat) : Bool :=
  accepted k h && span h ≤ n && (load k || (n == span h && r == 0))

def valid (k t h n r b : Nat) : Bool :=
  if k ≥ 14 ∧ t = 1 then b + 2 ≤ 1023
  else t == 3 && fits k h n r && (k < 12 || b + span h ≤ 1023)

def entry (k t b : Nat) :=
  if t = 0 ∨ (k ≥ 12 ∧ b = 1025) then 2
  else if b = 1024 then 7
  else if t = 3 ∨ k = 15 ∨ (k = 14 ∧ t = 1) then 0 else 7

def fault (k e : Nat) (ok : Bool) :=
  if e ≠ 0 then e else if ok ∨ k % 2 = 1 then 0 else if k < 12 then 9 else 8

def flag (k : Nat) (ok : Bool) :=
  if k % 2 = 0 then 0 else if ok = decide (k < 12) then 2 else 1

def form (k h : Nat) (ok : Bool) :=
  if ok then
    if k ≥ 12 then 6
    else if load k then if k ≥ 10 ∧ h < 512 then 2 else 1
    else 2 + k / 2
  else if k ≥ 12 then 9 else if load k then 7 else 8

-- A biased int8 workchain is followed by eight unsigned 32-bit words
-- only for the integer rewrite. Other slice payloads are input windows.
def wc (h : Nat) := (h % 256 + 128) % 256

def output (k t h : Nat) (ok : Bool) (words : List Nat) :=
  let f := form k h ok
  let used := if ok then if t = 1 then 2 else span h else 0
  let chain := if ok ∧ 1024 ≤ h ∧ h < 1280 then wc h else 0
  [f,used,chain,flag k ok] ++ (if f = 4 then words else [])

def run (k t h n r b g : Nat) (words : List Nat) : Nat × Nat × List Nat :=
  let ok := valid k t h n r b
  let err := fault k (entry k t b) ok
  let setup := if b < 1024 then [18,18] else []
  let cost := Page.charge g 0 (setup ++ [26,if err = 0 then 5 else 50])
  if cost > g then (14,cost,[cost]) else
    (err,cost,if err = 0 then output k t h ok words else [0])

theorem external (x : Nat) (h : x < 512) : span (512+x) = 11+x := by
  simp [span,show ¬512+x < 512 by omega,show 512+x < 1024 by omega,
    show (512+x)%512 = x by omega]

theorem standard (x : Nat) (h : x < 256) : span (1024+x) = 267 := by
  unfold span
  repeat' first | omega | split

theorem signed (x : Nat) (h : x < 256) :
    wc (1024+x) = if x < 128 then x+128 else x-128 := by
  unfold wc
  split <;> omega

theorem forbidden (k h n r : Nat) (z : h ≥ 1280) : fits k h n r = false := by
  simp [fits,accepted,show ¬h < 512 by omega,show ¬h < 1024 by omega,Nat.not_lt.mpr z]

theorem loadTail (k h n r : Nat) (l : load k = true) (a : accepted k h = true) :
    fits k h n r = true ↔ span h ≤ n := by simp [fits,l,a]

theorem exact (k h n r : Nat) (l : load k = false) (a : accepted k h = true) :
    fits k h n r = true ↔ n = span h ∧ r = 0 := by
  simp [fits,l,a]
  omega

theorem standardStore (x n r b : Nat) (h : x < 256) :
    valid 12 3 (1024+x) n r b = true ↔ n = 267 ∧ r = 0 ∧ b ≤ 756 := by
  have a : accepted 12 (1024+x) = true := by
    simp [accepted,show ¬1024+x < 512 by omega,show 1024+x < 1280 by omega]
  simp [valid,fits,a,load,standard x h]
  omega

theorem nullStore (b : Nat) : valid 14 1 0 0 0 b = true ↔ b ≤ 1021 := by
  simp [valid]

theorem missing (k b : Nat) : entry k 0 b = 2 := by simp [entry]

theorem wrongBuilder : entry 15 1 1024 = 7 := by decide

theorem typeFirst (k : Nat) (ok : Bool) : fault k 7 ok = 7 := by simp [fault]

theorem quiet (k : Nat) (h : k%2 = 1) : fault k 0 false = 0 := by simp [fault,h]

theorem failedLoad (h : Nat) : form 1 h false = 7 := by simp [form,load]

theorem failedParse (h : Nat) : form 3 h false = 8 := by simp [form,load]

theorem flags (ok : Bool) : flag 1 ok + flag 13 ok = 3 := by cases ok <;> decide

theorem integer (x : Nat) (h : x < 256) (words : List Nat) :
    output 4 3 (1024+x) true words = [4,267,wc (1024+x),0] ++ words := by
  simp [output,form,load,flag,standard x h,show 1024+x < 1280 by omega]

theorem absent : run 10 3 0 2 0 1025 31 [] = (0,31,[2,2,0,0]) := by decide

theorem loud : run 12 3 1024 268 0 0 112 [] = (8,112,[0]) := by decide

theorem restored : run 13 3 1024 267 1 0 67 [] = (0,67,[9,0,0,2]) := by decide

theorem handlerGas : run 12 3 1024 268 0 0 111 [] = (14,112,[112]) := by decide

end Machine.Address
#print axioms Machine.Address.external
#print axioms Machine.Address.standard
#print axioms Machine.Address.signed
#print axioms Machine.Address.forbidden
#print axioms Machine.Address.loadTail
#print axioms Machine.Address.exact
#print axioms Machine.Address.standardStore
#print axioms Machine.Address.nullStore
#print axioms Machine.Address.missing
#print axioms Machine.Address.wrongBuilder
#print axioms Machine.Address.typeFirst
#print axioms Machine.Address.quiet
#print axioms Machine.Address.failedLoad
#print axioms Machine.Address.failedParse
#print axioms Machine.Address.flags
#print axioms Machine.Address.integer
#print axioms Machine.Address.absent
#print axioms Machine.Address.loud
#print axioms Machine.Address.restored
#print axioms Machine.Address.handlerGas

namespace Machine.DictWire

-- HashmapE wrappers only. A store appends one bit to a builder and a
-- reference iff the root is present. Reads keep the original cell identity.
def tag (k t bit : Nat) := if k = 0 then if t = 2 then 0 else 1 else bit

def fits (k n r a : Nat) : Prop :=
  if k = 0 then n+1 ≤ 1023 ∧ r+a ≤ 4 else 1 ≤ n ∧ a ≤ r

instance (k n r a : Nat) : Decidable (fits k n r a) := by
  unfold fits
  split <;> infer_instance

def error (k t n r bit b : Nat) : Nat :=
  if t = 0 ∨ (k = 0 ∧ b = 0) then 2
  else if (k = 0 ∧ (b = 2 ∨ t = 1)) ∨ (k ≠ 0 ∧ t ≠ 3) then 7
  else if fits k n r (tag k t bit) then 0
  else if k = 0 then 8 else if k ≤ 5 then 9 else 0

-- First field selects output layout, next two are builder size or
-- consumed slice prefix, last field encodes no flag, false, or true.
def output (k t n r bit : Nat) : List Nat :=
  if k = 0 then [1,n+1,r+tag k t bit,0]
  else if fits k n r bit then
    [if k ≤ 5 then k+2 else k,1,bit,if k ≤ 5 then 0 else 2]
  else [if k = 7 then 0 else 2,0,0,1]

def run (k t n r bit b g : Nat) : Nat × Nat × List Nat :=
  let code := error k t n r bit b
  let setup := if b = 1 then [18,18] else []
  let used := Page.charge g 0 (setup ++ [26,if code = 0 then 5 else 50])
  if g < used then (14,used,[used])
  else if code = 0 then (0,used,output k t n r bit) else (code,used,[0])

theorem missing (k n r bit b : Nat) : error k 0 n r bit b = 2 := by simp [error]

theorem builderMissing (t n r : Nat) : error 0 t n r 0 0 = 2 := by simp [error]

theorem badSlice (k t n r bit : Nat) (h : k ≠ 0) (u : t ≠ 0) (v : t ≠ 3) :
    error k t n r bit 0 = 7 := by simp [error,h,u,v]

theorem badBuilder (t n r : Nat) (u : t ≠ 0) : error 0 t n r 0 2 = 7 := by simp [error,u]

theorem badRoot (n r : Nat) : error 0 1 n r 0 1 = 7 := by simp [error]

theorem emptyRoot (n r : Nat) : error 0 2 n r 0 1 = 0 ↔ n < 1023 ∧ r ≤ 4 := by
  simp [error,fits,tag] <;> omega

theorem presentRoot (n r : Nat) : error 0 3 n r 0 1 = 0 ↔ n < 1023 ∧ r < 4 := by
  simp [error,fits,tag] <;> omega

theorem full (t n r : Nat) (u : t = 2 ∨ t = 3) (h : n ≥ 1023 ∨ r + tag 0 t 0 > 4) :
    run 0 t n r 0 1 112 = (8,112,[0]) := by
  have z : ¬ fits 0 n r (tag 0 t 0) := by simp [fits]; omega
  rcases u with rfl|rfl <;> simp [run,error,z] <;> rfl

theorem stored (t n r : Nat) (u : t = 2 ∨ t = 3) (h : fits 0 n r (tag 0 t 0)) :
    run 0 t n r 0 1 67 = (0,67,[1,n+1,r+tag 0 t 0,0]) := by
  rcases u with rfl|rfl <;> simp [run,error,h,output] <;> rfl

theorem decodeSuffix (t n r : Nat) (u : t = 2 ∨ t = 3) (h : fits 0 n r (tag 0 t 0)) :
    let xs := (run 0 t n r 0 1 67).2.2
    run 4 3 (xs[1]! - n) (xs[2]! - r) (tag 0 t 0) 0 31 = (0,31,[6,1,tag 0 t 0,0]) := by
  rw [stored t n r u h]
  change run 4 3 (n + 1 - n) (r + tag 0 t 0 - r) (tag 0 t 0) 0 31 = _
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  rcases u with rfl|rfl <;> rfl

theorem loud (k n r bit : Nat) (h : k ≠ 0) (u : k ≤ 5) :
    error k 3 n r bit 0 = 9 ↔ n = 0 ∨ r < bit := by
  simp [error,tag,fits,h,u] <;> omega

theorem skip (n r bit : Nat) (h : fits 1 n r bit) :
    output 1 3 n r bit = [3,1,bit,0] := by simp [output,h]

theorem wrapper (n r bit : Nat) (h : fits 2 n r bit) :
    output 2 3 n r bit = [4,1,bit,0] := by simp [output,h]

theorem preWrapper (n r bit : Nat) (h : fits 3 n r bit) :
    output 3 3 n r bit = [5,1,bit,0] := by simp [output,h]

theorem root (k n r bit : Nat) (h : fits k n r bit) (u : k = 4 ∨ k = 5) :
    output k 3 n r bit = [k+2,1,bit,0] := by rcases u with rfl|rfl <;> simp [output,h]

theorem quiet (k n r bit : Nat) (h : fits k n r bit) (u : k = 6 ∨ k = 7) :
    run k 3 n r bit 0 31 = (0,31,[k,1,bit,2]) := by
  rcases u with rfl|rfl <;> simp [run,error,output,tag,h] <;> rfl

theorem restored (n r bit : Nat) (h : ¬ fits 6 n r bit) :
    run 6 3 n r bit 0 31 = (0,31,[2,0,0,1]) := by simp [run,error,output,tag,h] <;> rfl

theorem preFailure (n r bit : Nat) (h : ¬ fits 7 n r bit) :
    run 7 3 n r bit 0 31 = (0,31,[0,0,0,1]) := by simp [run,error,output,tag,h] <;> rfl

theorem setupGas (t n r : Nat) : run 0 t n r 0 1 35 = (14,36,[36]) := by rfl

theorem handlerGas (k t n r bit : Nat) (h : error k t n r bit 0 ≠ 0) :
    run k t n r bit 0 75 = (14,76,[76]) := by simp [run,h] <;> rfl

end Machine.DictWire

#print axioms Machine.DictWire.missing
#print axioms Machine.DictWire.builderMissing
#print axioms Machine.DictWire.badSlice
#print axioms Machine.DictWire.badBuilder
#print axioms Machine.DictWire.badRoot
#print axioms Machine.DictWire.emptyRoot
#print axioms Machine.DictWire.presentRoot
#print axioms Machine.DictWire.full
#print axioms Machine.DictWire.stored
#print axioms Machine.DictWire.decodeSuffix
#print axioms Machine.DictWire.loud
#print axioms Machine.DictWire.skip
#print axioms Machine.DictWire.wrapper
#print axioms Machine.DictWire.preWrapper
#print axioms Machine.DictWire.root
#print axioms Machine.DictWire.quiet
#print axioms Machine.DictWire.restored
#print axioms Machine.DictWire.preFailure
#print axioms Machine.DictWire.setupGas
#print axioms Machine.DictWire.handlerGas

namespace Machine.Division

-- Normalize the divisor to positive before Euclidean division. Flag 0
-- chooses floor, 1 nearest with ties toward +infinity, 2 ceiling.
def positive (m : Nat) (x d : Int) : Int × Int :=
  let q := x / d
  let r := x % d
  if (m = 1 ∧ 2*r ≥ d) ∨ (m = 2 ∧ r ≠ 0) then (q+1,r-d) else (q,r)

def signed (m : Nat) (x d : Int) : Int × Int :=
  if d < 0 then
    let qr := positive m (-x) (-d)
    (qr.1,-qr.2)
  else positive m x d

def select (f : Nat) (q r : Int) : List Int :=
  if f / 4 = 1 then [q] else if f / 4 = 2 then [r] else [q,r]

-- The wire uses the first integer above the signed 257-bit range for NaN.
def nan : Int := 2^256

def clip (x : Int) : Int := if -nan ≤ x ∧ x < nan then x else nan

def values (k f s : Nat) (x y z w : Int) : List Int :=
  let pow : Int := 2^(s-1)
  let a := if k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 10 ∨ k = 11 then x*y
    else if k = 6 ∨ k = 7 ∨ k = 12 then x*pow else x
  let n := a + (if f < 4 then w else 0)
  let d := if k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 9 ∨ k = 11 then pow else z
  if s = 0 ∨ 257 < s ∨ d = 0 then select f nan nan
  else
    let qr := signed (f%4) n d
    select f (clip qr.1) (clip qr.2)

def fault (k f t s : Nat) (out : List Int) : Nat :=
  if f%4 = 3 then 6 else if t = 0 then 2 else if t = 1 then 7
  else if k < 8 ∧ (s = 0 ∨ s > 257) then 5 else if t ≠ 3 then 7
  else if k < 8 ∧ nan ∈ out then 4 else 0

def run (k f t s g : Nat) (x y z w : Int) : Nat × Nat × List Int :=
  let out := values k f s x y z w
  let err := fault k f t s out
  let width := if 7 ≤ k ∨ k = 2 ∨ k = 5 then 34 else 26
  let gas := Page.charge g 0 [width,if err = 0 then 5 else 50]
  if g < gas then (14,gas,[gas]) else if err = 0 then (0,gas,out) else (err,gas,[0])

theorem positiveIdentity (m : Nat) (x d : Int) :
    (positive m x d).1*d + (positive m x d).2 = x := by
  have h := Int.ediv_mul_add_emod x d
  unfold positive
  dsimp
  split <;> simp [Int.add_mul] <;> omega

theorem identity (m : Nat) (x d : Int) : (signed m x d).1*d + (signed m x d).2 = x := by
  unfold signed
  split
  · have h := positiveIdentity m (-x) (-d)
    rw [Int.mul_neg] at h
    dsimp
    omega
  · exact positiveIdentity m x d

theorem floor (x d : Int) (h : 0 < d) : 0 ≤ (positive 0 x d).2 ∧ (positive 0 x d).2 < d := by
  simp [positive]
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ h⟩

theorem nearest (x d : Int) (h : 0 < d) :
    -d ≤ 2*(positive 1 x d).2 ∧ 2*(positive 1 x d).2 < d := by
  have lo := Int.emod_nonneg x (show d ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos x h
  simp [positive]
  split <;> dsimp <;> omega

theorem half (x d : Int) (h : 2*(x%d) = d) : (positive 1 x d).1 = x/d + 1 := by
  simp [positive,h]

theorem ceiling (x d : Int) (h : 0 < d) : -d < (positive 2 x d).2 ∧ (positive 2 x d).2 ≤ 0 := by
  have lo := Int.emod_nonneg x (show d ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos x h
  simp [positive]
  split <;> dsimp <;> omega

theorem negative (m : Nat) (x d : Int) (h : d < 0) :
    signed m x d = ((positive m (-x) (-d)).1,-(positive m (-x) (-d)).2) := by
  simp [signed,h]

theorem lower : clip (-nan) = -nan := by decide

theorem limits (x : Int) : clip x = nan ↔ x < -nan ∨ nan ≤ x := by
  unfold clip
  split <;> omega

theorem selection (q r : Int) : select 4 q r = [q] ∧ select 8 q r = [r] ∧
    select 0 q r = [q,r] ∧ select 12 q r = [q,r] := by simp [select]

theorem zero (x y w : Int) (f : Nat) : values 0 f 1 x y 0 w = select f nan nan := by
  simp [values]

theorem addFirst : values 0 0 1 (nan-1) 0 2 1 = [nan/2,0] := by decide

theorem clippedPair : run 10 12 3 1 39 (-nan) (-nan) 1 0 = (0,39,[nan,0]) := by decide

theorem remOnly : run 3 8 3 1 31 (-nan) (-nan) 1 0 = (0,31,[0]) := by decide

theorem invalid (k f t s : Nat) (xs : List Int) (h : f%4 = 3) : fault k f t s xs = 6 := by
  simp [fault,h]

theorem absent (k s : Nat) (xs : List Int) : fault k 0 0 s xs = 2 := by simp [fault]

theorem topType (k s : Nat) (xs : List Int) : fault k 0 1 s xs = 7 := by simp [fault]

theorem badShift (xs : List Int) : fault 1 0 2 258 xs = 5 := by simp [fault]

theorem quietShift (x y z w : Int) : run 9 12 3 258 39 x y z w = (0,39,[nan,nan]) := by
  rfl

theorem handler : run 0 4 3 1 75 1 0 0 0 = (14,76,[76]) := by decide

end Machine.Division

#print axioms Machine.Division.positiveIdentity
#print axioms Machine.Division.identity
#print axioms Machine.Division.floor
#print axioms Machine.Division.nearest
#print axioms Machine.Division.half
#print axioms Machine.Division.ceiling
#print axioms Machine.Division.negative
#print axioms Machine.Division.lower
#print axioms Machine.Division.limits
#print axioms Machine.Division.selection
#print axioms Machine.Division.zero
#print axioms Machine.Division.addFirst
#print axioms Machine.Division.clippedPair
#print axioms Machine.Division.remOnly
#print axioms Machine.Division.invalid
#print axioms Machine.Division.absent
#print axioms Machine.Division.topType
#print axioms Machine.Division.badShift
#print axioms Machine.Division.quietShift
#print axioms Machine.Division.handler

namespace Machine.ConfigQuery

-- Only the selected transaction context fields are observed. Both
-- dictionaries have key 19 as their sole entry. Costs are for cold reads.
def gid (p : Nat) := [0,1,2147483647,2147483648,4294967295][p]?.getD 0

def signedId (x : Nat) : Int := if x < 2^31 then x else (x:Int)-2^32

def error (k a : Nat) : Nat :=
  if a = 1 then 2 else if a = 2 ∨ a = 5 then 7
  else if 2 ≤ k ∧ (a = 3 ∨ (a = 4 ∧ k ≠ 9)) then 5 else 0

def rounded (n : Nat) := (n + 65535) / 65536

def gasPrice (x : Nat) (mc simple : Bool) :=
  (if simple then 0 else 7) + rounded ((if simple then x else x-3) * (if mc then 65537 else 32767))

def storage (n b delta : Nat) (mc : Bool) :=
  rounded ((n*(if mc then 101 else 23) + b*(if mc then 47 else 17))*delta)

def forward (n b : Nat) (mc simple : Bool) :=
  (if simple then 0 else if mc then 23 else 17) +
    rounded (n*(if mc then 999 else 443) + b*(if mc then 47 else 31))

def original (x : Nat) (mc : Bool) := x*65536 / (65536 - if mc then 16384 else 21845)

-- Result tags indicate a number, null, cell with or without flag,
-- history item, or a signed global ID encoded as a 32-bit word.
def output (k p a x : Nat) (mc : Bool) : List Nat :=
  let hit := a = 0 ∧ x = 19
  if k ≤ 1 then
    if hit then [3-k,gid p] else [k,0]
  else if k ≤ 4 then [4,k-2]
  else if k = 5 then [5,gid p]
  else if k = 6 ∨ k = 10 then [0,gasPrice x mc (k == 10)]
  else if k = 7 then [0,storage x (x+1) (x+2) mc]
  else if k = 9 then [0,original (if a = 4 then 2^63 else x) mc]
  else if k = 12 then [0,if hit then 123 else 0]
  else [0,forward x (x+1) mc (k == 11)]

def run (k p a x : Nat) (mc : Bool) (g : Nat) : Nat × Nat × List Nat :=
  let e := error k a
  let width := if 2 ≤ k ∧ k ≤ 4 then 34 else 26
  let load := if e = 0 ∧ ((k ≤ 1 ∧ a ≠ 4) ∨ k = 12) then [100] else []
  let used := Page.charge g 0 ([width] ++ load ++ [if e = 0 then 5 else 50])
  if g < used then (14,used,[used]) else if e ≠ 0 then (e,used,[0]) else (0,used,output k p a x mc)

theorem ceiling (n : Nat) : n ≤ rounded n * 65536 ∧ rounded n * 65536 < n+65536 := by
  unfold rounded
  omega

theorem exact (n : Nat) : rounded (n*65536) = n := by unfold rounded; omega

theorem flat (x : Nat) (mc : Bool) (h : x ≤ 3) : gasPrice x mc false = 7 := by
  simp [gasPrice,Nat.sub_eq_zero_of_le h,rounded]

theorem gasVariable (x : Nat) (mc : Bool) :
    gasPrice (x+3) mc false = 7 + gasPrice x mc true := by simp [gasPrice]

theorem storageZero (n b : Nat) (mc : Bool) : storage n b 0 mc = 0 := by
  simp [storage,rounded]

theorem forwardLump (n b : Nat) (mc : Bool) :
    forward n b mc false = (if mc then 23 else 17) + forward n b mc true := by simp [forward]

theorem originalFloor (x : Nat) (mc : Bool) :
    let d := 65536 - if mc then 16384 else 21845
    original x mc * d ≤ x*65536 ∧ x*65536 < (original x mc+1)*d := by
  cases mc <;> simp [original] <;> omega

theorem globalSign : signedId (gid 2) = 2147483647 ∧ signedId (gid 3) = -2147483648 ∧
    signedId (gid 4) = -1 := by decide

theorem history (k p x : Nat) (mc : Bool) (lo : 2 ≤ k) (hi : k ≤ 4) :
    output k p 0 x mc = [4,k-2] := by simp [output,hi,show ¬ k ≤ 1 by omega]

theorem pair (p : Nat) (mc : Bool) : output 0 p 0 19 mc = [3,gid p] := by rfl

theorem optional (p : Nat) (mc : Bool) : output 1 p 0 19 mc = [2,gid p] := by rfl

theorem miss (k p x : Nat) (mc : Bool) (h : k ≤ 1) (nok : x ≠ 19) :
    output k p 0 x mc = [k,0] := by simp [output,h,nok]

theorem extra (p x : Nat) (mc : Bool) : output 12 p 0 x mc = [0,if x = 19 then 123 else 0] := by
  simp [output]

theorem absent (k : Nat) : error k 1 = 2 := by simp [error]

theorem wrong (k a : Nat) (h : a = 2 ∨ a = 5) : error k a = 7 := by
  rcases h with rfl|rfl <;> rfl

theorem oversized (k : Nat) (h : k ≥ 6) : error k 4 = 0 ↔ k = 9 := by
  simp [error,show 2 ≤ k by omega]

theorem skipped (p x : Nat) (mc : Bool) : run 1 p 4 x mc 31 = (0,31,[1,0]) := by
  simp [run,error,output] <;> rfl

theorem cold (p x : Nat) (mc : Bool) : run 0 p 0 x mc 125 = (14,126,[126]) := by rfl

theorem shortReturn (p x : Nat) (mc : Bool) : run 12 p 0 x mc 130 = (14,131,[131]) := by rfl

theorem handler (p x : Nat) (mc : Bool) : run 7 p 3 x mc 75 = (14,76,[76]) := by rfl

end Machine.ConfigQuery

#print axioms Machine.ConfigQuery.ceiling
#print axioms Machine.ConfigQuery.exact
#print axioms Machine.ConfigQuery.flat
#print axioms Machine.ConfigQuery.gasVariable
#print axioms Machine.ConfigQuery.storageZero
#print axioms Machine.ConfigQuery.forwardLump
#print axioms Machine.ConfigQuery.originalFloor
#print axioms Machine.ConfigQuery.globalSign
#print axioms Machine.ConfigQuery.history
#print axioms Machine.ConfigQuery.pair
#print axioms Machine.ConfigQuery.optional
#print axioms Machine.ConfigQuery.miss
#print axioms Machine.ConfigQuery.extra
#print axioms Machine.ConfigQuery.absent
#print axioms Machine.ConfigQuery.wrong
#print axioms Machine.ConfigQuery.oversized
#print axioms Machine.ConfigQuery.skipped
#print axioms Machine.ConfigQuery.cold
#print axioms Machine.ConfigQuery.shortReturn
#print axioms Machine.ConfigQuery.handler

namespace Machine.DictRead

-- Width-eight dictionaries with no keys, only 42, or 42 and 170.
-- Tags 1 and 2 below identify these leaves. The mask for a two-leaf
-- root is 3. Mask 4 means the operation does not return a root.
def mode (k i : Nat) :=
  if k = 1 ∨ k = 3 then i else if k = 4 then i/4
  else if k < 9 then i/2 else 1+i%2

def number (m x : Nat) : Int := if m = 1 ∧ x ≥ 128 then (x : Int)-256 else x

def key (v : Nat) := if v = 1 then 42 else 170

def present (n v : Nat) : Bool := v ≥ 1 && v ≤ 2 && v ≤ n

def eligible (k i x v : Nat) : Bool :=
  if 5 ≤ k ∧ k ≤ 8 then true
  else if k ≠ 4 then x == key v
  else
    let d := number (mode k i) (key v) - number (mode k i) x
    if i%4 < 2 then decide (0 < d ∨ (d = 0 ∧ i%2 = 1))
    else decide (d < 0 ∨ (d = 0 ∧ i%2 = 1))

def candidates (k i n x : Nat) : List Nat :=
  let signed := mode k i == 1
  let descending := if k = 4 then i%4 ≥ 2 else k%2 = 0
  let ordered := if signed then [2,1] else [1,2]
  (if descending then ordered.reverse else ordered).filter fun v => present n v && eligible k i x v

def pick (k i n x : Nat) := (candidates k i n x).headD 0

def removes (k : Nat) : Bool := k == 1 || k == 2 || k == 7 || k == 8

def root (k n v : Nat) := if removes k then ((2^n-1) - v) else 4

def route (k i v : Nat) := if k < 9 then 0 else if v = 0 then k-6 else if i < 2 then 1 else 2

def layout (k i n v : Nat) : List Nat :=
  let ref := k = 3 ∨ (k ≠ 4 ∧ i%2 = 1)
  let item := if v = 0 then (if k = 3 then 3 else 0) else
    if k = 1 ∨ k ≥ 9 then 0 else if ref then 2 else 1
  let tag := if v ≠ 0 ∧ 4 ≤ k ∧ k ≤ 8 then mode k i + 1 else 0
  let flag := if k = 3 ∨ k ≥ 9 then 0 else if v = 0 then 1 else 2
  [v, root k n v, item, tag, flag, route k i v]

def reads (k i n x v : Nat) : List Nat :=
  let near := if k = 4 ∧ x ≠ key v then
    [if n = 2 ∧ x / 128 ≠ key v / 128 then 100 else 25] else []
  let again := if k = 7 ∨ k = 8 then List.replicate n 25 else []
  let rebuild := if removes k ∧ n = 2 then [100,500] else []
  let slice := if 4 ≤ k ∧ k ≤ 8 ∧ mode k i = 0 then [500] else []
  List.replicate n 100 ++ if v = 0 then [] else near ++ again ++ rebuild ++ slice

def continuation (k i v : Nat) : List Nat :=
  if k < 9 then [5] else if i ≥ 2 ∧ v ≠ 0 then [18,5,18,5] else [18,5]

def run (k i n x t g : Nat) : Nat × Nat × List Nat :=
  let e := if t = 0 then 0 else if t = 1 then 2 else if t = 4 then 5 else 7
  let v := pick k i n x
  let costs := if e ≠ 0 then [50] else reads k i n x v ++ continuation k i v
  let used := Page.charge g 0 (26::costs)
  if g < used then (14,used,[used]) else if e ≠ 0 then (e,used,[0]) else (0,used,layout k i n v)

theorem member (k i n x : Nat) (h : pick k i n x ≠ 0) :
    pick k i n x ∈ candidates k i n x := by
  unfold pick at *
  cases hc : candidates k i n x
  · rw [hc] at h; exact False.elim (h rfl)
  · simp

theorem found (k i n x : Nat) (h : pick k i n x ≠ 0) :
    present n (pick k i n x) = true ∧ eligible k i x (pick k i n x) = true := by
  have m := member k i n x h
  simp only [candidates, List.mem_filter, Bool.and_eq_true] at m
  exact m.2

theorem empty (k i x : Nat) : pick k i 0 x = 0 := by
  apply Classical.byContradiction
  intro h
  have := (found k i 0 x h).1
  simp [present] at this
  omega

theorem exact (k i n x : Nat) (kind : k < 4 ∨ k ≥ 9) (h : pick k i n x ≠ 0) :
    key (pick k i n x) = x := by
  have := (found k i n x h).2
  simp [eligible,show ¬ (5 ≤ k ∧ k ≤ 8) by omega,show k ≠ 4 by omega] at this
  exact this.symm

theorem strict (i n x : Nat) (s : i%2 = 0) (h : pick 4 i n x ≠ 0) :
    number (mode 4 i) (key (pick 4 i n x)) ≠ number (mode 4 i) x := by
  have := (found 4 i n x h).2
  simp [eligible,s] at this
  split at this <;> omega

theorem signedMin : pick 5 2 2 0 = 2 := by decide

theorem signedMax : pick 6 2 2 0 = 1 := by decide

theorem unsignedMin : pick 5 4 2 0 = 1 := by decide

theorem unsignedMax : pick 6 4 2 0 = 2 := by decide

theorem next : pick 4 0 2 42 = 2 ∧ pick 4 1 2 42 = 1 := by decide

theorem previous : pick 4 2 2 170 = 1 ∧ pick 4 3 2 170 = 2 := by decide

theorem noDelete (k n : Nat) (h : removes k) : root k n 0 = 2^n - 1 := by simp [root,h]

theorem survivor (k v : Nat) (h : removes k) (w : v = 1 ∨ v = 2) :
    root k 2 v + v = 3 ∧ root k 2 v ≠ v := by
  rcases w with rfl|rfl <;> simp [root,h]

theorem deleteLast : root 2 1 1 = 0 := by decide

theorem keySlice : reads 5 0 2 42 1 = [100,100,500] := by decide

theorem rebuild : reads 7 0 2 42 1 = [100,100,25,25,100,500,500] := by decide

theorem sameBranch : reads 4 2 2 43 1 = [100,100,25,500] := by decide

theorem call : continuation 9 2 1 = [18,5,18,5] ∧ route 9 2 1 = 2 := by decide

theorem retained : layout 10 0 1 0 = [0,4,0,0,0,4] := by decide

theorem unpaid : run 7 0 2 42 0 375 = (14,376,[376]) := by decide

end Machine.DictRead

#print axioms Machine.DictRead.member
#print axioms Machine.DictRead.found
#print axioms Machine.DictRead.empty
#print axioms Machine.DictRead.exact
#print axioms Machine.DictRead.strict
#print axioms Machine.DictRead.signedMin
#print axioms Machine.DictRead.signedMax
#print axioms Machine.DictRead.unsignedMin
#print axioms Machine.DictRead.unsignedMax
#print axioms Machine.DictRead.next
#print axioms Machine.DictRead.previous
#print axioms Machine.DictRead.noDelete
#print axioms Machine.DictRead.survivor
#print axioms Machine.DictRead.deleteLast
#print axioms Machine.DictRead.keySlice
#print axioms Machine.DictRead.rebuild
#print axioms Machine.DictRead.sameBranch
#print axioms Machine.DictRead.call
#print axioms Machine.DictRead.retained
#print axioms Machine.DictRead.unpaid

namespace Machine.DictWrite

-- Finite map domain. A bit in the result mask asserts key membership.
def has (n x : Nat) : Bool := (x == 42 && n > 0) || (x == 170 && n > 1)

def allow (a : Nat) (hit : Bool) : Bool :=
  if a < 2 then true else if a < 4 then hit else !hit

def contains (n x v : Nat) (put del : Bool) : Bool :=
  if v = x then !del && (put || has n v) else has n v

def mask (n x : Nat) (put del : Bool) :=
  (contains n x 42 put del).toNat + 2 * (contains n x 170 put del).toNat

def nodes (n : Nat) (hit put del : Bool) :=
  if del then (if n = 2 then 1 else 0)
  else if !put then 0 else if n = 2 then 2 else if n = 1 ∧ !hit then 3 else 1

def old (k i : Nat) (hit : Bool) :=
  if k = 12 then (if hit then 2 else 3) else if k%2 = 0 ∨ !hit then 0
  else if k < 6 then 1+i%2 else 1

def flag (a : Nat) (hit : Bool) :=
  if a = 0 then 0 else 1 + (if a < 4 then hit else !hit).toNat

def layout (k i n x : Nat) (del : Bool) : List Nat :=
  let hit := has n x
  let put := !del && allow (k%6) hit
  [mask n x put del,put.toNat,old k i hit,flag (k%6) hit]

def charges (k n x : Nat) (del : Bool) :=
  let hit := has n x
  let put := !del && allow (k%6) hit
  List.replicate n 100 ++ (if del ∧ n = 2 then [100] else []) ++
    List.replicate (nodes n hit put del) 500 ++ [5]

def setup (k t : Nat) : List Nat :=
  if 6 ≤ k ∧ k < 12 ∧ t ≠ 1 then [18,18,18] else []

def fault (t : Nat) := if t = 1 then 2 else if t = 2 ∨ t = 3 then 7 else if t = 4 then 5 else 0

def run (k i n x t g : Nat) : Nat × Nat × List Nat :=
  let e := fault t
  let cs := if e = 0 then charges k n x (t == 5) else [50]
  let used := Page.charge g 0 (setup k t ++ 26::cs)
  if g < used then (14,used,[used]) else if e ≠ 0 then (e,used,[0])
  else (0,used,layout k i n x (t == 5))

theorem set (a : Nat) (h : a < 2) (hit : Bool) : allow a hit = true := by
  simp [allow,h]

theorem replace (a : Nat) (lo : 2 ≤ a) (hi : a < 4) (hit : Bool) : allow a hit = hit := by
  simp [allow,hi,Nat.not_lt.mpr lo]

theorem add (a : Nat) (h : 4 ≤ a) (hit : Bool) : allow a hit = !hit := by
  simp [allow,Nat.not_lt.mpr h,show ¬a < 2 by omega]

theorem untouched (n x v : Nat) (put del : Bool) (h : v ≠ x) :
    contains n x v put del = has n v := by simp [contains,h]

theorem inserted (n x : Nat) : contains n x x true false = true := by simp [contains]

theorem erased (n x : Nat) (put : Bool) : contains n x x put true = false := by simp [contains]

theorem unchanged (n x v : Nat) : contains n x v false false = has n v := by simp [contains]

theorem lower (n x : Nat) (put del : Bool) :
    mask n x put del % 2 = (contains n x 42 put del).toNat := by
  unfold mask
  cases contains n x 42 put del <;> simp <;> omega

theorem upper (n x : Nat) (put del : Bool) :
    mask n x put del / 2 = (contains n x 170 put del).toNat := by
  unfold mask
  cases contains n x 42 put del <;> simp <;> omega

theorem noAllocation (n : Nat) (hit : Bool) : nodes n hit false false = 0 := by simp [nodes]

theorem splitCost (k : Nat) (allowInsert : allow (k%6) false) :
    charges k 1 170 false = [100,500,500,500,5] := by
  simp [charges,has,allowInsert,nodes]

theorem rewriteCost (k x : Nat) (hit : has 2 x) (allowChange : allow (k%6) true) :
    charges k 2 x false = [100,100,500,500,5] := by
  simp [charges,hit,allowChange,nodes]

theorem removalCost (x : Nat) : charges 12 2 x true = [100,100,100,500,5] := by
  simp [charges,nodes]

theorem optional (i : Nat) : old 12 i false = 3 ∧ old 12 i true = 2 := by simp [old]

theorem getBuilder (i : Nat) : old 7 i true = 1 ∧ old 9 i true = 1 ∧ old 11 i true = 1 := by
  simp [old]

theorem addFlag (a : Nat) (h : 4 ≤ a) : flag a true = 1 ∧ flag a false = 2 := by
  simp [flag,Nat.not_lt.mpr h,show a ≠ 0 by omega]

theorem builder (k : Nat) (lo : 6 ≤ k) (hi : k < 12) : setup k 0 = [18,18,18] := by
  simp [setup,lo,hi]

theorem underflow (k i n x : Nat) : run k i n x 1 76 = (2,76,[0]) := by
  simp [run,fault,setup,Page.charge]

theorem exhausted (k i n x : Nat) : run k i n x 1 75 = (14,76,[76]) := by
  simp [run,fault,setup,Page.charge]

theorem optionalRemove (i : Nat) : run 12 i 2 42 5 831 = (0,831,[2,0,2,0]) := by
  simp [run,setup,fault,removalCost,Page.charge,layout,mask,contains,has,old,flag]

end Machine.DictWrite
#print axioms Machine.DictWrite.set
#print axioms Machine.DictWrite.replace
#print axioms Machine.DictWrite.add
#print axioms Machine.DictWrite.untouched
#print axioms Machine.DictWrite.inserted
#print axioms Machine.DictWrite.erased
#print axioms Machine.DictWrite.unchanged
#print axioms Machine.DictWrite.lower
#print axioms Machine.DictWrite.upper
#print axioms Machine.DictWrite.noAllocation
#print axioms Machine.DictWrite.splitCost
#print axioms Machine.DictWrite.rewriteCost
#print axioms Machine.DictWrite.removalCost
#print axioms Machine.DictWrite.optional
#print axioms Machine.DictWrite.getBuilder
#print axioms Machine.DictWrite.addFlag
#print axioms Machine.DictWrite.builder
#print axioms Machine.DictWrite.underflow
#print axioms Machine.DictWrite.exhausted
#print axioms Machine.DictWrite.optionalRemove

namespace Machine.DictPrefix

def bits (x : Nat) : List Nat :=
  [[0,1,0],[1,1,0],[0,1,0,1,1,1],[1,1,0,1,1,1],[0,1],[0,1,1],[1,1,1]][x]?.getD []

def lookup (n : Nat) (s : List Nat) :=
  if n ≥ 1 ∧ s.take 3 = [0,1,0] then 1 else if n ≥ 2 ∧ s.take 3 = [1,1,0] then 2 else 0

def change (k n x : Nat) : Bool :=
  x < 2 && (k == 0 || if k = 2 then x ≥ n else x < n)

def update (k n x : Nat) :=
  let ok := change k n x
  let put := ok && k ≠ 3
  [DictWrite.mask n (if x = 0 then 42 else 170) put (ok && !put),put.toNat,ok.toNat]

def route (k h : Nat) :=
  if k < 6 then (if h = 0 then 0 else 1)
  else if h = 0 then 2 else if k = 7 then 4 else 3

def layout (k n x : Nat) : List Nat :=
  let h := lookup n (bits x)
  if k < 4 then update k n x
  else if k = 8 then [1,8,0]
  else if k ≥ 10 then [(decide (x < n)).toNat,x,(k == 11).toNat]
  else [h,if h = 0 then 0 else 3,route k h]

def error (k t h : Nat) :=
  if t ≥ 4 then 6 else if t = 1 then 2 else if t = 2 then 7 else if t = 3 then 5
  else if h = 0 ∧ (k = 5 ∨ k = 7) then 9 else 0

def base (k : Nat) := if k = 8 ∨ k = 9 then 34 else 26

def modify (k n x : Nat) : List Nat :=
  if !change k n x then []
  else if k = 3 then (if n = 2 then [100,500] else [])
  else if n = 0 then [500] else if n = 2 then [500,500]
  else if x = 0 then [500] else [500,500,500]

def cost (k n x t e : Nat) : List Nat :=
  if t ≠ 0 ∨ k = 8 then []
  else List.replicate n 100 ++
    if k < 4 then modify k n x
    else if k ≥ 10 then (if x < n ∧ (n = 2 ∨ k = 11) then [500] else [])
    else if k < 6 ∨ e ≠ 0 then []
    else if k = 7 then [18,5,18] else [18]

def run (k n x t g : Nat) : Nat × Nat × List Nat :=
  let e := error k t (lookup n (bits x))
  let used := Page.charge g 0 (base k :: (cost k n x t e ++ [if e = 0 then 5 else 50]))
  if g < used then (14,used,[used]) else if e ≠ 0 then (e,used,[0]) else (0,used,layout k n x)

theorem first (n : Nat) (s : List Nat) (h : 1 ≤ n) : lookup n (0::1::0::s) = 1 := by
  simp [lookup,h]

theorem second (n : Nat) (s : List Nat) (h : 2 ≤ n) : lookup n (1::1::0::s) = 2 := by
  simp [lookup,h]

theorem insufficient (n : Nat) (s : List Nat) (h : s.length < 3) : lookup n s = 0 := by
  have u : s.take 3 ≠ [0,1,0] := by
    intro e
    have := congrArg List.length e
    simp at this
    omega
  have v : s.take 3 ≠ [1,1,0] := by
    intro e
    have := congrArg List.length e
    simp at this
    omega
  simp [lookup,u,v]

theorem empty (s : List Nat) : lookup 0 s = 0 := by simp [lookup]

theorem consumed (n : Nat) (s : List Nat) (h : lookup n s ≠ 0) :
    3 ≤ s.length ∧ s.take 3 ++ s.drop 3 = s := by
  exact ⟨Nat.le_of_not_lt (fun e => h (insufficient n s e)),List.take_append_drop _ _⟩

theorem conflict (k n x : Nat) (h : x ≥ 2) : change k n x = false := by
  simp [change,Nat.not_lt.mpr h]

theorem absent (n x : Nat) (h : n ≤ x) : change 1 n x = false ∧ change 3 n x = false := by
  simp [change,Nat.not_lt.mpr h]

theorem present (n x : Nat) (h : x < n) : change 2 n x = false := by
  simp [change,Nat.not_le.mpr h]

theorem split (k : Nat) (h : k = 0 ∨ k = 2) : modify k 1 1 = [500,500,500] := by
  rcases h with rfl | rfl <;> decide

theorem collapse (x : Nat) (h : x < 2) : modify 3 2 x = [100,500] := by simp [modify,change,h]

theorem quiet (n x : Nat) (h : lookup n (bits x) = 0) :
    layout 4 n x = [0,0,0] ∧ error 4 0 0 = 0 := by simp [layout,h,route,error]

theorem miss (k : Nat) (h : k = 5 ∨ k = 7) : error k 0 0 = 9 := by simp [error,h]

theorem jump (n : Nat) (h : 1 ≤ n) : layout 6 n 2 = [1,3,3] := by
  simp [layout,bits,lookup,h,route]

theorem call (n : Nat) (h : 1 ≤ n) : layout 7 n 2 = [1,3,4] := by
  simp [layout,bits,lookup,h,route]

theorem immediate (k : Nat) (h : k = 8 ∨ k = 9) : base k = 34 := by simp [base,h]

theorem missingCode (k n x : Nat) (h : k = 8 ∨ k = 9) :
    run k n x 5 84 = (6,84,[0]) := by simp [run,base,h,error,cost,Page.charge]

theorem exhausted (k n x : Nat) (h : k = 8 ∨ k = 9) :
    run k n x 4 83 = (14,84,[84]) := by simp [run,base,h,error,cost,Page.charge]

theorem push : run 8 1 0 0 39 = (0,39,[1,8,0]) := by decide

theorem switch : run 9 2 3 0 257 = (0,257,[2,3,3]) := by decide

theorem trim : cost 10 1 0 0 0 = [100] ∧ cost 11 1 0 0 0 = [100,500] := by decide

end Machine.DictPrefix
#print axioms Machine.DictPrefix.first
#print axioms Machine.DictPrefix.second
#print axioms Machine.DictPrefix.insufficient
#print axioms Machine.DictPrefix.empty
#print axioms Machine.DictPrefix.consumed
#print axioms Machine.DictPrefix.conflict
#print axioms Machine.DictPrefix.absent
#print axioms Machine.DictPrefix.present
#print axioms Machine.DictPrefix.split
#print axioms Machine.DictPrefix.collapse
#print axioms Machine.DictPrefix.quiet
#print axioms Machine.DictPrefix.miss
#print axioms Machine.DictPrefix.jump
#print axioms Machine.DictPrefix.call
#print axioms Machine.DictPrefix.immediate
#print axioms Machine.DictPrefix.missingCode
#print axioms Machine.DictPrefix.exhausted
#print axioms Machine.DictPrefix.push
#print axioms Machine.DictPrefix.switch
#print axioms Machine.DictPrefix.trim

namespace Machine.Action

-- The mode used by SETLIBCODE and CHANGELIB carries an extra flag at bit 4.
def valid (k m : Nat) : Bool :=
  if k = 0 then m < 256
  else if k ≤ 2 then m < 32
  else if k = 3 then m = 0
  else if k = 6 then m < 256 ∨ (1024 ≤ m ∧ m < 1280)
  else m ≤ 2 ∨ (16 ≤ m ∧ m ≤ 18)

def append (k m : Nat) : Bool := k ≠ 6 || m < 1024

def mode (k m : Nat) :=
  if k = 4 then 2*(m%32)+1 else if k = 5 then 2*(m%32) else m%256

def tag (k : Nat) :=
  if k = 0 ∨ k = 6 then 0x0ec3c86d else if k ≤ 2 then 0x36e6b809
  else if k = 3 then 0xad4de08e else 0x26fa1dd4

def amount (x : Nat) := [0,1,255,256,2^120-1,2^120][x]?.getD 0

def size (x : Nat) := ((amount x).log2 + 8) / 8

def reserveSize (k x : Nat) :=
  if (k = 1 ∨ k = 2) ∧ x ≠ 0 then size x else 0

def fault (k m x t : Nat) :=
  if t = 1 then 2 else if t = 2 then 7 else if !valid k m then 5
  else if t = 3 then 7 else if k = 1 ∨ k = 2 then
    if x = 6 then 5 else if amount x ≥ 2^120 then 8 else 0
  else if k = 5 ∧ x = 3 then 5 else 0

-- Two price tables; the only nonempty body is an eight-bit child.
def fee (k x : Nat) :=
  if k ≠ 6 then 0 else if x = 1 then 23 else
    17 + ((if x = 2 then 8 * 31 + 443 else 0) + 65535) / 65536

def costs (k m x : Nat) : List Nat :=
  let read := if k ≠ 6 then [] else if x = 2 then [100,25,100] else [100,25]
  read ++ (if append k m then [500] else []) ++ [5]

def layout (k m x : Nat) :=
  [(append k m).toNat,mode k m,fee k x,tag k,reserveSize k x]

def run (k m x t g : Nat) : Nat × Nat × List Nat :=
  let e := fault k m x t
  let used := Page.charge g 0 (26 :: if e = 0 then costs k m x else [50])
  if g < used then (14,used,[used]) else if e ≠ 0 then (e,used,[0])
  else (0,used,layout k m x)

theorem library (k m : Nat) (h : k = 4 ∨ k = 5) :
    valid k m = true ↔ m ≤ 2 ∨ (16 ≤ m ∧ m ≤ 18) := by
  rcases h with rfl | rfl <;> simp [valid]

theorem reference (m : Nat) : mode 4 m = mode 5 m + 1 := by simp [mode]

theorem byte (k m : Nat) : mode k m < 256 := by unfold mode; repeat' first | omega | split

theorem forbid (m : Nat) (lo : 256 ≤ m) (hi : m < 1024) : !valid 6 m := by
  simp [valid]; omega

theorem estimate (m : Nat) (h : m < 256) :
    valid 6 (1024+m) ∧ !append 6 (1024+m) ∧ mode 6 (1024+m) = m := by
  simp [valid,append,mode]; omega

theorem send (m : Nat) (h : m < 256) : valid 6 m ∧ append 6 m := by
  simp [valid,append,h]; omega

theorem reserve (m : Nat) : valid 1 m = valid 2 m ∧ (valid 2 m = true ↔ m < 32) := by
  simp [valid]

theorem underflow (k m x : Nat) : fault k m x 1 = 2 := by simp [fault]

theorem badMode (k m x : Nat) (h : valid k m = false) : fault k m x 3 = 5 := by simp [fault,h]

theorem negative (k : Nat) (h : k = 1 ∨ k = 2) : fault k 0 6 0 = 5 := by
  rcases h with rfl | rfl <;> decide

theorem overflow (k : Nat) (h : k = 1 ∨ k = 2) : fault k 0 5 0 = 8 := by
  rcases h with rfl | rfl <;> decide

theorem maximum : fault 1 0 4 0 = 0 ∧ reserveSize 1 4 = 15 := by decide

theorem length : reserveSize 2 0 = 0 ∧ reserveSize 2 2 = 1 ∧ reserveSize 2 3 = 2 := by decide

theorem rounded : fee 6 0 = 17 ∧ fee 6 1 = 23 ∧ fee 6 2 = 18 := by decide

theorem estimateGas : costs 6 1024 2 = [100,25,100,5] := by decide

theorem sendGas : costs 6 0 2 = [100,25,100,500,5] := by decide

theorem matchingTag : tag 0 = tag 6 ∧ tag 1 = tag 2 ∧ tag 4 = tag 5 := by decide

theorem exhausted : run 6 0 2 0 755 = (14,756,[756]) := by decide

theorem sent : run 6 0 2 0 756 = (0,756,[1,0,18,0x0ec3c86d,0]) := by decide

theorem estimated : run 6 1024 2 0 256 = (0,256,[0,0,18,0x0ec3c86d,0]) := by decide

end Machine.Action
#print axioms Machine.Action.library
#print axioms Machine.Action.reference
#print axioms Machine.Action.byte
#print axioms Machine.Action.forbid
#print axioms Machine.Action.estimate
#print axioms Machine.Action.send
#print axioms Machine.Action.reserve
#print axioms Machine.Action.underflow
#print axioms Machine.Action.badMode
#print axioms Machine.Action.negative
#print axioms Machine.Action.overflow
#print axioms Machine.Action.maximum
#print axioms Machine.Action.length
#print axioms Machine.Action.rounded
#print axioms Machine.Action.estimateGas
#print axioms Machine.Action.sendGas
#print axioms Machine.Action.matchingTag
#print axioms Machine.Action.exhausted
#print axioms Machine.Action.sent
#print axioms Machine.Action.estimated

namespace Machine.Child

def base (k : Nat) := if k = 0 then 34 else 26

def reject (m t : Nat) :=
  if t = 4 then 2 else if t = 5 then 7 else if m ≥ 512 then 5 else 0

def limit (m l left : Nat) := if m/8%2 = 1 then min left l else left

def spent (lim t : Nat) := if t = 6 then (if lim < 26 then 26 else 76)
  else if lim < 18 then 18 else 23

def debit (lim actual : Nat) := min actual (lim+1)

def values (m : Nat) := if m%4 = 3 then [10,11,0,7] else [10,11,7]

def slots (m : Nat) := (m/4%2) + 2*(m/32%2) + 4*(m/8%2)

def result (m r t lim actual : Nat) : Nat × List Nat :=
  if lim < actual then (14,[actual])
  else if t = 6 then (13,[0])
  else if m < 256 then (0,values m)
  else if (values m).length < r then (3,[0])
  else (0,(values m).drop ((values m).length-r))

def resume (m r l t g start : Nat) : Nat × Nat × List Nat :=
  let lim := limit m l (g-start)
  let actual := spent lim t
  let used := Page.charge g start [debit lim actual,5]
  let (status,ys) := result m r t lim actual
  if used > g then (14,used,[used]) else (0,used,status::actual::slots m::ys)

def run (k m r l t g : Nat) : Nat × Nat × List Nat :=
  let early := reject m t
  let e := if early ≠ 0 then early else if t = 1 then 2 else if t = 2 then 7 else if t = 3 then 5 else 0
  let prefixCost := if early = 0 then [base k,40] else [base k]
  let used := Page.charge g 0 (prefixCost ++ if e = 0 then [] else [50])
  if g < used then (14,used,[used]) else if e ≠ 0 then (e,used,[0])
  else resume m r l t g used

theorem invalid (m : Nat) (h : 512 ≤ m) : reject m 0 = 5 := by simp [reject,h]

theorem dynamicMissing (m : Nat) : reject m 4 = 2 ∧ reject m 5 = 7 := by simp [reject]

theorem bound (m l gas : Nat) : limit m l gas ≤ gas := by unfold limit; split <;> omega

theorem clip (m l gas : Nat) (h : m/8%2 = 1) : limit m l gas ≤ l := by simp [limit,h]; omega

theorem enough (m l gas : Nat) (h : gas ≤ l) : limit m l gas = gas := by
  unfold limit; split <;> omega

theorem over (lim actual : Nat) (h : lim < actual) : debit lim actual = lim+1 := by
  unfold debit; omega

theorem paid (lim actual : Nat) (h : actual ≤ lim) : debit lim actual = actual := by
  unfold debit; omega

theorem extra (m : Nat) (h : m%4 = 3) : values m = [10,11,0,7] := by simp [values,h]

theorem ordinary (m : Nat) (h : m%4 ≠ 3) : values m = [10,11,7] := by simp [values,h]

theorem full (m r : Nat) (h : m < 256) : result m r 0 23 23 = (0,values m) := by
  simp [result,h]

theorem missing (m r : Nat) (h : 256 ≤ m) (u : (values m).length < r) :
    result m r 0 23 23 = (3,[0]) := by simp [result,Nat.not_lt.mpr h,u]

theorem requested (m r : Nat) (h : 256 ≤ m) (u : r ≤ (values m).length) :
    (result m r 0 23 23).2.length = r := by
  simp [result,Nat.not_lt.mpr h,Nat.not_lt.mpr u]; omega

theorem aborted (m r t lim actual : Nat) (h : lim < actual) :
    result m r t lim actual = (14,[actual]) := by simp [result,h]

theorem thrown (m r : Nat) : result m r 6 76 76 = (13,[0]) := by simp [result]

theorem slotBound (m : Nat) : slots m < 8 := by unfold slots; omega

theorem noGas : run 0 0 1 300 0 74 = (14,75,[75]) := by decide

theorem isolated : run 0 300 1 0 0 600 = (0,80,[14,18,7,18]) := by decide

theorem exception : run 0 300 1 300 6 600 = (0,155,[13,76,7,0]) := by decide

theorem direct : run 0 3 1 300 0 102 = (0,102,[0,23,0,10,11,0,7]) := by decide

theorem dynamic : run 1 3 1 300 0 94 = (0,94,[0,23,0,10,11,0,7]) := by decide

end Machine.Child
#print axioms Machine.Child.invalid
#print axioms Machine.Child.dynamicMissing
#print axioms Machine.Child.bound
#print axioms Machine.Child.clip
#print axioms Machine.Child.enough
#print axioms Machine.Child.over
#print axioms Machine.Child.paid
#print axioms Machine.Child.extra
#print axioms Machine.Child.ordinary
#print axioms Machine.Child.full
#print axioms Machine.Child.missing
#print axioms Machine.Child.requested
#print axioms Machine.Child.aborted
#print axioms Machine.Child.thrown
#print axioms Machine.Child.slotBound
#print axioms Machine.Child.noGas
#print axioms Machine.Child.isolated
#print axioms Machine.Child.exception
#print axioms Machine.Child.direct
#print axioms Machine.Child.dynamic

namespace Machine.Digests

-- Public vectors. The SHA-2 implementation is an external parameter.
def route (k : Nat) :=
  if k ≤ 3 then k else if k = 6 ∨ k = 7 then 5 else if k ≤ 8 then 4 else 6

def error (k x t : Nat) :=
  if t = 1 then 2 else if t = 2 then 7
  else if (k = 2 ∨ k = 3) ∧ x ≥ 4 then 5
  else if (k = 6 ∨ k = 7) ∧ x = 3 then 9 else 0

def setup (k s t : Nat) :=
  if t ≠ 0 then [] else if k = 8 then [18,18]
  else if k = 9 ∧ s/2%2 = 1 then (if s/4%2 = 1 then [18,18,18] else [18,18]) else []

def snake (bytes : Nat) := [100,1+bytes/33]

def costs (k x t e : Nat) :=
  if t ≠ 0 then [] else if k < 4 ∧ e = 0 then [18,1,26]
  else if k = 5 then [500] else if k = 9 then [1,1]
  else if k ≠ 7 then [] else if x = 3 then [100] else if x = 4 then snake 1 ++ snake 2
  else snake ([0,3,127][x]?.getD 0)

def layout (k s : Nat) := [route k,s%2,s/2%2,if s < 8 then 32 else 64]

def run (k s x t g : Nat) : Nat × Nat × List Nat :=
  let e := error k x t
  let used := Page.charge g 0 (setup k s t ++ [if k = 9 then 34 else 26] ++
    costs k x t e ++ [if e = 0 then 5 else 50])
  if g < used then (14,used,[used]) else if e ≠ 0 then (e,used,[0])
  else (0,used,layout k s)

def scale (bound : Int) (sample : Nat) : Int := bound * (sample : Int) / 2^256

theorem zero (sample : Nat) : scale 0 sample = 0 := by simp [scale]

theorem unit (sample : Nat) (h : sample < 2^256) : scale 1 sample = 0 := by
  simp [scale]
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

theorem negative (sample : Nat) (lo : 0 < sample) (hi : sample < 2^256) :
    scale (-1) sample = -1 := by simp [scale]; omega

theorem seed (k x : Nat) (h : k = 2 ∨ k = 3) (hx : x ≥ 4) :
    error k x 0 = 5 := by simp [error,h,hx]

theorem unaligned (k : Nat) (h : k = 6 ∨ k = 7) :
    error k 3 0 = 9 := by simp [error,h]

theorem cellKinds : route 4 = route 5 ∧ route 4 = route 8 := by decide

theorem byteKinds : route 6 = route 7 := by decide

theorem sameWidth (s : Nat) : (layout 9 s)[3]? = some 32 ∨ (layout 9 s)[3]? = some 64 := by
  unfold layout; split <;> simp

theorem reversed (s : Nat) : (layout 9 (2*s+1))[1]? = some 1 := by
  simp [layout]

theorem builder (s : Nat) (h : s/2%2 = 1) :
    (layout 9 s)[2]? = some 1 := by simp [layout,h]

theorem noSetup (k s t : Nat) (h : t ≠ 0) : setup k s t = [] := by simp [setup,h]

theorem chunks : costs 7 4 0 0 = [100,1,100,1] := by decide

theorem maximum : costs 7 2 0 0 = [100,4] := by decide

theorem alignmentFee : run 7 0 3 0 176 = (9,176,[0]) := by decide

theorem exhausted : run 7 0 3 0 175 = (14,176,[176]) := by decide

theorem commit : run 7 0 4 0 233 = (0,233,[5,0,0,32]) := by decide

theorem extend : run 9 15 0 0 95 = (0,95,[6,1,1,64]) := by decide

theorem scaleCost : run 1 0 5 0 76 = (0,76,[1,0,0,32]) := by decide

theorem materialize : run 5 0 1 0 531 = (0,531,[4,0,0,32]) := by decide

theorem finalize : run 8 0 1 0 67 = (0,67,[4,0,0,32]) := by decide

end Machine.Digests
#print axioms Machine.Digests.zero
#print axioms Machine.Digests.unit
#print axioms Machine.Digests.negative
#print axioms Machine.Digests.seed
#print axioms Machine.Digests.unaligned
#print axioms Machine.Digests.cellKinds
#print axioms Machine.Digests.byteKinds
#print axioms Machine.Digests.sameWidth
#print axioms Machine.Digests.reversed
#print axioms Machine.Digests.builder
#print axioms Machine.Digests.noSetup
#print axioms Machine.Digests.chunks
#print axioms Machine.Digests.maximum
#print axioms Machine.Digests.alignmentFee
#print axioms Machine.Digests.exhausted
#print axioms Machine.Digests.commit
#print axioms Machine.Digests.extend
#print axioms Machine.Digests.scaleCost
#print axioms Machine.Digests.materialize
#print axioms Machine.Digests.finalize

namespace Machine.PublicOps

-- Fixture selectors encode public operation outcomes. The proof concerns
-- the VM interface around those outcomes, not the algorithm implementation.
def op (k : Nat) := if k ≥ 13 then k-6 else k

def base (k : Nat) := if k ≥ 13 then 34 else 26

def operand (k t : Nat) :=
  if t = 4 then 2 else if t = 5 then 7 else if k ≥ 6 then 0
  else if t = 2 ∧ k ≠ 2 then 9 else if t = 3 then (if k ≥ 4 then 9 else 5) else 0

def price (k : Nat) :=
  [0,0,1500,1250,3500,3500,600,200,600,600,2000,750,0][op k]?.getD 0

def bad (k t : Nat) : Bool := t == 1 && 6 ≤ op k && op k ≤ 10

def fault (k t : Nat) :=
  if operand k t ≠ 0 then operand k t else if bad k t ∧ k < 13 then 5 else 0

def point (k t : Nat) :=
  if bad k t then 0 else if (op k = 11 ∧ t = 1) ∨ t = 2 then 7
  else [6,0,5,3,4,5,8][op k-6]?.getD 0

def layout (k t : Nat) : List Nat :=
  if k < 6 then [if t ≠ 1 ∧ (k = 2 ∨ k = 3) then k-1 else 0,if t = 1 then 1 else 2]
  else [point k t,if k < 13 then 0 else if bad k t then 1 else 2]

def run (k t g : Nat) : Nat × Nat × List Nat :=
  let e := fault k t
  let extra := if operand k t = 0 then [price k] else []
  let used := Page.charge g 0 (base k :: (extra ++ [if e = 0 then 5 else 50]))
  if g < used then (14,used,[used]) else if e ≠ 0 then (e,used,[0]) else (0,used,layout k t)

theorem quiet (k : Nat) (h : k ≥ 13) : op k = k-6 ∧ base k = 34 := by simp [op,base,h]

theorem samePrice (k : Nat) (l : 7 ≤ k) (h : k ≤ 11) :
    price k = price (k+6) := by
  have a : k < 13 := by omega
  have b : k + 6 ≥ 13 := by omega
  simp [price,op,Nat.not_le.mpr a,b]

theorem missing (k : Nat) : operand k 4 = 2 := by simp [operand]

theorem wrong (k : Nat) : fault k 5 = 7 := by simp [fault,operand]

theorem beforePrice (k : Nat) (h : k < 13) :
    run k 4 76 = (2,76,[0]) := by simp [run,fault,operand,base,Nat.not_le.mpr h,Page.charge]

theorem checksig (k : Nat) (h : k < 6) (v : k ≠ 2) (w : k ≠ 3) :
    layout k 0 = [0,2] ∧ layout k 1 = [0,1] := by simp [layout,h,v,w]

theorem shortSignature (k : Nat) (h : k < 6) (v : k ≠ 2) :
    operand k 2 = 9 := by simp [operand,Nat.not_le.mpr h,v]

theorem shortKey (k : Nat) (h : k = 4 ∨ k = 5) :
    fault k 3 = 9 := by rcases h with rfl | rfl <;> decide

theorem reject (k : Nat) (h : 6 ≤ k) (u : k ≤ 10) :
    fault k 1 = 5 := by
  have lt : k < 13 := by omega
  simp [fault,operand,bad,op,h,u,lt,Nat.not_le.mpr lt]

theorem suppress (k : Nat) (h : 13 ≤ k) (u : k ≤ 16) :
    fault k 1 = 0 ∧ layout k 1 = [0,1] := by
  have a : k ≥ 6 := by omega
  have b : 6 ≤ k-6 := by omega
  have c : k-6 ≤ 10 := by omega
  simp [fault,operand,bad,op,h,a,b,c,layout,point,Nat.not_lt.mpr h,Nat.not_lt.mpr a]

theorem recovery : run 2 0 1531 = run 2 2 1531 ∧ run 2 0 1531 = (0,1531,[1,2]) := by decide

theorem tweak : run 3 0 1281 = (0,1281,[2,2]) := by decide

theorem noPoint : layout 2 1 = [0,1] ∧ layout 3 1 = [0,1] := by decide

theorem checkFee : run 4 1 3531 = (0,3531,[0,1]) := by decide

theorem expensive : run 5 0 3530 = (14,3531,[3531]) := by decide

theorem invalidCost : run 10 1 2076 = (5,2076,[0]) := by decide

theorem quietCost : run 16 1 2039 = (0,2039,[0,1]) := by decide

theorem validation : layout 7 0 = [0,0] ∧ layout 13 0 = [0,2] := by decide

theorem zeroScalar : layout 10 2 = [7,0] ∧ layout 16 2 = [7,2] := by decide

theorem orderValue : run 12 0 31 = (0,31,[8,0]) := by decide

end Machine.PublicOps
#print axioms Machine.PublicOps.quiet
#print axioms Machine.PublicOps.samePrice
#print axioms Machine.PublicOps.missing
#print axioms Machine.PublicOps.wrong
#print axioms Machine.PublicOps.beforePrice
#print axioms Machine.PublicOps.checksig
#print axioms Machine.PublicOps.shortSignature
#print axioms Machine.PublicOps.shortKey
#print axioms Machine.PublicOps.reject
#print axioms Machine.PublicOps.suppress
#print axioms Machine.PublicOps.recovery
#print axioms Machine.PublicOps.tweak
#print axioms Machine.PublicOps.noPoint
#print axioms Machine.PublicOps.checkFee
#print axioms Machine.PublicOps.expensive
#print axioms Machine.PublicOps.invalidCost
#print axioms Machine.PublicOps.quietCost
#print axioms Machine.PublicOps.validation
#print axioms Machine.PublicOps.zeroScalar
#print axioms Machine.PublicOps.orderValue

namespace Machine.PairingOps

-- BLS VM fixtures. Each tag denotes one fixed public result.
def early (k t : Nat) : Bool :=
  if t = 2 then ![6,10,11,15,19,20].contains k
  else t == 3 && [1,2,3,8,17,22].contains k

def batch (k n : Nat) :=
  if k = 1 then 4350*n - 2650 else if k = 8 then 11375 + n*630 + n*8820/4
  else 30388 + n*1280 + n*22840/4

def price (k t : Nat) :=
  if early k t then 0 else if k = 1 ∨ k = 8 ∨ k = 17 then batch k (if t = 1 then 1 else 2)
  else [61000,0,64000,83500,3900,3900,750,5200,0,0,2350,2950,0,
        6100,6100,1550,10550,0,0,7950,4250,0,31800,0][k]?.getD 0

def kind (k t : Nat) :=
  if k = 0 ∨ k = 2 ∨ k = 3 then 1-t else if k = 1 then (if t = 1 then 6 else 7)
  else if k = 22 then t else if k = 23 then 2 else
    let j := (k-4)%9
    let off := if k < 13 then 3 else 6
    if j = 8 then t else if j = 7 then 1 else if j = 6 then (if k < 13 then 9 else 10)
    else off + ((if t = 1 then [0,0,2,2,0,2] else [1,2,2,0,1,2])[j]?.getD 0)

def run (k t g : Nat) : Nat × Nat × List Nat :=
  let e := if t = 2 then 2 else if t = 3 then 7 else 0
  let used := Page.charge g 0 [34,price k t,if e = 0 then 5 else 50]
  if g < used then (14,used,[used]) else if e ≠ 0 then (e,used,[0]) else (0,used,[kind k t,price k t])

theorem aggregate (n : Nat) (h : 1 ≤ n) : batch 1 n + 2650 = 4350*n := by
  simp [batch]; omega

theorem gOne (n : Nat) : batch 8 n = 11375 + 2835*n := by simp [batch]; omega

theorem gTwo (n : Nat) : batch 17 n = 30388 + 6990*n := by simp [batch]; omega

theorem higher (n : Nat) : batch 8 n < batch 17 n := by rw [gOne,gTwo]; omega

theorem verify (t : Nat) (h : t ≤ 1) :
    (kind 0 t = 1 ↔ t = 0) ∧ kind 0 t = kind 2 t ∧ kind 2 t = kind 3 t := by
  simp [kind]; omega

theorem priceSame (k : Nat) (h : k = 0 ∨ k = 2 ∨ k = 3) :
    price k 0 = price k 1 := by rcases h with rfl | rfl | rfl <;> decide

theorem simple : run 0 0 61039 = (0,61039,[1,61000]) := by decide

theorem mismatch : run 0 1 61039 = (0,61039,[0,61000]) := by decide

theorem stackFirst : run 0 2 84 = (2,84,[0]) := by decide

theorem feeFirst : run 0 3 61084 = (7,61084,[0]) := by decide

theorem unary : run 6 2 834 = (2,834,[0]) := by decide

theorem clipped : run 6 2 783 = (14,784,[784]) := by decide

theorem countFirst : run 8 3 84 = (7,84,[0]) ∧ run 17 3 84 = (7,84,[0]) := by decide

theorem single : price 8 1 = 14210 ∧ price 17 1 = 37378 := by decide

theorem double : price 8 0 = 17045 ∧ price 17 0 = 44368 := by decide

theorem gOneOutput : kind 4 0 = kind 8 0 ∧ kind 4 1 = kind 8 1 := by decide

theorem gTwoOutput : kind 13 0 = kind 17 0 ∧ kind 13 1 = kind 17 1 := by decide

theorem compressed : kind 1 0 = kind 13 0 ∧ kind 1 1 = kind 13 1 := by decide

theorem pairing : run 22 1 31839 = (0,31839,[1,31800]) := by decide

theorem orderValue : run 23 0 39 = (0,39,[2,0]) := by decide

end Machine.PairingOps
#print axioms Machine.PairingOps.aggregate
#print axioms Machine.PairingOps.gOne
#print axioms Machine.PairingOps.gTwo
#print axioms Machine.PairingOps.higher
#print axioms Machine.PairingOps.verify
#print axioms Machine.PairingOps.priceSame
#print axioms Machine.PairingOps.simple
#print axioms Machine.PairingOps.mismatch
#print axioms Machine.PairingOps.stackFirst
#print axioms Machine.PairingOps.feeFirst
#print axioms Machine.PairingOps.unary
#print axioms Machine.PairingOps.clipped
#print axioms Machine.PairingOps.countFirst
#print axioms Machine.PairingOps.single
#print axioms Machine.PairingOps.double
#print axioms Machine.PairingOps.gOneOutput
#print axioms Machine.PairingOps.gTwoOutput
#print axioms Machine.PairingOps.compressed
#print axioms Machine.PairingOps.pairing
#print axioms Machine.PairingOps.orderValue

namespace Machine.VMExtensions

-- Body totals for two fixed public examples per instruction, assuming the
-- entire body can be paid. The profile excludes intermediate cell budgets.
def price (k t : Nat) :=
  if t = 2 then 0 else
  if k = 0 ∨ k = 2 then 100 * (31 + if k = 0 ∧ t = 1 then 60 else 2)
  else if k = 1 then 20000 + 15*100 + 897 + 666 + 97*t
  else if k = 3 then 500 + 3*1067 + 24*100
  else if k = 6 then 500 + 3000 + 2*100 else 2800

def admissible (k t g : Nat) : Bool := g < 34 || 34 + price k t ≤ g

def tag (k t : Nat) := if k < 4 then 1-t else 2 + 2*(k-4) + t

def run (k t g : Nat) : Nat × Nat × List Nat :=
  let used := Page.charge g 0 [34,price k t,if t = 2 then 50 else 5]
  if g < used then (14,used,[used]) else if t = 2 then (2,used,[0])
  else (0,used,[tag k t,if k = 4 then 8 else 1])

theorem domain (k t g : Nat) : admissible k t g = true ↔ g < 34 ∨ 34 + price k t ≤ g := by
  simp [admissible]

theorem partialGas (k t g : Nat) (a : 34 ≤ g) (b : g < 34 + price k t) :
    admissible k t g = false := by simp [admissible, Nat.not_lt.mpr a, Nat.not_le.mpr b]

theorem fetched (k t g : Nat) (h : g < 34) : run k t g = (14,34,[34]) := by
  simp [run, Page.charge,h]

theorem missing (k : Nat) : run k 2 84 = (2,84,[0]) := by simp [run,Page.charge,price]

theorem unpaid (k : Nat) : run k 2 83 = (14,84,[84]) := by simp [run,Page.charge,price]

theorem exact (k t : Nat) (h : t < 2) :
    run k t (39 + price k t) = (0,39 + price k t,[tag k t,if k = 4 then 8 else 1]) := by
  simp [run,Page.charge,show t ≠ 2 by omega]
  simp [show ¬39 + price k t < 34 by omega,show 34 + price k t + 5 = 39 + price k t by omega]

theorem tooShort (k t : Nat) (h : t < 2) :
    run k t (38 + price k t) = (14,39 + price k t,[39 + price k t]) := by
  simp [run,Page.charge,show t ≠ 2 by omega]
  simp [show ¬38 + price k t < 34 by omega,show 34 + price k t + 5 = 39 + price k t by omega]

theorem trueTag (k : Nat) (h : k < 4) : tag k 0 = 1 := by simp [tag,h]

theorem falseTag (k : Nat) (h : k < 4) : tag k 1 = 0 := by simp [tag,h]

theorem distinct (k : Nat) (h : 4 ≤ k) : tag k 0 + 1 = tag k 1 := by
  simp [tag,Nat.not_lt.mpr h]

theorem ml : run 0 0 3339 = (0,3339,[1,1]) := by decide

theorem acvp : run 0 1 9139 = (0,9139,[0,1]) := by decide

theorem padded : run 1 0 23102 = (0,23102,[1,1]) := by decide

theorem auth : price 1 1 = price 1 0 + 97 := by decide

theorem suite : run 2 1 3339 = (0,3339,[0,1]) := by decide

theorem lms : run 3 0 6140 = (0,6140,[1,1]) := by decide

theorem leaf : run 3 1 6140 = (0,6140,[0,1]) := by decide

theorem permutation : run 4 0 2839 = (0,2839,[2,8]) := by decide

theorem hash : run 5 1 2839 = (0,2839,[5,1]) := by decide

theorem path : run 6 0 3739 = (0,3739,[6,1]) := by decide

end Machine.VMExtensions
#print axioms Machine.VMExtensions.domain
#print axioms Machine.VMExtensions.partialGas
#print axioms Machine.VMExtensions.fetched
#print axioms Machine.VMExtensions.missing
#print axioms Machine.VMExtensions.unpaid
#print axioms Machine.VMExtensions.exact
#print axioms Machine.VMExtensions.tooShort
#print axioms Machine.VMExtensions.trueTag
#print axioms Machine.VMExtensions.falseTag
#print axioms Machine.VMExtensions.distinct
#print axioms Machine.VMExtensions.ml
#print axioms Machine.VMExtensions.acvp
#print axioms Machine.VMExtensions.padded
#print axioms Machine.VMExtensions.auth
#print axioms Machine.VMExtensions.suite
#print axioms Machine.VMExtensions.lms
#print axioms Machine.VMExtensions.leaf
#print axioms Machine.VMExtensions.permutation
#print axioms Machine.VMExtensions.hash
#print axioms Machine.VMExtensions.path

namespace Machine.Checkpoint

-- A paid event may update the live pair or checkpoint both slots together.
-- Markers 1 and 3 are c4, 2 and 4 are c5. Zero denotes absence of a snapshot.
abbrev Roots := Nat × Nat
abbrev State := Roots × Roots
abbrev Event := Nat × Nat
abbrev Receipt := Nat × Nat × List Nat

def save (tag live saved : Nat) := if tag = 5 then live else saved
def publish (code live saved : Nat) := if code ≤ 1 then live else saved
def resume (jump : Bool) (kind : Nat) : Bool := !jump && decide (kind < 2)
def status (kind : Nat) (resumed fault : Bool) :=
  if kind = 3 ∨ (resumed ∧ fault) then 16 else if kind = 2 then 1 else 0

def advance (s : State) (e : Event) : State :=
  ((if e.2 = 1 ∨ e.2 = 3 then e.2 else s.1.1,
    if e.2 = 2 ∨ e.2 = 4 then e.2 else s.1.2),
   (save e.2 s.1.1 s.2.1,save e.2 s.1.2 s.2.2))

def finish (c n : Nat) (s : State) (stack : List Nat) : Receipt :=
  (c,n,publish c s.1.1 s.2.1 :: publish c s.1.2 s.2.2 :: stack)

def exec (g c : Nat) (stack : List Nat) (n : Nat) (s : State) : List Event → Receipt
  | [] => finish c n s stack
  | e::es => if g < n + e.1 then finish 14 (n+e.1) s [n+e.1]
             else exec g c stack (n+e.1) (advance s e) es

def cost (es : List Event) := (es.map Prod.fst).sum

theorem appendCost (xs ys : List Event) : cost (xs ++ ys) = cost xs + cost ys := by
  simp [cost]

theorem compose (g c : Nat) (stack : List Nat) (xs ys : List Event) (n : Nat) (s : State)
    (ok : n + cost xs ≤ g) :
    exec g c stack n s (xs ++ ys) =
    exec g c stack (n + cost xs) (xs.foldl advance s) ys := by
  induction xs generalizing n s with
  | nil => simp [cost]
  | cons e xs ih =>
    have h : cost (e::xs) = e.1 + cost xs := by simp [cost]
    rw [h] at ok
    rw [List.cons_append,exec,ite_eq_right (by omega),List.foldl_cons,h,← Nat.add_assoc]
    exact ih _ _ (by omega)

theorem funded (g c : Nat) (stack : List Nat) (xs : List Event) (n : Nat) (s : State)
    (ok : n + cost xs ≤ g) :
    exec g c stack n s xs = finish c (n + cost xs) (xs.foldl advance s) stack := by
  simpa [exec] using compose g c stack xs [] n s ok

theorem exhausted (g c : Nat) (stack : List Nat) (xs ys : List Event) (e : Event)
    (n : Nat) (s : State) (ok : n + cost xs ≤ g) (low : g < n + cost xs + e.1) :
    exec g c stack n s (xs ++ e::ys) =
    (14,n + cost xs + e.1,[(xs.foldl advance s).2.1,(xs.foldl advance s).2.2,n + cost xs + e.1]) := by
  rw [compose _ _ _ _ _ _ _ ok,exec,ite_eq_left low]
  rfl

theorem stable (xs : List Event) (s : State) (h : ∀ e ∈ xs, e.2 ≠ 5) :
    (xs.foldl advance s).2 = s.2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.foldl_cons,ih _ h.2]
    simp [advance,save,h.1]

theorem latest (xs ys : List Event) (s : State) (w : Nat) (h : ∀ e ∈ ys, e.2 ≠ 5) :
    ((xs ++ (w,5)::ys).foldl advance s).2 = (xs.foldl advance s).1 := by
  rw [List.foldl_append,List.foldl_cons,stable _ _ h]
  rfl

theorem rollback (xs ys : List Event) (s : State) (w g c : Nat) (stack : List Nat)
    (h : ∀ e ∈ ys, e.2 ≠ 5) (ok : 0 + cost (xs ++ (w,5)::ys) ≤ g) (fail : c > 1) :
    exec g c stack 0 s (xs ++ (w,5)::ys) =
    (c,cost (xs ++ (w,5)::ys),(xs.foldl advance s).1.1 :: (xs.foldl advance s).1.2 :: stack) := by
  rw [funded _ _ _ _ _ _ ok]
  simp only [finish,publish,ite_eq_right (show ¬ c ≤ 1 by omega),latest xs ys s w h,Nat.zero_add]

theorem success (xs : List Event) (s : State) (g c : Nat) (stack : List Nat)
    (ok : 0 + cost xs ≤ g) (done : c ≤ 1) :
    exec g c stack 0 s xs =
    (c,cost xs,(xs.foldl advance s).1.1 :: (xs.foldl advance s).1.2 :: stack) := by
  rw [funded _ _ _ _ _ _ ok]
  simp [finish,publish,done]

def program (mask : Nat) (jump : Bool) (kind : Nat) (tail : Bool) : List Event :=
  [(18,0),(26,1),(18,0),(26,2)] ++ (if mask % 2 = 1 then [(26,5)] else []) ++
  [(18,0),(18,0),(18,0),(Flow.width (if jump then 1 else 0),0),(26,3)] ++
  (if mask ≥ 2 then [(26,5)] else []) ++ [(26,4)] ++
  (if kind = 0 then [(5,0)] else if kind = 3 then [(26,0),(50,0)] else [(Flow.width (kind+1),0)]) ++
  (if resume jump kind then (if tail then [(26,0),(50,0)] else [(18,0),(5,0)]) else [])

def run (mask j kind t g : Nat) : Receipt :=
  let resumed := resume (j == 1) kind
  let c := status kind resumed (t == 1)
  let stack := if c = 16 then [0] else if resumed then [7] else []
  exec g c stack 0 ((0,0),(0,0)) (program mask (j == 1) kind (t == 1))

theorem jumpNeverResumes (k : Nat) : resume true k = false := by rfl
theorem alternate (j t : Bool) : status 2 (resume j 2) t = 1 := by cases j <;> rfl
theorem targetThrow (j t : Bool) : status 3 (resume j 3) t = 16 := by rfl
theorem callerThrow (k : Nat) (h : k < 2) : status k (resume false k) true = 16 := by
  simp [status,resume,h]

theorem charges : ∀ (m k : Fin 4) (j t : Bool),
    cost (program m.val j k.val t) =
      212 + (if m.val % 2 = 1 then 26 else 0) + (if m.val ≥ 2 then 26 else 0) +
      (if k.val = 0 then 5 else if k.val = 3 then 76 else 26) +
      (if resume j k.val then (if t then 76 else 23) else 0) := by decide

theorem bounded (m k : Fin 4) (j t : Bool) :
    cost (program m.val j k.val t) ≤ 366 := by
  rw [charges m k j t]
  unfold resume
  grind

theorem secondShort : run 3 0 0 0 237 = (14, 238, [1, 2, 238]) := by decide
theorem secondExact : run 3 0 0 0 238 = (14, 264, [3, 2, 264]) := by decide
theorem tailShort : run 3 0 0 0 291 = (14, 292, [3, 2, 292]) := by decide
theorem tailExact : run 3 0 0 0 292 = (0, 292, [3, 4, 7]) := by decide
theorem uncommitted : run 0 0 3 1 400 = (16, 288, [0, 0, 0]) := by decide
theorem mixed : run 3 0 1 1 400 = (16, 366, [3, 2, 0]) := by decide

end Machine.Checkpoint
#print axioms Machine.Checkpoint.appendCost
#print axioms Machine.Checkpoint.compose
#print axioms Machine.Checkpoint.funded
#print axioms Machine.Checkpoint.exhausted
#print axioms Machine.Checkpoint.stable
#print axioms Machine.Checkpoint.latest
#print axioms Machine.Checkpoint.rollback
#print axioms Machine.Checkpoint.success
#print axioms Machine.Checkpoint.jumpNeverResumes
#print axioms Machine.Checkpoint.alternate
#print axioms Machine.Checkpoint.targetThrow
#print axioms Machine.Checkpoint.callerThrow
#print axioms Machine.Checkpoint.charges
#print axioms Machine.Checkpoint.bounded
#print axioms Machine.Checkpoint.secondShort
#print axioms Machine.Checkpoint.secondExact
#print axioms Machine.Checkpoint.tailShort
#print axioms Machine.Checkpoint.tailExact
#print axioms Machine.Checkpoint.uncommitted
#print axioms Machine.Checkpoint.mixed

namespace Machine.Nested

-- Each frame is entered before its protected body. On the way out, both
-- the local handler and its successor execute with the previous c2 restored.
abbrev Trace := Nat × List Nat × List Nat
structure Frame where
  level : Nat
  handler : Nat
  tail : Nat

def width (level : Nat) := if level < 3 then 18 else 26
def dispatch (code handler : Nat) :=
  if code = 0 then 0 else if handler = 0 then 1 else 2
def result (code handler tail : Nat) :=
  if code ≠ 0 ∧ handler ≠ 0 then handler else tail
def finish (code : Nat) := if code = 0 then 5 else 50
def fees (code : Nat) := [if code = 0 then 18 else 26, finish code]
def setup (f : Frame) := [width f.level,18,26]

def wrap (t : Trace) (f : Frame) : Trace :=
  let route := dispatch t.1 f.handler
  let stk := if route = 0 then t.2.2 else [0,t.1,2*f.level]
  let code := result t.1 f.handler f.tail
  (code,setup f ++ t.2.1 ++ (if route = 0 then [] else fees f.handler) ++
    (if route = 2 then [] else fees f.tail),if code = 0 then stk ++ [2*f.level+1] else [0])

def chain (t : Trace) (frames : List Frame) := frames.foldl wrap t
def unwind (c : Nat) (frames : List Frame) :=
  frames.foldl (fun n f => result n f.handler f.tail) c

def observe (g : Nat) (t : Trace) : Nat × Nat × List Nat :=
  let gas := Page.charge g 0 t.2.1
  if gas > g then (14,gas,[gas]) else (t.1,gas,t.2.2)

theorem compose (t : Trace) (xs ys : List Frame) :
    chain t (xs ++ ys) = chain (chain t xs) ys := List.foldl_append

theorem exitCode (t : Trace) (xs : List Frame) :
    (chain t xs).1 = unwind t.1 xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons f fs ih => exact ih (wrap t f)

theorem bypass (level h k : Nat) (p xs : List Nat) :
    wrap (0,p,xs) ⟨level,h,k⟩ =
      (k,[width level,18,26] ++ p ++ fees k,if k = 0 then xs ++ [2*level+1] else [0]) := by
  simp [wrap,dispatch,setup,result]

theorem caught (level c k : Nat) (p xs : List Nat) (hc : c ≠ 0) :
    wrap (c,p,xs) ⟨level,0,k⟩ =
      (k,[width level,18,26] ++ p ++ fees 0 ++ fees k,if k = 0 then [0,c,2*level,2*level+1] else [0]) := by
  simp [wrap,dispatch,setup,result,hc]

theorem propagate (level c h k : Nat) (p xs : List Nat) (hc : c ≠ 0) (hh : h ≠ 0) :
    wrap (c,p,xs) ⟨level,h,k⟩ = (h,[width level,18,26] ++ p ++ fees h,[0]) := by
  simp [wrap,dispatch,setup,result,hc,hh]

theorem reset (c : Nat) (p xs ys : List Nat) (f : Frame) (fs : List Frame) (hc : c ≠ 0) :
    chain (c,p,xs) (f::fs) = chain (c,p,ys) (f::fs) := by
  by_cases hz : f.handler = 0 <;> simp [chain,wrap,dispatch,hc,hz]

theorem skipTail (level c h a b : Nat) (p xs : List Nat) (fs : List Frame)
    (hc : c ≠ 0) (hh : h ≠ 0) :
    chain (c,p,xs) (⟨level,h,a⟩::fs) = chain (c,p,xs) (⟨level,h,b⟩::fs) := by
  simp only [chain,List.foldl_cons,propagate _ _ _ _ _ _ hc hh]

theorem rethrow (c : Nat) (xs : List Frame) (f : Frame) (hc : c ≠ 0)
    (all : ∀ q ∈ xs, q.handler ≠ 0) (hf : f.handler ≠ 0) :
    unwind c (xs ++ [f]) = f.handler := by
  induction xs generalizing c with
  | nil => simp [unwind,result,hc,hf]
  | cons q qs ih =>
    simp only [List.forall_mem_cons] at all
    change unwind (result c q.handler q.tail) (qs ++ [f]) = _
    rw [show result c q.handler q.tail = q.handler by simp [result,hc,all.1]]
    exact ih _ all.1 all.2

theorem transparent (c : Nat) (fs : List Frame) (hc : c = 0)
    (all : ∀ q ∈ fs, q.tail = 0) : unwind c fs = 0 := by
  induction fs generalizing c with
  | nil => exact hc
  | cons q qs ih =>
    simp only [List.forall_mem_cons] at all
    exact ih (result c q.handler q.tail) (by simp [result,hc,all.1]) all.2

theorem feeBound (c : Nat) : (fees c).sum ≤ 76 := by
  by_cases h : c = 0 <;> simp [fees,finish,h]

theorem oneFrame (t : Trace) (f : Frame) :
    (wrap t f).2.1.sum ≤ t.2.1.sum + 222 := by
  have a := feeBound f.handler
  have b := feeBound f.tail
  have h : (setup f).sum ≤ 70 := by simp [setup,width]; split <;> omega
  simp only [wrap,List.sum_append]
  split <;> split <;> grind

theorem totalBound (t : Trace) (fs : List Frame) :
    (chain t fs).2.1.sum ≤ t.2.1.sum + 222 * fs.length := by
  induction fs generalizing t with
  | nil => simp [chain]
  | cons f fs ih =>
    have h := oneFrame t f
    have a := ih (wrap t f)
    rw [List.length_cons]
    change (chain (wrap t f) fs).2.1.sum ≤ _
    omega

theorem funded (g n : Nat) (xs ys : List Nat) (ok : n + xs.sum ≤ g) :
    Page.charge g n (xs ++ ys) = Page.charge g (n + xs.sum) ys := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    rw [List.sum_cons] at ok
    rw [List.cons_append,Page.charge,ite_eq_right (by omega),List.sum_cons,← Nat.add_assoc]
    exact ih _ (by omega)

theorem stop (g c e : Nat) (p q s : List Nat) (ok : p.sum ≤ g) (low : g < p.sum + e) :
    observe g (c,p ++ e::q,s) = (14,p.sum + e,[p.sum + e]) := by
  simp only [observe,funded g 0 p _ (by omega),Nat.zero_add,Page.charge,ite_eq_left low]

theorem full (g : Nat) (t : Trace) (ok : t.2.1.sum ≤ g) :
    observe g t = (t.1,t.2.1.sum,t.2.2) := by
  have h := funded g 0 t.2.1 [] (by omega)
  simp [Page.charge] at h
  simp [observe,h,Nat.not_lt.mpr ok]

def marker (mask i : Nat) := if mask.testBit i then 11+i else 0
def frames (depth mask : Nat) :=
  (List.range depth).map fun i => Frame.mk (i+1) (marker mask (2*i+1)) (marker mask (2*i+2))

def trace (depth mask : Nat) :=
  let c := marker mask 0
  chain (c,fees c,if c = 0 then [100,101,1] else [0]) (frames depth mask)

def run (depth mask g : Nat) : Nat × Nat × List Nat :=
  observe g (trace depth mask)

theorem bounded (depth mask : Nat) :
    (trace depth mask).2.1.sum ≤ 76 + 222*depth := by
  apply Nat.le_trans (totalBound _ _)
  simpa [frames] using Nat.add_le_add_left (feeBound (marker mask 0)) (222*depth)

theorem sufficient (depth mask : Nat) (h : depth ≤ 4) :
    run depth mask 1000 = ((trace depth mask).1,(trace depth mask).2.1.sum,(trace depth mask).2.2) := by
  have b := bounded depth mask
  unfold run
  rw [full _ _ (by omega)]

-- The compact driver prints 14 for both raw THROW 14 and out of gas.
-- The exhausted observation always has a strictly excessive charge.
def nativeCode (g code used : Nat) : Int :=
  if code = 14 ∧ g < used then -14 else Int.ofNat code

theorem distinguish (g : Nat) (t : Trace) :
    nativeCode g (observe g t).1 (observe g t).2.1 =
      if Page.charge g 0 t.2.1 > g then -14 else Int.ofNat t.1 := by
  by_cases h : g < Page.charge g 0 t.2.1 <;> simp [observe,nativeCode,h]

theorem recovered : run 2 3 1000 = (0, 322, [0, 12, 4, 5]) := by decide
theorem explicit : run 2 11 352 = (14, 352, [0]) := by decide
theorem short : run 2 11 351 = (14, 352, [352]) := by decide
theorem restored : run 4 255 1000 = (18, 644, [0]) := by decide

end Machine.Nested
#print axioms Machine.Nested.compose
#print axioms Machine.Nested.exitCode
#print axioms Machine.Nested.bypass
#print axioms Machine.Nested.caught
#print axioms Machine.Nested.propagate
#print axioms Machine.Nested.reset
#print axioms Machine.Nested.skipTail
#print axioms Machine.Nested.rethrow
#print axioms Machine.Nested.transparent
#print axioms Machine.Nested.feeBound
#print axioms Machine.Nested.oneFrame
#print axioms Machine.Nested.totalBound
#print axioms Machine.Nested.funded
#print axioms Machine.Nested.stop
#print axioms Machine.Nested.full
#print axioms Machine.Nested.bounded
#print axioms Machine.Nested.sufficient
#print axioms Machine.Nested.distinguish
#print axioms Machine.Nested.recovered
#print axioms Machine.Nested.explicit
#print axioms Machine.Nested.short
#print axioms Machine.Nested.restored

namespace Machine.Credit

-- External-message projection. The purchased limit starts at zero.
-- Initial credit can pay for instructions, but a paid ACCEPT or SETGASLIMIT
-- clears it. COMMIT only saves roots. Budget is the total, not the remainder.
structure State where
  budget : Nat
  credit : Nat
  saved : Nat
  used : Nat

def limit (op prior cap : Nat) :=
  if op = 0 then cap else if op = 1 then prior else min (op-2) cap

def pay (used prior proposed : Nat) : Bool := decide (used ≤ prior ∧ used ≤ proposed)
def left (op credit : Nat) := if op = 1 then credit else 0
def snapshot (op saved : Nat) := if op = 1 then 1 else saved

def allowed (cap : Nat) (s : State) (op : Nat) :=
  pay (s.used+26) s.budget (limit op s.budget cap)

def update (cap : Nat) (s : State) (op : Nat) : State :=
  ⟨limit op s.budget cap,left op s.credit,snapshot op s.saved,s.used+26⟩

def execute (cap : Nat) (s : State) : List Nat → State × Bool
  | [] => (s,true)
  | op::ops =>
    if allowed cap s op then execute cap (update cap s op) ops
    else ({s with used := s.used+26},false)

theorem accept (prior cap : Nat) : limit 0 prior cap = cap := rfl
theorem requested (n prior cap : Nat) : limit (n+2) prior cap = min n cap := by simp [limit]
theorem capped (k g m : Nat) (h : g ≤ m) : limit k g m ≤ m := by
  unfold limit
  grind

theorem paid (k m : Nat) (s : State) :
    allowed m s k = true ↔ s.used+26 ≤ s.budget ∧ s.used+26 ≤ limit k s.budget m := by
  simp [allowed,pay]

theorem setGuard (n m : Nat) (s : State) (h : s.budget ≤ m) :
    allowed m s (n+2) = true ↔ s.used+26 ≤ s.budget ∧ s.used+26 ≤ n := by
  rw [paid,requested]
  omega

theorem acceptance (m : Nat) (s : State) (h : s.budget ≤ m) :
    allowed m s 0 = true ↔ s.used+26 ≤ s.budget := by
  rw [paid,accept]
  omega

theorem commit (m : Nat) (s : State) : update m s 1 = {s with used := s.used+26, saved := 1} := rfl

theorem rejected (k m : Nat) (s : State) (xs : List Nat) (h : allowed m s k = false) :
    execute m s (k::xs) = ({s with used := s.used+26},false) := by simp [execute,h]

theorem rebase (k m : Nat) (s : State) (h : allowed m s k) :
    (update m s k).budget - (update m s k).used + (update m s k).used =
      limit k s.budget m := Nat.sub_add_cancel ((paid k m s).mp h).2

theorem append (xs ys : List Nat) (s : State) (m : Nat) :
    execute m s (xs ++ ys) =
      if (execute m s xs).2 then execute m (execute m s xs).1 ys else execute m s xs := by
  induction xs generalizing s with
  | nil => simp [execute]
  | cons k ks ih =>
    by_cases h : allowed m s k <;> simp [execute,h,ih]

theorem deniedSuffix (xs ys : List Nat) (s : State) (m : Nat) (h : (execute m s xs).2 = false) :
    execute m s (xs ++ ys) = execute m s xs := by simp [append,h]

theorem counted (xs : List Nat) (s : State) (m : Nat) (ok : (execute m s xs).2) :
    (execute m s xs).1.used = s.used + 26*xs.length := by
  induction xs generalizing s with
  | nil => simp [execute]
  | cons k ks ih =>
    by_cases h : allowed m s k
    · simp [execute,h] at ok ⊢
      rw [ih _ ok]
      simp only [update]
      omega
    · simp [execute,h] at ok

theorem preserved (xs : List Nat) (s : State) (m : Nat)
    (cap : s.budget ≤ m) (init : s.used ≤ s.budget) :
    (execute m s xs).1.budget ≤ m ∧
      ((execute m s xs).2 → (execute m s xs).1.used ≤ (execute m s xs).1.budget) := by
  induction xs generalizing s with
  | nil => exact ⟨cap,fun _ => init⟩
  | cons k ks ih =>
    by_cases h : allowed m s k
    · simpa [execute,h] using ih (update m s k) (capped k _ _ cap) ((paid k m s).mp h).2
    · simp [execute,h,cap]

theorem cleared (xs : List Nat) (s : State) (m : Nat) (h : s.credit = 0) :
    (execute m s xs).1.credit = 0 := by
  induction xs generalizing s with
  | nil => exact h
  | cons k ks ih =>
    by_cases ok : allowed m s k
    · simpa [execute,ok] using ih (update m s k) (by simp [update,left,h])
    · simp [execute,ok,h]

theorem creditRule (xs : List Nat) (s : State) (m : Nat) (ok : (execute m s xs).2) :
    (execute m s xs).1.credit = if xs.all (· == 1) then s.credit else 0 := by
  induction xs generalizing s with
  | nil => rfl
  | cons k ks ih =>
    by_cases h : allowed m s k
    · simp [execute,h] at ok ⊢
      rw [ih _ ok]
      by_cases a : k = 1 <;> simp [update,left,a]
    · simp [execute,h] at ok

theorem zeroAfter (k m : Nat) (s : State) (xs : List Nat) (ok : allowed m s k) (h : k ≠ 1) :
    (execute m s (k::xs)).1.credit = 0 := by
  simpa [execute,ok] using cleared xs (update m s k) m (by simp [update,left,h])

abbrev Receipt := Nat × Nat × List Nat

def report (code n saved : Nat) (s : State) (value : Nat) : Receipt :=
  (code,n,[saved,s.credit,s.budget,value])

def run (a b t credit cap : Nat) : Receipt :=
  let (s,ok) := execute cap ⟨credit,credit,0,0⟩ [a,b]
  let n := s.used+26
  let final := n + if t = 1 then 50 else 5
  if !ok then report 14 s.used s.saved s s.used
  else if s.budget < n then report 14 n s.saved s n
  else if s.budget < final then report 14 final s.saved s final
  else if t = 1 then report 16 final s.saved s 0
  else report 0 final 1 s n

theorem notAccepted : run 1 1 0 83 10000 = (0,83,[1,83,83,78]) := by decide
theorem spent : run 1 0 0 51 10000 = (14,52,[1,51,51,52]) := by decide
theorem accepted : run 1 0 0 52 10000 = (0,83,[1,0,10000,78]) := by decide
theorem tooLow : run 1 53 0 128 10000 = (14,52,[1,128,128,52]) := by decide
theorem exact : run 1 54 0 128 10000 = (14,78,[1,0,52,78]) := by decide
theorem acceptedException : run 0 1 1 26 10000 = (16,128,[1,0,10000,0]) := by decide

end Machine.Credit
#print axioms Machine.Credit.accept
#print axioms Machine.Credit.requested
#print axioms Machine.Credit.capped
#print axioms Machine.Credit.paid
#print axioms Machine.Credit.setGuard
#print axioms Machine.Credit.acceptance
#print axioms Machine.Credit.commit
#print axioms Machine.Credit.rejected
#print axioms Machine.Credit.rebase
#print axioms Machine.Credit.append
#print axioms Machine.Credit.deniedSuffix
#print axioms Machine.Credit.counted
#print axioms Machine.Credit.preserved
#print axioms Machine.Credit.cleared
#print axioms Machine.Credit.creditRule
#print axioms Machine.Credit.zeroAfter
#print axioms Machine.Credit.notAccepted
#print axioms Machine.Credit.spent
#print axioms Machine.Credit.accepted
#print axioms Machine.Credit.tooLow
#print axioms Machine.Credit.exact
#print axioms Machine.Credit.acceptedException

namespace Machine.Credit

-- Signed gas fields in the extracted update code. Arithmetic uses Int.
-- limit is the purchased limit, base is the total including credit.
structure Meter where
  credit : Int
  limit : Int
  base : Int
  remaining : Int

def fields (s : State) : Meter :=
  ⟨s.credit,(s.budget : Int)-s.credit,s.budget,(s.budget : Int)-s.used⟩

def used (g : Meter) : Int := g.base-g.remaining
def debit (g : Meter) (n : Int) := {g with remaining := g.remaining-n}

def change (g : Meter) (total : Int) : Meter :=
  ⟨0,total,total,g.remaining+(total-g.base)⟩

def advanceMeter (cap : Int) (g : Meter) (op : Nat) : Meter × Bool :=
  let charged := debit g 26
  if charged.remaining < 0 then (charged,false)
  else if op = 1 then (charged,true)
  else
    let requested := if op = 0 then cap else ((op : Int)-2)
    if requested < used charged then (charged,false)
    else (change charged (min requested cap),true)

def meterRun (cap : Int) (g : Meter) : List Nat → Meter × Bool
  | [] => (g,true)
  | k::ks =>
    let (g',ok) := advanceMeter cap g k
    if ok then meterRun cap g' ks else (g',false)

theorem initialFields (c : Nat) : fields ⟨c,c,0,0⟩ = ⟨c,0,c,c⟩ := by simp [fields]
theorem consumed (s : State) : used (fields s) = s.used := by
  simp only [used,fields]
  omega

theorem charged (s : State) (n : Nat) :
    debit (fields s) n = fields {s with used := s.used+n} := by
  simp [fields,debit]
  omega

theorem conserved (g : Meter) (total : Int) :
    used (change g total) = used g := by
  simp only [used,change]
  omega

theorem debitUsed (g : Meter) (n : Int) :
    used (debit g n) = used g + n := by
  simp only [used,debit]
  omega

theorem updateFields (s : State) (k m : Nat) (h : k ≠ 1) :
    fields (update m s k) =
    change (debit (fields s) 26) (limit k s.budget m) := by
  simp [fields,update,left,h,change,debit]
  omega

theorem meterStep (s : State) (k m : Nat) (cap : s.budget ≤ m) :
    advanceMeter m (fields s) k =
    if allowed m s k then (fields (update m s k),true)
    else (fields {s with used := s.used+26},false) := by
  by_cases h : k = 1
  · subst k
    simp [advanceMeter,allowed,pay,fields,debit,update,left,limit]
    split <;> split <;> simp_all <;> omega
  rw [updateFields s k m h,← charged]
  simp only [advanceMeter,h,ite_false,debitUsed,consumed,paid]
  have r : (debit (fields s) 26).remaining = (s.budget : Int)-s.used-26 := rfl
  rw [r]
  by_cases a : k = 0
  · simp [a,limit]
    grind
  simp [a,h,limit]
  grind

theorem meterTrace (s : State) (xs : List Nat) (m : Nat) (cap : s.budget ≤ m) :
    meterRun m (fields s) xs =
      (fields (execute m s xs).1,(execute m s xs).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons k ks ih =>
    rw [meterRun,meterStep s k m cap]
    by_cases h : allowed m s k
    · simpa [execute,h] using ih (update m s k) (capped k _ _ cap)
    · simp [execute,h]

theorem finalCharge (s : State) (n : Nat) :
    (debit (fields s) n).remaining < 0 ↔ s.budget < s.used+n := by
  simp only [debit,fields]
  omega

theorem controlledRange (s : State) (m k : Nat)
    (cap : s.budget ≤ m) (paidSoFar : s.used ≤ s.budget) (bound : m ≤ 10000) :
    let g := debit (fields s) 26
    let total := (limit k s.budget m : Int)
    (-26) ≤ g.remaining ∧ g.remaining ≤ 10000 ∧
    0 ≤ used g ∧ used g ≤ 10026 ∧
    -10000 ≤ total-g.base ∧ total-g.base ≤ 10000 ∧
    -10026 ≤ (change g total).remaining ∧ (change g total).remaining ≤ 10000 := by
  have h := capped k s.budget m cap
  simp only [used,fields,debit,change]
  omega

theorem creditWithin (s : State) (ops : List Nat) (m : Nat) (h : s.credit ≤ s.budget) :
    (execute m s ops).1.credit ≤ (execute m s ops).1.budget := by
  induction ops generalizing s with
  | nil => exact h
  | cons k ks ih =>
    by_cases ok : allowed m s k
    · have step : (update m s k).credit ≤ (update m s k).budget := by
        by_cases a : k = 1
        · simpa [a,commit] using h
        · simp [update,left,a]
      simpa [execute,ok] using ih _ step
    · simp [execute,ok,h]

theorem terminalRange (s : State) (n : Nat)
    (cap : s.budget ≤ 10000) (credit : s.credit ≤ s.budget)
    (funded : s.used ≤ s.budget) (amount : n ≤ 50) :
    let g := debit (fields s) n
    0 ≤ g.limit ∧ g.limit ≤ 10000 ∧
    -50 ≤ g.remaining ∧ g.remaining ≤ 10000 ∧ 0 ≤ used g ∧ used g ≤ 10050 := by
  simp only [used,fields,debit]
  omega

end Machine.Credit
#print axioms Machine.Credit.initialFields
#print axioms Machine.Credit.consumed
#print axioms Machine.Credit.charged
#print axioms Machine.Credit.conserved
#print axioms Machine.Credit.debitUsed
#print axioms Machine.Credit.updateFields
#print axioms Machine.Credit.meterStep
#print axioms Machine.Credit.meterTrace
#print axioms Machine.Credit.finalCharge
#print axioms Machine.Credit.controlledRange
#print axioms Machine.Credit.creditWithin
#print axioms Machine.Credit.terminalRange

namespace Machine.RepeatPair
open LoopFlow

def route (mode inner : Nat) (brk : Bool) :=
  if inner = 0 ∨ mode = 0 then 0 else if mode = 2 then 3 else if brk then 1 else 2

def delta (mode inner : Nat) :=
  if mode = 0 then inner else if mode = 3 ∧ inner ≠ 0 then 1 else 0

def visits (r n : Nat) := if r < 2 then n else min n 1

def status (r : Nat) (outer : Bool) :=
  if r = 3 then 11 else if r = 2 ∧ !outer then 1 else 0

def width (brk : Bool) := if brk then 26 else 18

def cycle (b : Bool) (k m r : Nat) :=
  [18,18,width b] ++
  (if r = 0 then cycles m [18,5]
   else (if k = 3 then [18] else []) ++ [26] ++ (if r = 3 then [50] else [])) ++
  (if r < 2 then [18,5] else [])

def path (pre body post : List Nat) (n : Nat) :=
  (pre ++ cycles n body) ++ post

def outcome (g code value : Nat) (xs : List Nat) : Nat × Nat × List Nat :=
  let used := Page.charge g 0 xs
  if used > g then (14,used,[used])
  else if code = 11 then (11,used,[0])
  else if code = 1 then (1,used,[100,value])
  else (0,used,[100,value,9])

def evaluate (a b : Bool) (k m n g f : Nat) :=
  let r := if n = 0 then 0 else route k m b
  let code := status r a
  let val := 42 + f * (delta k m + if r < 2 then 1 else 0)
  outcome g code val (path [18,width a] (cycle b k m r) (if code = 0 then [18,5] else []) f)

def run (a b k m n g : Nat) :=
  evaluate (a == 1) (b == 1) k m n g (min (visits (route k m (b == 1)) n) (g/77+1))

theorem repeatAppend (body : List Nat) (x y : Nat) :
    cycles (x+y) body = cycles x body ++ cycles y body := by
  induction x with
  | zero => simp [cycles]
  | succ x ih =>
    simp only [cycles,Nat.succ_add,List.replicate_succ,List.flatten_cons,List.append_assoc] at *
    rw [ih]

theorem cycleBound (b : Bool) (k m r : Nat) :
    77 ≤ (cycle b k m r).sum := by
  simp only [cycle,List.sum_append,List.sum_cons,List.sum_nil,width]
  by_cases h : r = 0
  · subst r; simp [cycleSum]; split <;> omega
  simp [h]
  grind

theorem paidPrefix (pre body post : List Nat) (x y g : Nat)
    (ok : pre.sum + x*body.sum ≤ g) :
    Page.charge g 0 (path pre body post (x+y)) =
      Page.charge g (pre.sum + x*body.sum) (cycles y body ++ post) := by
  unfold path
  rw [repeatAppend,← List.append_assoc, List.append_assoc (pre ++ cycles x body)]
  have h := Nested.funded g 0 (pre ++ cycles x body) (cycles y body ++ post) (by simpa [cycleSum] using ok)
  simpa [cycleSum] using h

theorem unpaidPrefix (xs ys : List Nat) (g n : Nat) (ok : n ≤ g) (low : g < n + xs.sum) :
    Page.charge g n (xs ++ ys) = Page.charge g n xs ∧ g < Page.charge g n xs := by
  induction xs generalizing n with
  | nil => simp at low; omega
  | cons x xs ih =>
    rw [List.sum_cons] at low
    rw [List.cons_append,Page.charge,Page.charge]
    split
    · exact ⟨rfl,by omega⟩
    · exact ih _ (by omega) (by omega)

theorem boundedOutcome (pre body post : List Nat) (g code x y n : Nat)
    (price : 77 ≤ body.sum) (long : g/77+1 ≤ n) :
    outcome g code x (path pre body post (g/77+1)) =
    outcome g code y (path pre body post n) := by
  let f := g/77+1
  have low : g < 0 + (pre ++ cycles f body).sum := by
    have h := Nat.mul_le_mul_left f price
    simp only [List.sum_append,cycleSum]
    unfold f at *
    omega
  have h := unpaidPrefix (pre ++ cycles f body) post g 0 (by omega) low
  have t := unpaidPrefix (pre ++ cycles f body) (cycles (n-f) body ++ post) g 0 (by omega) low
  have eq : path pre body post n =
      (pre ++ cycles f body) ++ (cycles (n-f) body ++ post) := by
    rw [← List.append_assoc,List.append_assoc pre,← repeatAppend,Nat.add_sub_of_le long]
    rfl
  rw [eq]
  change outcome g code x ((pre ++ cycles f body) ++ post) = _
  simp only [outcome,h.1,t.1,ite_eq_left h.2]

theorem exactRun (a b k m n g : Nat) :
    run a b k m n g = evaluate (a == 1) (b == 1) k m n g (visits (route k m (b == 1)) n) := by
  unfold run
  rcases Nat.le_total (visits (route k m (b == 1)) n) (g/77+1) with h|h
  · rw [Nat.min_eq_left h]
  rw [Nat.min_eq_right h]
  apply boundedOutcome _ _ _ _ _ _ _ _ (cycleBound _ _ _ _) h

theorem affordable (g : Nat) (h : g ≤ 4096) : g / 77 + 1 ≤ 54 := by omega

theorem normalCost (b : Bool) (m : Nat) :
    (cycle b 0 m 0).sum = 59 + width b + m*23 := by
  simp [cycle,cycleSum]
  omega

theorem innerBreak (m : Nat) (h : 0 < m) : route 1 m true = 1 := by simp [route,show m ≠ 0 by omega]
theorem innerEscape (m : Nat) (h : 0 < m) : route 1 m false = 2 := by simp [route,show m ≠ 0 by omega]
theorem noBody (k : Nat) (b : Bool) : route k 0 b = 0 ∧ delta k 0 = 0 := by simp [route,delta]
theorem propagate (m : Nat) (b : Bool) (h : 0 < m) : route 2 m b = 3 := by simp [route,show m ≠ 0 by omega]
theorem handled (n : Nat) : visits 1 n = n ∧ status 1 true = 0 := by simp [visits,status]
theorem outerBreak (n : Nat) : visits 2 (n+1) = 1 ∧ status 2 true = 0 := by simp [visits,status]
theorem alternate (n : Nat) : visits 2 (n+1) = 1 ∧ status 2 false = 1 := by simp [visits,status]
theorem thrown (n : Nat) (a : Bool) : visits 3 (n+1) = 1 ∧ status 3 a = 11 := by simp [visits,status]

theorem zeroOuter : run 1 1 2 5 0 4096 = (0, 67, [100, 42, 9]) := by decide
theorem double : run 1 1 3 5 5 4096 = (0, 712, [100, 52, 9]) := by decide
theorem early : run 1 0 3 1 2 4096 = (0, 165, [100, 43, 9]) := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem maximum : run 0 1 0 10 2147483647 4096 = (14, 4103, [4103]) := by decide

end Machine.RepeatPair
#print axioms Machine.RepeatPair.repeatAppend
#print axioms Machine.RepeatPair.cycleBound
#print axioms Machine.RepeatPair.paidPrefix
#print axioms Machine.RepeatPair.unpaidPrefix
#print axioms Machine.RepeatPair.boundedOutcome
#print axioms Machine.RepeatPair.exactRun
#print axioms Machine.RepeatPair.affordable
#print axioms Machine.RepeatPair.normalCost
#print axioms Machine.RepeatPair.innerBreak
#print axioms Machine.RepeatPair.innerEscape
#print axioms Machine.RepeatPair.noBody
#print axioms Machine.RepeatPair.propagate
#print axioms Machine.RepeatPair.handled
#print axioms Machine.RepeatPair.outerBreak
#print axioms Machine.RepeatPair.alternate
#print axioms Machine.RepeatPair.thrown
#print axioms Machine.RepeatPair.zeroOuter
#print axioms Machine.RepeatPair.double
#print axioms Machine.RepeatPair.early
#print axioms Machine.RepeatPair.maximum

namespace Machine.Arithmetic

-- Little-endian mathematical presentation of the byte loops. An exhausted
-- source reads as zero. With full inputs only the accumulator is shortened.
def value : List Int → Int
  | [] => 0
  | a :: s => a + 256 * value s

def legal (s : List Int) := ∀ a ∈ s, 0 ≤ a ∧ a < 256

def row (a : Int) : List Int → List Int → Int → List Int
  | _, [], _ => []
  | b, z :: zs, c =>
    let t := a * b.headD 0 + z + c
    (t % 256) :: row a b.tail zs (t / 256)

-- Keep the first output byte and continue with the shifted accumulator.
-- A fresh source is scanned from its start for each multiplier byte.
def product : List Int → List Int → List Int → List Int
  | [], _, z => z
  | _ :: _, _, [] => []
  | a :: xs, y, z :: zs =>
    let t := a * y.headD 0 + z
    (t % 256) :: product xs y (row a y.tail zs (t / 256))

variable {x y z : List Int} {a b c : Int}

theorem headTail (h : legal x) :
    (0 ≤ x.headD 0 ∧ x.headD 0 < 256) ∧ legal x.tail := by
  cases x <;> simp [legal] at * <;> exact h

theorem digitBound (h : 0 ≤ a ∧ a < 256) (j : 0 ≤ b ∧ b < 256)
    (k : 0 ≤ c ∧ c < 256) (d : Int) (e : 0 ≤ d ∧ d < 256) :
    0 ≤ a*b+c+d ∧ a*b+c+d < 65536 ∧ 0 ≤ (a*b+c+d)/256 ∧ (a*b+c+d)/256 < 256 := by
  have := Int.mul_nonneg h.1 j.1
  have := Int.mul_le_mul_of_nonneg_right (show a ≤ 255 by omega) j.1
  omega

theorem rowLegal (h : 0 ≤ a ∧ a < 256) (j : legal y) (k : legal z)
    (l : 0 ≤ c ∧ c < 256) : legal (row a y z c) := by
  induction z generalizing y c with
  | nil => simp [row,legal]
  | cons d ds ih =>
    obtain ⟨hd,hds⟩ := headTail k
    have := digitBound h (headTail j).1 hd _ l
    rw [row]
    have htail := ih (headTail j).2 hds this.2.2
    simp only [legal,List.mem_cons,forall_eq_or_imp] at htail ⊢
    exact ⟨by omega,htail⟩

theorem splitValue (x : List Int) : value x = x.headD 0 + 256 * value x.tail := by
  cases x <;> simp [value]

theorem rowValue (a c : Int) (y z : List Int) :
    ∃ k : Int, a * value y + value z + c = value (row a y z c) + k * 256^z.length := by
  induction z generalizing y c with
  | nil => exact ⟨a * value y + c,by simp [value,row]⟩
  | cons d ds ih =>
    obtain ⟨k,hk⟩ := ih ((a*y.headD 0+d+c)/256) y.tail
    refine ⟨k,?_⟩
    simp only [row,value,List.length_cons,Int.pow_succ]
    have := Int.emod_add_mul_ediv (a*y.headD 0+d+c) 256
    have := splitValue y
    grind

theorem rowLength (a c : Int) (y z : List Int) :
    (row a y z c).length = z.length := by
  induction z generalizing y c with
  | nil => simp [row]
  | cons _ _ ih => simp [row,ih]

-- The discarded high carry is always a multiple of the modulus.
theorem productValue (x y z : List Int) :
    ∃ k : Int, value x * value y + value z = value (product x y z) + k * 256^z.length := by
  induction x generalizing z with
  | nil => exact ⟨0, by simp [product,value]⟩
  | cons a xs ih =>
    cases z with
    | nil => exact ⟨value (a::xs) * value y, by simp [value,product]⟩
    | cons d ds =>
      let c := (a*y.headD 0+d)/256
      obtain ⟨m,hm⟩ := rowValue a c y.tail ds
      obtain ⟨n,hn⟩ := ih (row a y.tail ds c)
      rw [rowLength] at hn
      refine ⟨m+n,?_⟩
      simp only [value,product,List.length_cons,Int.pow_succ]
      have := Int.emod_add_mul_ediv (a*y.headD 0+d) 256
      have := splitValue y
      grind

theorem productLength (x y z : List Int) : (product x y z).length = z.length := by
  induction x generalizing z with
  | nil => rfl
  | cons _ _ ih => cases z <;> simp [product,ih,rowLength]

theorem productLegal (h : legal x) (j : legal y) (k : legal z) : legal (product x y z) := by
  induction x generalizing z with
  | nil => exact k
  | cons a xs ih =>
    cases z with
    | nil => simp [legal,product]
    | cons d ds =>
      have ha : 0 ≤ a ∧ a < 256 := (headTail h).1
      have hd : 0 ≤ d ∧ d < 256 := (headTail k).1
      have := digitBound ha (headTail j).1 hd 0 (by decide)
      rw [product]
      have htail := ih (headTail h).2 (rowLegal ha (headTail j).2 (headTail k).2
        (c := (a*y.headD 0+d)/256) (by omega))
      simp only [legal,List.mem_cons,forall_eq_or_imp] at htail ⊢
      exact ⟨by omega,htail⟩

theorem range (h : legal x) : 0 ≤ value x ∧ value x < 256^x.length := by
  induction x with
  | nil => simp [value]
  | cons a xs ih =>
    have := ih (headTail h).2
    have ha : 0 ≤ a ∧ a < 256 := (headTail h).1
    rw [value,List.length_cons,Int.pow_succ]
    omega

theorem foldValue (x y : List Int) : value (x ++ y) = value x + 256^x.length * value y := by
  induction x with
  | nil => simp [value]
  | cons _ _ ih =>
    simp only [List.cons_append,value,ih,List.length_cons,Int.pow_succ]
    grind

theorem fill (n : Nat) (a : Int) : 255 * value (List.replicate n a) = (256^n - 1) * a := by
  induction n with
  | zero => simp [value]
  | succ _ ih =>
    rw [List.replicate_succ,value, Int.pow_succ]
    grind

theorem injectiveDigits (h : legal x) (j : legal y) (l : x.length = y.length)
    (e : value x = value y) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a xs ih =>
    cases y with
    | nil => simp at l
    | cons b ys =>
      have ha : 0 ≤ a ∧ a < 256 := (headTail h).1
      have hb : 0 ≤ b ∧ b < 256 := (headTail j).1
      simp only [value] at e
      exact List.cons.injEq .. |>.mpr ⟨by omega,ih (headTail h).2 (headTail j).2
        (Nat.succ.inj l) (by omega)⟩

def uniform (s : List Int) : Prop := (∀ b ∈ s, b = 0) ∨ (∀ b ∈ s, b = 255)

theorem highBytes (h : legal y) :
    uniform y ↔ value y = 0 ∨ value y = 256^y.length - 1 := by
  have aux (a : Int) (ha : a = 0 ∨ a = 255) :
      (∀ b ∈ y, b = a) ↔ value y = value (List.replicate y.length a) := by
    constructor
    · intro hh
      exact congrArg value (List.eq_replicate_of_mem hh)
    · intro hh
      have ok : legal (List.replicate y.length a) := by
        intro u hu
        have := (List.mem_replicate.mp hu).2
        omega
      have eq := injectiveDigits h ok (by simp) hh
      intro u hu
      rw [eq] at hu
      exact (List.mem_replicate.mp hu).2
  rw [uniform,aux 0 (by decide),aux 255 (by decide)]
  have := fill y.length 0
  have := fill y.length 255
  omega

def represents (x : List Int) (n : Int) :=
  legal x ∧ x.length = 65 ∧ value x = n % 256^65

theorem fitsLoop {n : Int} (w : represents x n) (h : -(2^512) ≤ n ∧ n ≤ 2^512) :
    uniform (x.drop 32) ↔ -(2^256) ≤ n ∧ n < 2^256 := by
  obtain ⟨hx,len,val⟩ := w
  have h1 : legal (x.take 32) := fun a ha => hx a (List.mem_of_mem_take ha)
  have h2 : legal (x.drop 32) := fun a ha => hx a (List.mem_of_mem_drop ha)
  have b := range h1
  have split := foldValue (x.take 32) (x.drop 32)
  rw [List.take_append_drop,List.length_take,len] at split
  rw [List.length_take,len] at b
  rw [highBytes h2,List.length_drop,len]
  change 0 ≤ value (x.take 32) ∧ value (x.take 32) < 256^32 at b
  change value x = value (x.take 32) + 256^32 * value (x.drop 32) at split
  change value (x.drop 32) = 0 ∨ value (x.drop 32) = 256^33 - 1 ↔ _
  omega

theorem residue {n t k : Int} (h : legal x) (l : x.length = 65)
    (eq : t = value x + k * 256^65) (e : t % 256^65 = n % 256^65) : represents x n := by
  have b := range h
  rw [l] at b
  rw [eq,Int.add_mul_emod_self_right,Int.emod_eq_of_lt b.1 b.2] at e
  exact ⟨h,l,e⟩

def blank := List.replicate 65 (0 : Int)

theorem blankValue : represents blank 0 := by
  have := fill 65 0
  refine ⟨?_, List.length_replicate, ?_⟩
  · intro i hi
    rw [(List.mem_replicate.mp hi).2]
    decide
  · unfold blank
    omega

theorem addLoop (u : represents x a) (v : represents y b) :
    represents (row 1 x y 0) (a + b) := by
  obtain ⟨k,hk⟩ := rowValue 1 0 x y
  rw [v.2.1] at hk
  refine residue (rowLegal (by decide) u.1 v.1 (by decide))
    (by rw [rowLength,v.2.1]) hk ?_
  rw [Int.one_mul,Int.add_zero,u.2.2,v.2.2,←Int.add_emod]

theorem multiplyLoop (u : represents x a) (v : represents y b) :
    represents (product x y blank) (a * b) := by
  obtain ⟨k,hk⟩ := productValue x y blank
  rw [blankValue.2.1] at hk
  refine residue (productLegal u.1 v.1 blankValue.1)
    (by rw [productLength,blankValue.2.1]) hk ?_
  rw [blankValue.2.2,Int.zero_emod,Int.add_zero,u.2.2,v.2.2,←Int.mul_emod]

def flip (x : List Int) := x.map (fun a => 255-a)

theorem complement (x : List Int) :
    value (flip x) + value x + 1 = 256^x.length := by
  induction x with
  | nil => simp [flip,value]
  | cons a xs ih =>
    simp only [flip,List.map_cons,value,List.length_cons,Int.pow_succ] at *
    omega

-- The zero multiplier contributes zero, leaving 255 - byte + carry.
def minus (x : List Int) := row 0 [] (flip x) 1

theorem negateLoop (u : represents x a) : represents (minus x) (-a) := by
  have ok : legal (flip x) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have := u.1 _ hj
    omega
  have len : (flip x).length = 65 := by simp [flip,u.2.1]
  obtain ⟨k,hk⟩ := rowValue 0 1 [] (flip x)
  rw [len] at hk
  refine residue (rowLegal (by decide) (by simp [legal]) ok (by decide))
    (by rw [minus,rowLength,len]) hk ?_
  have t := complement x
  rw [u.2.1,u.2.2] at t
  omega

def binaryDigits (op : Nat) (x y : List Int) :=
  if op = 8 then product x y blank
  else row 1 (if op = 2 then minus x else x) (if op = 1 then minus y else y) 0

theorem binaryLoop (u : represents x a) (v : represents y b) (op imm : Nat)
    (ok : op ≤ 2 ∨ op = 8) : represents (binaryDigits op x y) (eval op imm a b) := by
  have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 8 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact addLoop u v
  · simpa [binaryDigits,eval,Int.sub_eq_add_neg] using addLoop u (negateLoop v)
  · simpa [binaryDigits,eval,Int.sub_eq_add_neg,Int.add_comm] using addLoop (negateLoop u) v
  · exact multiplyLoop u v

theorem binaryBound (ha : -(2^256) ≤ a ∧ a < 2^256)
    (hb : -(2^256) ≤ b ∧ b < 2^256) (op imm : Nat) (ok : op ≤ 2 ∨ op = 8) :
    -(2^512) ≤ eval op imm a b ∧ eval op imm a b ≤ 2^512 := by
  have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 8 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> simp only [eval] <;> try omega
  by_cases pos : 0 ≤ b
  · have := Int.mul_le_mul_of_nonneg_right ha.1 pos
    have := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt ha.2) pos
    omega
  · have := Int.mul_le_mul_of_nonneg_right ha.1 (Int.neg_nonneg.mpr (Int.le_of_not_le pos))
    have := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt ha.2) (Int.neg_nonneg.mpr (Int.le_of_not_le pos))
    simp only [Int.mul_neg] at *
    omega

theorem extend (s : Int) (h : legal x) (l : x.length = 32) (ok : s = 0 ∨ s = 255) :
    represents (x ++ List.replicate 33 s) (if s = 0 then value x else value x - 2^256) := by
  have b := range h
  rw [l] at b
  refine ⟨?_,by simp [l],?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact h i hi
    · have := (List.mem_replicate.mp hi).2
      omega
  · rw [foldValue,l]
    have := fill 33 s
    split <;> omega

def instant (k : Nat) : List Int := k :: List.replicate 64 (if k ≤ 127 then 0 else 255)

theorem extendImmediate (k : Nat) (hk : k < 256) :
    represents (instant k) (Literal.signed k 128) := by
  refine ⟨?_,by simp [instant],?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · omega
    · have := (List.mem_replicate.mp hi).2
      split at this <;> omega
  · rw [instant,value,Literal.signed]
    have := fill 64 (if k ≤ 127 then 0 else 255)
    split at this <;> split <;> split <;> omega

def digits (op imm : Nat) (x y : List Int) :=
  if op ≤ 2 ∨ op = 8 then binaryDigits op x y
  else
    let k := if op = 3 then 0 else if op = 4 then 1 else if op = 5 then 255 else imm
    if op = 7 then product y (instant k) blank
    else row 1 (if op = 3 then minus y else y) (instant k) 0

theorem digitsValue (u : represents x a) (v : represents y b) (op imm : Nat)
    (ok : op ≤ 8) (byte : imm < 256) :
    represents (digits op imm x y) (eval op imm a b) := by
  by_cases bin : op ≤ 2 ∨ op = 8
  · rw [digits,ite_eq_left bin]
    exact binaryLoop u v op imm bin
  have : op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · simpa [digits,eval,Literal.signed] using addLoop (negateLoop v) (extendImmediate 0 (by decide))
  · exact addLoop v (extendImmediate 1 (by decide))
  · exact addLoop v (extendImmediate 255 (by decide))
  · exact addLoop v (extendImmediate imm byte)
  · exact multiplyLoop v (extendImmediate imm byte)

theorem digitsBound (ha : -(2^256) ≤ a ∧ a < 2^256)
    (hb : -(2^256) ≤ b ∧ b < 2^256) (op imm : Nat) (ok : op ≤ 8) (byte : imm < 256) :
    -(2^512) ≤ eval op imm a b ∧ eval op imm a b ≤ 2^512 := by
  by_cases bin : op ≤ 2 ∨ op = 8
  · exact binaryBound ha hb op imm bin
  have := Literal.signedRange imm 128 byte
  have ord : op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 := by omega
  rcases ord with rfl|rfl|rfl|rfl|rfl <;> simp only [eval] <;> try omega
  exact binaryBound hb (b := Literal.signed imm 128) (by omega) 8 0 (by decide)

def readSigned (x : List Int) := if value x < 2^519 then value x else value x - 2^520

theorem decoded (u : represents x a) (h : -(2^512) ≤ a ∧ a ≤ 2^512) :
    readSigned x = a := by
  rw [readSigned,u.2.2]
  split <;> omega

open scoped Classical in
theorem observed (u : represents x a) (v : represents y b)
    (ha : -(2^256) ≤ a ∧ a < 2^256) (hb : -(2^256) ≤ b ∧ b < 2^256)
    (op imm : Nat) (ok : op ≤ 8) (byte : imm < 256) (quiet : Bool) :
    let out := digits op imm x y
    (if uniform (out.drop 32) then (0,some (readSigned out))
      else (if quiet then 0 else 4,none)) = step op imm 3 3 a b quiet := by
  have w := digitsValue u v op imm ok byte
  have h := digitsBound ha hb op imm ok byte
  dsimp only
  rw [decoded w h]
  simp only [step,result,Literal.push,fitsLoop w h]
  cases quiet <;> simp <;> split <;> rfl

end Machine.Arithmetic

#print axioms Machine.Arithmetic.headTail
#print axioms Machine.Arithmetic.digitBound
#print axioms Machine.Arithmetic.rowLegal
#print axioms Machine.Arithmetic.splitValue
#print axioms Machine.Arithmetic.rowValue
#print axioms Machine.Arithmetic.rowLength
#print axioms Machine.Arithmetic.productValue
#print axioms Machine.Arithmetic.productLength
#print axioms Machine.Arithmetic.productLegal
#print axioms Machine.Arithmetic.range
#print axioms Machine.Arithmetic.foldValue
#print axioms Machine.Arithmetic.fill
#print axioms Machine.Arithmetic.injectiveDigits
#print axioms Machine.Arithmetic.highBytes
#print axioms Machine.Arithmetic.fitsLoop
#print axioms Machine.Arithmetic.residue
#print axioms Machine.Arithmetic.blankValue
#print axioms Machine.Arithmetic.addLoop
#print axioms Machine.Arithmetic.multiplyLoop
#print axioms Machine.Arithmetic.complement
#print axioms Machine.Arithmetic.negateLoop
#print axioms Machine.Arithmetic.binaryLoop
#print axioms Machine.Arithmetic.binaryBound
#print axioms Machine.Arithmetic.extend
#print axioms Machine.Arithmetic.extendImmediate
#print axioms Machine.Arithmetic.digitsValue
#print axioms Machine.Arithmetic.digitsBound
#print axioms Machine.Arithmetic.decoded
#print axioms Machine.Arithmetic.observed

namespace Machine.Comparison
open Arithmetic

-- The low bytes establish a tie-breaker. A later unequal pair overrides it.
def refine (p a b : Int) : Int := if a < b then 0 else if b < a then 2 else p

def compareBytes : Int → List Int → List Int → Int
  | p, a :: x, b :: y => compareBytes (refine p a b) x y
  | p, _, _ => p

variable {x y : List Int} {s t : Int}

theorem refinePair (a b c d p : Int) (ha : 0 ≤ a ∧ a < 256) (hb : 0 ≤ b ∧ b < 256) :
    refine (refine p a b) c d = refine p (a + 256*c) (b + 256*d) := by
  unfold refine
  repeat' split
  all_goals omega

theorem bytes (u : legal x) (v : legal y) (len : x.length = y.length) (p : Int) :
    compareBytes p x y = refine p (value x) (value y) := by
  induction x generalizing p y with
  | nil => cases y <;> simp_all [compareBytes,refine,value]
  | cons a xs ih =>
    cases y with
    | nil => simp at len
    | cons b ys =>
      rw [compareBytes,ih (y := ys) (headTail u).2 (headTail v).2 (Nat.succ.inj len),value,value]
      exact refinePair a b _ _ _ (headTail u).1 (headTail v).1

def number (x : List Int) (s : Int) := if s = 0 then value x else value x - 2^256
def ready (x : List Int) (s : Int) := legal x ∧ x.length = 32 ∧ (s = 0 ∨ s = 255)

theorem available (u : ready x s) : -(2^256) ≤ number x s ∧ number x s < 2^256 := by
  have b := range u.1
  rw [u.2.1] at b
  unfold number
  split <;> omega

def order (x y : List Int) (s t : Int) := refine (compareBytes 1 x y) t s

theorem orderValue (u : ready x s) (v : ready y t) :
    order x y s t = 1 + sign (number x s) (number y t) := by
  rw [order,bytes u.1 v.1 (u.2.1.trans v.2.1.symm)]
  have h := range u.1
  have k := range v.1
  rw [u.2.1] at h
  rw [v.2.1] at k
  rcases u.2.2 with rfl|rfl <;> rcases v.2.2 with rfl|rfl
  all_goals
    simp [number,refine,sign]
    repeat' split
    all_goals omega

def pad (k : Nat) : Int := if k ≤ 127 then 0 else 255
def small (k : Nat) : List Int := k :: List.replicate 31 (pad k)

theorem readySmall (k : Nat) (hk : k < 256) : ready (small k) (pad k) := by
  refine ⟨?_,by simp [small],by unfold pad; split <;> simp⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · omega
  · have := (List.mem_replicate.mp hi).2
    unfold pad at this
    split at this <;> omega

theorem smallValue (k : Nat) : number (small k) (pad k) = Literal.signed k 128 := by
  have := fill 31 (pad k)
  unfold pad at this
  simp only [number,small,pad,value,Literal.signed]
  split at this <;> repeat' split
  all_goals omega

def predicate (k : Nat) (c : Int) : Int :=
  if k = 1 then flag (c = 0) else if k = 2 then flag (c = 1)
  else if k = 3 then flag (c < 2) else if k = 4 then flag (c = 2)
  else if k = 5 then flag (c ≠ 1) else flag (c > 0)

def answer (op : Nat) (c : Int) :=
  if op = 24 ∨ op = 31 then (if c = 0 then -1 else if c = 2 then 1 else 0)
  else predicate (if op = 32 then 2 else if op = 33 then 1 else if op = 34 then 4
    else if op = 35 then 5 else op - 24) c

theorem binary (op k : Nat) (a b : Int) (lo : 25 ≤ op) (hi : op ≤ 31) :
    answer op (1 + sign a b) = eval op k a b := by
  have : op = 25 ∨ op = 26 ∨ op = 27 ∨ op = 28 ∨ op = 29 ∨ op = 30 ∨ op = 31 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [answer,eval,predicate,flag,sign]
    repeat' split
    all_goals omega

def constant (op k : Nat) := if op = 24 then 0 else k

theorem unary (op k : Nat) (a b : Int) (ok : op = 24 ∨ 32 ≤ op ∧ op ≤ 35) :
    answer op (1 + sign b (Literal.signed (constant op k) 128)) = eval op k a b := by
  have : op = 24 ∨ op = 32 ∨ op = 33 ∨ op = 34 ∨ op = 35 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [answer,constant,eval,predicate,flag,sign,show Literal.signed 0 128 = 0 from rfl]
    repeat' split
    all_goals omega

def compareCode (op k : Nat) (x y : List Int) (s t : Int) :=
  let a := constant op k
  answer op (if 25 ≤ op ∧ op ≤ 31 then order x y s t else order y (small a) t (pad a))

theorem observed (u : ready x s) (v : ready y t) (op k : Nat) (byte : k < 256)
    (lo : 24 ≤ op) (hi : op ≤ 35) (q : Bool) :
    step op k 3 3 (number x s) (number y t) q = (0,some (compareCode op k x y s t)) := by
  simp [step,compareCode,show op ≠ 36 by omega]
  split
  · rw [orderValue u v,binary op k _ _ (by omega) (by omega)]
  · have h : constant op k < 256 := by unfold constant; split <;> omega
    rw [orderValue v (readySmall _ h),smallValue,unary op k (number x s) _ (by omega)]

end Machine.Comparison

namespace Machine.Extrema
open Comparison
variable {x y : List Int} {s t : Int}

def first (high : Bool) (c : Int) := if high then decide (c ≠ 0) else decide (c ≤ 1)

theorem choose (u : ready x s) (v : ready y t) :
    (if first false (order x y s t) then (number x s, number y t) else (number y t, number x s)) =
      (min (number x s) (number y t), max (number x s) (number y t)) ∧
    (if first true (order x y s t) then number x s else number y t) =
      max (number x s) (number y t) := by
  rw [orderValue u v]
  generalize number x s = a
  generalize number y t = b
  rcases Int.lt_trichotomy a b with h|rfl|h
  · simp [first,sign,h,Int.min_eq_left (Int.le_of_lt h),Int.max_eq_right (Int.le_of_lt h)]
  · simp [first,sign]
  · simp [first,sign,h,Int.not_lt.mpr (Int.le_of_lt h),Int.min_eq_right (Int.le_of_lt h),Int.max_eq_left (Int.le_of_lt h)]

theorem orderedOutput (u : ready x s) (v : ready y t) (q : Bool) :
    pair 3 3 (number x s) (number y t) q =
      let p := if first false (order x y s t) then (number x s, number y t) else
        (number y t, number x s)
      ((0,some p.1),(0,some p.2)) := by
  rw [both _ _ _ (available u).1 (available u).2 (available v).1 (available v).2]
  rw [(choose u v).1]

end Machine.Extrema

namespace Machine.Bits
open Arithmetic Comparison
variable {x : List Int} {s : Int}

def digit (x : List Int) (i : Nat) := (x[i]?.getD 0).toNat

theorem position (h : legal x) (i j : Nat) (limit : i < x.length) (inside : j < 8) :
    (digit x i).testBit j = (value x).toNat.testBit (8*i+j) := by
  induction x generalizing i with
  | nil => simp at limit
  | cons a xs ih =>
    have ha : 0 ≤ a ∧ a < 256 := (headTail h).1
    have hv := range (headTail h).2
    change 0 ≤ value xs ∧ _ at hv
    have e : (value (a::xs)).toNat = 2^8 * (value xs).toNat + a.toNat := by
      rw [value]
      omega
    rw [e,Nat.testBit_two_pow_mul_add _ (show a.toNat < 2^8 by omega)]
    cases i with
    | zero => simp [digit,inside]
    | succ i =>
      have hi : i < xs.length := by simp at limit; exact limit
      rw [show 8*(i+1)+j = 8*i+j+8 by omega,ite_eq_right (by omega),Nat.add_sub_cancel]
      simpa [digit] using ih (headTail h).2 i hi

def bit (x : List Int) (s : Int) (i : Nat) :=
  (digit x (i/8) ^^^ s.toNat).testBit (i%8)

def magnitude (n : Int) := if n < 0 then (-n-1).toNat else n.toNat

theorem normalized (u : ready x s) (i : Nat) (limit : i < 256) :
    bit x s i = (magnitude (number x s)).testBit i := by
  have h := range u.1
  rw [u.2.1] at h
  rw [bit,Nat.testBit_xor,position u.1 _ _ (by rw [u.2.1];omega) (by omega),Nat.div_add_mod]
  rcases u.2.2 with rfl | rfl
  · simp [magnitude,number,Int.not_lt.mpr h.1]
  · have e : magnitude (number x 255) = 2^256 - ((value x).toNat + 1) := by
      simp [magnitude,number]
      split <;> omega
    rw [e,Nat.testBit_two_pow_sub_succ (by omega)]
    have hi : (i%8) < 8 := by omega
    rw [show (255:Int).toNat = 2^8-1 by decide,Nat.testBit_two_pow_sub_one]
    simp [hi,limit]

def scan (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f n then n+1 else scan f n

theorem upper (f : Nat → Bool) (n : Nat) : scan f n ≤ n := by
  induction n with
  | zero => simp [scan]
  | succ n ih => rw [scan]; split <;> omega

theorem latest (f : Nat → Bool) (n i : Nat) (lo : i < n) (here : f i = true)
    (above : ∀ j, i < j → j < n → f j = false) : scan f n = i+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan]
    by_cases last : i = n
    · subst n; simp [here]
    rw [above n (by omega) (by omega)]
    exact ih (by omega) (fun j hj hi => above j hj (by omega))

theorem emptyScan (f : Nat → Bool) (n : Nat) (none : ∀ i, i < n → f i = false) :
    scan f n = 0 := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,none n (by omega)]
    exact ih fun i hi => none i (by omega)

theorem highest (f : Nat → Bool) (n w : Nat) (fits : n < 2^w)
    (h : ∀ i, i < w → f i = n.testBit i) :
    scan f w = if n = 0 then 0 else n.log2+1 := by
  split
  · subst n; exact emptyScan f w (by intros i hi; simp [h i hi])
  · rename_i nz
    have bound := (Nat.log2_lt nz).mpr fits
    apply latest f w _ bound (by rw [h _ bound,Nat.testBit_log2 nz])
    intro j hj jw
    rw [h j jw]
    exact Nat.testBit_lt_two_pow ((Nat.log2_lt nz).mp hj)

def size (sgn : Bool) (x : List Int) (s : Int) :=
  let w := scan (bit x s) 256
  if sgn ∧ (w ≠ 0 ∨ s ≠ 0) then w+1 else w

theorem signTest (u : ready x s) : s = 0 ↔ 0 ≤ number x s := by
  have h := range u.1
  rw [u.2.1] at h
  unfold number
  split <;> omega

theorem sizeValue (u : ready x s) (sgn : Bool) :
    size sgn x s = width sgn (number x s) := by
  have b := available u
  have h : magnitude (number x s) < 2^256 := by unfold magnitude; split <;> omega
  simp only [size,highest (bit x s) _ _ h (normalized u)]
  by_cases neg : number x s < 0
  · have nz : s ≠ 0 := fun e => Int.not_le.mpr neg ((signTest u).mp e)
    simp [magnitude,neg,nz,width,Int.ne_of_lt neg]
    split <;> simp
  have e := (signTest u).mpr (Int.le_of_not_gt neg)
  by_cases zero : number x s = 0
  · rw [zero]; simp [magnitude,e,width]
  have large : 0 < number x s := by omega
  cases sgn <;> simp [width,magnitude,neg,zero,show ¬number x s ≤ 0 by omega]

theorem sizeBound (sgn : Bool) (x : List Int) (s : Int) : size sgn x s ≤ 257 := by
  have := upper (bit x s) 256
  simp only [size]
  split <;> omega

theorem logWidth (n w : Nat) : (if n = 0 then 0 else n.log2+1) ≤ w ↔ (n : Int) < 2^w := by
  rw [show (2:Int)^w = ((2^w:Nat):Int) from (Int.natCast_pow 2 w).symm,Int.ofNat_lt]
  by_cases zero : n = 0
  · subst n; simp [Nat.pow_pos]
  · rw [ite_eq_right zero,Nat.succ_le_iff,Nat.log2_lt zero]

theorem unsigned (n : Int) (w : Nat) :
    (0 ≤ n ∧ width false n ≤ w) ↔ fits false w n := by
  by_cases h : 0 ≤ n
  · simpa [width,fits,h,Int.not_lt.mpr h,Int.toNat_of_nonneg h] using logWidth n.toNat w
  · simp [fits,h]

theorem signed (n : Int) (w : Nat) : width true n ≤ w ↔ fits true w n := by
  by_cases zero : n = 0
  · subst n
    have : (0:Int) < 2^w := Int.pow_pos (by decide)
    simp [width,fits,this]
    omega
  cases w with
  | zero => simp [width,zero,signedZero]
  | succ w =>
    simp only [width,true_and,ite_eq_left zero,ite_true,
      fits,Int.pow_succ]
    rw [Nat.add_le_add_iff_right,logWidth]
    have : (0:Int) < 2^w := Int.pow_pos (by decide)
    split <;> omega

theorem acceptance (u : ready x s) (sgn : Bool) (w : Nat) :
    ((sgn = true ∨ s = 0) ∧ size sgn x s ≤ w) ↔ fits sgn w (number x s) := by
  rw [sizeValue u,signTest u]
  cases sgn
  · simpa using unsigned (number x s) w
  · simpa using signed (number x s) w

end Machine.Bits

namespace Machine.Bits
open Arithmetic Comparison
variable {x y : List Int} {s t : Int}

def wide (x : List Int) (s : Int) := x ++ List.replicate 33 s
def word (x : List Int) (s : Int) := BitVec.ofInt 520 (number x s)

theorem wideReady (u : ready x s) : represents (wide x s) (number x s) :=
  extend s u.1 u.2.1 u.2.2

theorem wordRead (u : ready x s) : (word x s).toInt = number x s := by
  have h := available u
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

theorem signExtension (u : ready x s) :
    word x s = (BitVec.ofInt 257 (number x s)).signExtend 520 := by
  apply BitVec.eq_of_toInt_eq
  rw [wordRead u,BitVec.toInt_signExtend_of_le (by decide)]
  exact (BitVec.toInt_ofInt_eq_self (by decide) (available u).1 (available u).2).symm

set_option exponentiation.threshold 520 in
theorem wordBit (u : ready x s) (i : Nat) (bound : i < 520) :
    (digit (wide x s) (i/8)).testBit (i%8) = (word x s)[i] := by
  have h := wideReady u
  rw [position h.1 _ _ (by rw [h.2.1];omega) (by omega),Nat.div_add_mod,h.2.2]
  change _ = (word x s).toNat.testBit i
  have hpow : ((2^520:Nat):Int) = 256^65 := by
    rw [Int.natCast_pow,show 520 = 8*65 by decide,Int.pow_mul]
    rfl
  rw [word,BitVec.toNat_ofInt,hpow]

theorem byteBound (u : ready x s) (i : Nat) (bound : i < 520) : digit (wide x s) (i/8) < 256 := by
  have h := wideReady u
  have l : i/8 < (wide x s).length := by rw [h.2.1];omega
  unfold digit
  rw [List.getElem?_eq_getElem l,Option.getD_some]
  have := h.1 _ (List.getElem_mem l)
  omega

def byteOp (op a b : Nat) :=
  if op = 16 then a &&& b else if op = 17 then a ||| b else if op = 18 then a ^^^ b else 255-b

def logicWide (op : Nat) (a b : BitVec 520) :=
  if op = 16 then a &&& b else if op = 17 then a ||| b else if op = 18 then a ^^^ b else ~~~b

theorem byteOpBit (u : ready x s) (v : ready y t) (op i : Nat) (bound : i < 520) :
    (byteOp op (digit (wide x s) (i/8)) (digit (wide y t) (i/8))).testBit (i%8) =
      (logicWide op (word x s) (word y t))[i] := by
  have lo := byteBound v i bound
  have e : 255 - digit (wide y t) (i/8) = 2^8 - (digit (wide y t) (i/8)+1) := by omega
  unfold byteOp logicWide
  split
  · rw [Nat.testBit_and,wordBit u i bound,wordBit v i bound,BitVec.getElem_and]
  split
  · rw [Nat.testBit_or,wordBit u i bound,wordBit v i bound,BitVec.getElem_or]
  split
  · rw [Nat.testBit_xor,wordBit u i bound,wordBit v i bound,BitVec.getElem_xor]
  rw [e,Nat.testBit_two_pow_sub_succ lo,wordBit v i bound,BitVec.getElem_not]
  simp [show i%8 < 8 by omega]

theorem logicRead (u : ready x s) (v : ready y t) (op : Nat) (lo : 16 ≤ op) (hi : op ≤ 19) :
    (logicWide op (word x s) (word y t)).toInt =
      (logic op (.ofInt 257 (number x s)) (.ofInt 257 (number y t))).toInt := by
  rw [signExtension u,signExtension v]
  have : op = 16 ∨ op = 17 ∨ op = 18 ∨ op = 19 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · change ((BitVec.signExtend 520 _ &&& BitVec.signExtend 520 _)).toInt = _
    rw [←BitVec.signExtend_and,BitVec.toInt_signExtend_of_le (by decide : 257 ≤ 520)]
    rfl
  · change ((BitVec.signExtend 520 _ ||| BitVec.signExtend 520 _)).toInt = _
    rw [←BitVec.signExtend_or,BitVec.toInt_signExtend_of_le (by decide : 257 ≤ 520)]
    rfl
  · change ((BitVec.signExtend 520 _ ^^^ BitVec.signExtend 520 _)).toInt = _
    rw [←BitVec.signExtend_xor,BitVec.toInt_signExtend_of_le (by decide : 257 ≤ 520)]
    rfl
  · change (~~~(BitVec.signExtend 520 _)).toInt = _
    rw [←BitVec.signExtend_not (by decide : 0 < 257),BitVec.toInt_signExtend_of_le (by decide : 257 ≤ 520)]
    rfl

end Machine.Bits

namespace Machine.Shift
open Bits Comparison
variable {x : List Int} {s a : Int}

theorem widening (a : Int) (w n : Nat) :
    Bits.width true (a * 2^n) ≤ w+n ↔ Bits.width true a ≤ w := by
  have pos : (0:Int) < 2^n := Int.pow_pos (by decide)
  rw [signed,signed]
  simp only [Bits.fits,ite_true,Int.pow_add,←Int.mul_assoc,←Int.neg_mul,
    Int.mul_le_mul_right pos,Int.mul_lt_mul_right pos]

theorem nonzeroWidth (h : a ≠ 0) (n : Nat) :
    Bits.width true (a * 2^n) = Bits.width true a + n := by
  have yes := (widening a (Bits.width true a) n).mpr (Nat.le_refl _)
  have pos : ¬ Bits.width true a ≤ 0 := by rw [signed,signedZero];exact h
  have no := mt (widening a (Bits.width true a - 1) n).mp (by omega)
  omega

def allowed (x : List Int) (s : Int) (n : Nat) :=
  let w := size true x s
  if w = 0 then n < 260 else w + n ≤ 257

theorem signedRange (a : Int) : Bits.width true a ≤ 257 ↔ -(2^256) ≤ a ∧ a < 2^256 := by
  rw [signed]
  simp only [Bits.fits,ite_true]
  omega

theorem shiftGuard (u : ready x s) (n : Nat) :
    allowed x s n ↔
      (number x s = 0 → n < 260) ∧ -(2^256) ≤ number x s * 2^n ∧ number x s * 2^n < 2^256 := by
  simp only [allowed,sizeValue u,←signedRange]
  have h : Bits.width true (number x s) = 0 ↔ number x s = 0 := by
    rw [←Nat.le_zero,signed,signedZero]
  by_cases zero : number x s = 0
  · simp [zero,Bits.width]
  rw [ite_eq_right (mt h.mp zero),nonzeroWidth zero]
  simp [zero]

def sourceBit (x : List Int) (s : Int) (j : Nat) :=
  (if j ≥ 520 then s.toNat else digit (wide x s) (j/8)).testBit (j%8)

theorem past (u : ready x s) (j : Nat) (far : 520 ≤ j) :
    sourceBit x s j = (word x s).msb := by
  rw [sourceBit,ite_eq_left far,BitVec.msb_eq_toInt,wordRead u]
  have h : number x s < 0 ↔ s ≠ 0 := by rw [ne_eq,signTest u,Int.not_le]
  rw [show decide (number x s < 0) = decide (s ≠ 0) from decide_eq_decide.mpr h]
  rcases u.2.2 with e|e
  · simp [e]
  · rw [e,show (255:Int).toNat = 2^8-1 by decide,Nat.testBit_two_pow_sub_one]
    simp [show j%8 < 8 by omega]

theorem rightBit (u : ready x s) (i n : Nat) (hi : i < 520) :
    sourceBit x s (i+n) = ((word x s).sshiftRight n)[i] := by
  rw [Nat.add_comm,BitVec.getElem_sshiftRight]
  split
  · rw [sourceBit,ite_eq_right (by omega),wordBit u _ (by omega)]
  · exact past u _ (by omega)

theorem leftBit (u : ready x s) (i n : Nat) (hi : i < 520) :
    (if i < n then false else sourceBit x s (i-n)) = (word x s <<< n)[i] := by
  rw [BitVec.getElem_shiftLeft]
  split
  · simp [*]
  · rw [sourceBit,ite_eq_right (by omega),wordBit u _ (by omega)]
    simp [*]

theorem rightRead (u : ready x s) (n : Nat) :
    ((word x s).sshiftRight n).toInt = number x s / 2^n := by
  rw [BitVec.toInt_sshiftRight,wordRead u,Int.shiftRight_eq_div_pow,Int.natCast_pow]
  rfl

theorem rightRange (u : ready x s) (n : Nat) :
    -(2^256) ≤ number x s / 2^n ∧ number x s / 2^n < 2^256 := by
  have p : (0:Int) < 2^n := Int.pow_pos (by decide)
  rw [Int.le_ediv_iff_mul_le p,Int.ediv_lt_iff_lt_mul p]
  have := available u
  rw [Int.neg_mul]
  omega

theorem powerBit (n : Nat) : BitVec.ofInt 520 (2^n) = BitVec.twoPow 520 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt,BitVec.toNat_twoPow,
      show (2:Int)^n = ((2^n:Nat):Int) from (Int.natCast_pow 2 n).symm,
      ←Int.natCast_emod,Int.toNat_natCast]

theorem leftRead (u : ready x s) (n : Nat) (ok : allowed x s n) :
    (word x s <<< n).toInt = number x s * 2^n := by
  have b := (shiftGuard u n).mp ok
  rw [word,BitVec.shiftLeft_eq_mul_twoPow,←powerBit,←BitVec.ofInt_mul]
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

end Machine.Shift

namespace Machine.Bits
open Arithmetic Comparison
variable {x : List Int} {a b s : Int}

theorem zeroBytes (u : legal x) : (∀ d ∈ x, d = 0) ↔ value x = 0 := by
  induction x with
  | nil => simp [value]
  | cons a xs ih =>
    have ha : 0 ≤ a ∧ a < 256 := (headTail u).1
    have hx : legal xs := (headTail u).2
    have := range hx
    simp [value,ih hx]
    omega

-- The stack distance is accepted only when every more significant
-- byte, including the sign byte, vanishes and byte one uses two bits.
def short (b : Int) (x : List Int) (s : Int) :=
  b ≤ 3 ∧ (∀ d ∈ x, d = 0) ∧ s = 0

theorem dynamicRange (u : ready (a::b::x) s) :
    short b x s ↔ 0 ≤ number (a::b::x) s ∧ number (a::b::x) s ≤ 1023 := by
  have ha : 0 ≤ a ∧ a < 256 := (headTail u.1).1
  have hb : 0 ≤ b ∧ b < 256 := (headTail (headTail u.1).2).1
  have hx : legal x := (headTail (headTail u.1).2).2
  have := range hx
  rw [short,zeroBytes hx,←signTest u]
  by_cases zero : s = 0
  · simp [zero,number,value]
    omega
  · simp [zero]

theorem dynamicValue (u : ready (a::b::x) s) (ok : short b x s) :
    number (a::b::x) s = a + 256*b := by
  have hx : legal x := (headTail (headTail u.1).2).2
  simp [number,ok.2.2,value,(zeroBytes hx).mp ok.2.1]

end Machine.Bits

namespace Machine.Extrema
open Comparison Arithmetic
variable {x : List Int} {s : Int}

def absolute (x : List Int) (s : Int) := if s ≠ 0 then minus (Bits.wide x s) else Bits.wide x s

theorem absoluteValue (u : ready x s) :
    represents (absolute x s) (number x s).natAbs := by
  have w := Bits.wideReady u
  have := Bits.signTest u
  rw [absolute]
  split
  · rw [show ((number x s).natAbs:Int) = -number x s by omega]
    exact negateLoop w
  · rw [show ((number x s).natAbs:Int) = number x s by omega]
    exact w

theorem absoluteFlag (u : ready x s) :
    (absolute x s)[32]? = some 0 ↔ -(2^256) < number x s := by
  have b := available u
  obtain ⟨valid,len,v⟩ := absoluteValue u
  let bs := absolute x s
  have low : legal (bs.take 32) := fun a h => valid a (List.mem_of_mem_take h)
  have high : legal (bs.drop 32) := fun a h => valid a (List.mem_of_mem_drop h)
  have lo := range low
  have hi := range high
  have eq := foldValue (bs.take 32) (bs.drop 32)
  have l : (bs.take 32).length = 32 := by simp [bs,len]
  rw [l] at lo
  rw [l,List.take_append_drop] at eq
  change value bs = _ at v
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at v
  change bs[32]? = some 0 ↔ _
  rw [←List.head?_drop]
  cases e : bs.drop 32 with
  | nil =>
    have length : (bs.drop 32).length = 33 := by simp [bs,len]
    simp [e] at length
  | cons a xs =>
    rw [e] at high eq
    have ha : 0 ≤ a ∧ a < 256 := (headTail high).1
    have hxs : legal xs := (headTail high).2
    have := range hxs
    rw [value] at eq
    simp
    omega

theorem absoluteRead (u : ready x s) : readSigned (absolute x s) = (number x s).natAbs := by
  have := available u
  exact decoded (absoluteValue u) (by omega)

end Machine.Extrema

#print axioms Machine.Comparison.refinePair
#print axioms Machine.Comparison.bytes
#print axioms Machine.Comparison.available
#print axioms Machine.Comparison.orderValue
#print axioms Machine.Comparison.readySmall
#print axioms Machine.Comparison.smallValue
#print axioms Machine.Comparison.binary
#print axioms Machine.Comparison.unary
#print axioms Machine.Comparison.observed
#print axioms Machine.Bits.position
#print axioms Machine.Bits.normalized
#print axioms Machine.Bits.upper
#print axioms Machine.Bits.latest
#print axioms Machine.Bits.emptyScan
#print axioms Machine.Bits.highest
#print axioms Machine.Bits.signTest
#print axioms Machine.Bits.sizeValue
#print axioms Machine.Bits.sizeBound
#print axioms Machine.Bits.logWidth
#print axioms Machine.Bits.unsigned
#print axioms Machine.Bits.signed
#print axioms Machine.Bits.acceptance
#print axioms Machine.Bits.wideReady
#print axioms Machine.Bits.wordRead
#print axioms Machine.Bits.signExtension
#print axioms Machine.Bits.wordBit
#print axioms Machine.Bits.byteBound
#print axioms Machine.Bits.byteOpBit
#print axioms Machine.Bits.logicRead
#print axioms Machine.Bits.zeroBytes
#print axioms Machine.Bits.dynamicRange
#print axioms Machine.Bits.dynamicValue
#print axioms Machine.Extrema.choose
#print axioms Machine.Extrema.orderedOutput
#print axioms Machine.Extrema.absoluteValue
#print axioms Machine.Extrema.absoluteFlag
#print axioms Machine.Extrema.absoluteRead
#print axioms Machine.Shift.widening
#print axioms Machine.Shift.nonzeroWidth
#print axioms Machine.Shift.signedRange
#print axioms Machine.Shift.shiftGuard
#print axioms Machine.Shift.past
#print axioms Machine.Shift.rightBit
#print axioms Machine.Shift.leftBit
#print axioms Machine.Shift.rightRead
#print axioms Machine.Shift.rightRange
#print axioms Machine.Shift.powerBit
#print axioms Machine.Shift.leftRead

namespace Machine.Division

-- Consume k bits, starting at bit j+k-1 and ending at j. The quotient
-- prefix is a natural number, so appending each chosen bit is exact.
def appendBit (d : Nat) (p : Nat × Nat) (b : Nat) :=
  let r := 2*p.2 + b
  if r < d then (2*p.1,r) else (2*p.1+1,r-d)

def consume (n d : Nat) : Nat → Nat → Nat × Nat
  | _, 0 => (0,0)
  | j, k+1 => appendBit d (consume n d (j+1) k) (if n.testBit j then 1 else 0)

variable {n d b j k : Nat}

theorem digitStep (pos : 0 < d) (bit : b < 2) (n : Nat) :
    appendBit d (n/d,n%d) b = ((2*n+b)/d,(2*n+b)%d) := by
  have h := Nat.div_add_mod n d
  have t := Nat.mod_lt n pos
  simp only [appendBit]
  split
  · symm
    rw [Prod.mk.injEq,Nat.div_mod_unique pos,Nat.mul_left_comm d 2]
    omega
  · symm
    rw [Prod.mk.injEq,Nat.div_mod_unique pos,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm d 2]
    omega

theorem bitValue (n j : Nat) : (if n.testBit j then 1 else 0) = n/2^j%2 := by
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  split <;> omega

theorem highPart (pos : 0 < d) (bound : n < 2^(j+k)) :
    consume n d j k = ((n/2^j)/d,(n/2^j)%d) := by
  induction k generalizing j with
  | zero =>
    rw [consume,Nat.div_eq_of_lt (show n < 2^j by exact bound),Nat.zero_div,Nat.zero_mod]
  | succ k ih =>
    rw [consume,ih (j := j+1) (by rwa [show j+1+k = j+(k+1) by omega]),
      bitValue,digitStep pos (Nat.mod_lt _ (by decide)),Nat.pow_succ,←Nat.div_div_eq_div_mul]
    rw [Nat.div_add_mod]

set_option exponentiation.threshold 520 in
theorem quotient (pos : 0 < d) (bound : n < 2^520) :
    consume n d 0 520 = (n/d,n%d) := by
  simpa only [Nat.pow_zero,Nat.div_one] using highPart (n := n) (j := 0) (k := 520) pos bound

theorem remainderBound (pos : 0 < d) (fits : d ≤ 2^256) (bound : n < 2^(j+k))
    (bit : b < 2) : 2*(consume n d j k).2 + b < 2^257 := by
  rw [highPart pos bound]
  have := Nat.mod_lt (n/2^j) pos
  simp only
  omega

-- Signs are applied after rounding the magnitude. Negative ties stay
-- at the truncated quotient, positive ties increment it.
def restore (neg : Bool) (a : Int) := if neg then -a else a

def increase (m : Nat) (neg : Bool) (r d : Int) : Bool :=
  if r = 0 then false else if m = 0 then neg else
  if m = 1 then decide (2*r > d ∨ (2*r = d ∧ neg = false)) else !neg

def adjust (m : Nat) (neg : Bool) (q r d : Int) :=
  if increase m neg r d then (restore neg (q+1),r-d) else (restore neg q,r)

variable {x y q r : Int} {m : Nat}

theorem positiveCase (mode : m ≤ 2) (pos : 0 < y)
    (eq : x / y = q) (rem : x % y = r) :
    adjust m false q r y = positive m x y := by
  have lo := Int.emod_nonneg x (show y ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos x pos
  have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases this with rfl|rfl|rfl
  all_goals
    simp [adjust,increase,restore,positive,eq,rem]
    repeat' split
    all_goals try rfl
    all_goals omega

theorem negFloor (pos : 0 < y) (eq : x / y = q) (rem : x % y = r) :
    (-x) / y = (if r = 0 then -q else -q-1) ∧
      (-x) % y = (if r = 0 then 0 else y-r) := by
  have h := (Int.ediv_emod_unique pos).mp ⟨eq,rem⟩
  rw [Int.ediv_emod_unique pos]
  split <;> simp only [Int.mul_sub,Int.mul_one,Int.mul_neg] <;> omega

theorem negativeCase (mode : m ≤ 2) (pos : 0 < y)
    (eq : x / y = q) (rem : x % y = r) :
    let p := adjust m true q r y
    (p.1,-p.2) = positive m (-x) y := by
  have h := (Int.ediv_emod_unique pos).mp ⟨eq,rem⟩
  obtain ⟨a,b⟩ := negFloor pos eq rem
  have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases this with rfl|rfl|rfl
  all_goals
    simp [adjust,increase,restore,positive,a,b]
    repeat' split
    all_goals simp only [Prod.mk.injEq,true_and]
    all_goals try rfl
    all_goals omega

def route (m : Nat) (nx ny : Bool) (q r d : Int) :=
  let p := adjust m (nx ^^ ny) q r d
  (p.1,restore nx p.2)

theorem rounding (mode : m ≤ 2) (pos : 0 < y) (nx ny : Bool)
    (eq : x / y = q) (rem : x % y = r) :
    route m nx ny q r y = signed m (restore nx x) (restore ny y) := by
  have p := positiveCase mode pos eq rem
  have z := negativeCase mode pos eq rem
  cases nx <;> cases ny
  · simpa [route,restore,signed,show ¬y < 0 by omega] using p
  · have t := congrArg (fun a : Int × Int => (a.1,-a.2)) z
    simpa [route,restore,signed,pos] using t
  · simpa [route,restore,signed,show ¬y < 0 by omega] using z
  · have t := congrArg (fun a : Int × Int => (a.1,-a.2)) p
    simpa [route,restore,signed,pos] using t

def long (m : Nat) (nx ny : Bool) (n d : Nat) :=
  let p := consume n d 0 520
  route m nx ny p.1 p.2 d

theorem result (mode : m ≤ 2) (pos : 0 < d) (bound : n < 2^520) (nx ny : Bool) :
    long m nx ny n d = signed m (restore nx n) (restore ny d) := by
  simp only [long,quotient pos bound]
  apply rounding mode (by omega)
  · exact (Int.natCast_ediv _ _).symm
  · exact (Int.natCast_emod _ _).symm

end Machine.Division

namespace Machine.Division
open Arithmetic

-- The subtraction loop carries a borrow of zero or one. The bit passed
-- out of the last digit represents a whole discarded word.
def subtract : List Int → List Int → Int → List Int
  | a::xs, b::ys, c =>
      let v := a + 256 - b - c
      (v % 256) :: subtract xs ys (if v < 256 then 1 else 0)
  | _, _, _ => []

variable {xs ys zs : List Int} {c a b z : Int}

theorem borrowBound (a b c : Int) (ha : 0 ≤ a ∧ a < 256) (hb : 0 ≤ b ∧ b < 256)
    (hc : 0 ≤ c ∧ c ≤ 1) :
    let v := a + 256 - b - c
    0 ≤ v ∧ v < 512 ∧ a - b - c = v%256 - 256*(if v < 256 then 1 else 0) := by
  dsimp only
  split <;> omega

theorem subBytes (u : legal xs) (v : legal ys) (len : xs.length = ys.length)
    (hc : 0 ≤ c ∧ c ≤ 1) :
    legal (subtract xs ys c) ∧ (subtract xs ys c).length = xs.length ∧
    ∃ k : Int, value xs - value ys - c = value (subtract xs ys c) + k * 256^xs.length := by
  induction xs generalizing ys c with
  | nil =>
    refine ⟨by simp [subtract,legal],by simp [subtract],⟨-value ys-c,?_⟩⟩
    simp [value,subtract]
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      let t := a+256-b-c
      let borrow : Int := if t < 256 then 1 else 0
      have h := (borrowBound a b c (headTail u).1 (headTail v).1 hc).2.2
      change a-b-c = t%256 - 256*borrow at h
      obtain ⟨l,r,k,e⟩ := ih (ys := ys) (c := borrow) (headTail u).2 (headTail v).2
        (Nat.succ.inj len) (by unfold borrow;split <;> omega)
      change legal (t%256 :: subtract xs ys borrow) ∧ _
      refine ⟨?_,?_,⟨k,?_⟩⟩
      · simp only [legal,List.mem_cons,forall_eq_or_imp] at l ⊢
        exact ⟨by omega,l⟩
      · exact congrArg Nat.succ r
      · change _ = value (t%256 :: subtract xs ys borrow) + _
        simp only [value,List.length_cons,Int.pow_succ]
        grind

theorem subtractValue (u : represents xs a) (v : represents ys b) :
    represents (subtract xs ys 0) (a-b) := by
  obtain ⟨l,r,k,e⟩ := subBytes (c := 0) u.1 v.1 (u.2.1.trans v.2.1.symm) (by decide)
  rw [u.2.1] at e
  refine residue l (r.trans u.2.1) e ?_
  rw [u.2.2,v.2.2]
  omega

theorem shiftValue (u : represents xs a) (bit : 0 ≤ b ∧ b ≤ 1) :
    represents (row 2 xs blank b) (2*a+b) := by
  obtain ⟨k,e⟩ := rowValue 2 b xs blank
  rw [blankValue.2.1] at e
  refine residue (rowLegal (by decide) u.1 blankValue.1 (by omega))
    (by rw [rowLength,blankValue.2.1]) e ?_
  rw [blankValue.2.2,u.2.2]
  omega

theorem addProduct (u : represents xs a) (v : represents ys b) (w : represents zs z) :
    represents (product xs ys zs) (a*b+z) := by
  obtain ⟨k,e⟩ := productValue xs ys zs
  rw [w.2.1] at e
  refine residue (productLegal u.1 v.1 w.1) (by rw [productLength,w.2.1]) e ?_
  rw [u.2.2,v.2.2,w.2.2,Int.add_emod,←Int.mul_emod,Int.emod_emod,←Int.add_emod]

theorem numeratorBound (ha : -(2^256) ≤ a ∧ a ≤ 2^256) (hb : -(2^256) ≤ b ∧ b ≤ 2^256)
    (hz : -(2^256) ≤ z ∧ z ≤ 2^256) : (a*b+z).natAbs < 2^513 := by
  by_cases pos : 0 ≤ b
  · have := Int.mul_le_mul_of_nonneg_right ha.1 pos
    have := Int.mul_le_mul_of_nonneg_right ha.2 pos
    omega
  · have := Int.mul_le_mul_of_nonneg_right ha.1 (Int.neg_nonneg.mpr (Int.le_of_not_le pos))
    have := Int.mul_le_mul_of_nonneg_right ha.2 (Int.neg_nonneg.mpr (Int.le_of_not_le pos))
    simp only [Int.mul_neg] at *
    omega

theorem numeral (u : represents xs a) (ha : a.natAbs < 2^513) :
    readSigned xs = a := by
  rw [readSigned,u.2.2]
  split <;> omega

theorem readMagnitude (u : represents xs a) (ha : 0 ≤ a ∧ a < 2^513) : value xs = a := by
  rw [u.2.2,Int.emod_eq_of_lt ha.1 (by omega)]

theorem compareUnsigned (u : represents xs a) (v : represents ys b)
    (ha : 0 ≤ a ∧ a < 2^513) (hb : 0 ≤ b ∧ b < 2^513) :
    Comparison.compareBytes 1 xs ys = Comparison.refine 1 a b := by
  rw [Comparison.bytes u.1 v.1 (u.2.1.trans v.2.1.symm),readMagnitude u ha,readMagnitude v hb]

theorem magnitudeBit (u : represents xs a) (ha : 0 ≤ a ∧ a < 2^513)
    (i : Nat) (hi : i < 520) :
    (Bits.digit xs (i/8)).testBit (i%8) = a.toNat.testBit i := by
  rw [Bits.position u.1 _ _ (by rw [u.2.1];omega) (by omega),Nat.div_add_mod,readMagnitude u ha]

theorem restored (a : Int) : restore (decide (a < 0)) a.natAbs = a := by
  simp [restore]
  split <;> omega

theorem composed (m : Nat) (mode : m ≤ 2) (a b z d : Int)
    (ha : -(2^256) ≤ a ∧ a ≤ 2^256) (hb : -(2^256) ≤ b ∧ b ≤ 2^256)
    (hz : -(2^256) ≤ z ∧ z ≤ 2^256) (nz : d ≠ 0)
    (u : represents xs a) (v : represents ys b) (w : represents zs z) :
    let n := readSigned (product xs ys zs)
    long m (decide (n < 0)) (decide (d < 0)) n.natAbs d.natAbs = signed m (a*b+z) d := by
  have h := numeratorBound ha hb hz
  dsimp only
  rw [numeral (addProduct u v w) h,result mode (by omega) (by omega),restored,restored]

end Machine.Division

namespace Machine.Literal

def write (v : Int) (xs : List Nat) := xs.foldl (fun a (d : Nat) => a*256+(d:Int)) v
def unsigned (v : Nat) (xs : List Nat) := xs.foldl (fun a d => a*256+d) v
def decode33 (xs : List Nat) := write (if 128 ≤ xs.headD 0 then -1 else 0) xs
def placed (neg : Bool) (lead : Nat) (xs : List Nat) :=
  List.replicate (32-xs.length) (if neg then 255 else 0) ++ (lead::xs)

variable {xs : List Nat} {a n k : Nat}

theorem foldValue (v : Int) (xs : List Nat) :
    write v xs = v*256^xs.length + unsigned 0 xs := by
  suffices h : ∀ w : Nat, write v xs = (v-w)*256^xs.length + unsigned w xs by
    simpa using h 0
  intro w
  induction xs generalizing w v with
  | nil => simp [write,unsigned]
  | cons d xs ih =>
    change write (v*256 + d) xs = (v-w)*256^(xs.length+1) + unsigned (w*256+d) xs
    rw [ih _ (w*256+d),Int.pow_succ]
    grind

theorem capacity (h : ∀ i ∈ xs, i < 256) (v : Nat) :
    v*256^xs.length ≤ unsigned v xs ∧ unsigned v xs < (v+1)*256^xs.length := by
  induction xs generalizing v with
  | nil => simp [unsigned]
  | cons d xs ih =>
    obtain ⟨lo,hi⟩ := ih (fun i m => h i (by simp [m])) (v*256+d)
    have b := h d (by simp)
    change v*256^(xs.length+1) ≤ unsigned (v*256+d) xs ∧
      unsigned (v*256+d) xs < (v+1)*256^(xs.length+1)
    rw [Nat.pow_succ',←Nat.mul_assoc,←Nat.mul_assoc]
    exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) lo,
      Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (by omega))⟩

theorem padding (neg : Bool) (n : Nat) :
    write (if neg then -1 else 0) (List.replicate n (if neg then 255 else 0)) =
      if neg then -1 else 0 := by
  induction n with
  | zero => simp [write]
  | succ n ih =>
    rw [List.replicate_succ]
    cases neg <;> exact ih

theorem placedLength (neg : Bool) (lead : Nat) (h : xs.length ≤ 32) :
    (placed neg lead xs).length = 33 := by
  simp [placed]
  omega

theorem placedValue (neg : Bool) (lead : Nat) (h : xs.length ≤ 32)
    (sign : xs.length = 32 → (128 ≤ lead ↔ neg = true)) :
    decode33 (placed neg lead xs) =
      ((lead:Int) - (if neg then 256 else 0))*256^xs.length + unsigned 0 xs := by
  have head : 128 ≤ (placed neg lead xs).headD 0 ↔ neg = true := by
    unfold placed
    cases eq : 32-xs.length with
    | zero => simpa using sign (by omega)
    | succ n => cases neg <;> simp [List.replicate_succ]
  simp only [decode33,head]
  unfold placed write
  rw [List.foldl_append]
  change write (write _ (List.replicate _ _)) (lead::xs) = _
  rw [padding]
  change write ((if neg then -1 else 0)*256+lead) xs = _
  rw [foldValue]
  cases neg <;> simp <;> grind

theorem tinyValue (k : Nat) (hk : k < 16) :
    decode33 (placed (decide (10 < k)) (if k ≤ 10 then k else 240+k) []) = tiny k := by
  rw [placedValue _ _ (by simp) (by simp)]
  simp [unsigned,tiny]
  split <;> split <;> omega

theorem byteValue (k : Nat) (hk : k < 256) :
    decode33 (placed (decide (128 ≤ k)) k []) = signed k 128 := by
  rw [placedValue _ _ (by simp) (by simp)]
  simp [unsigned,signed]
  split <;> split <;> omega

theorem pairValue (k d : Nat) (hk : k < 256) (hd : d < 256) :
    decode33 (placed (decide (128 ≤ k)) k [d]) = signed (k*256+d) 32768 := by
  rw [placedValue _ _ (by simp) (by simp)]
  simp [unsigned,signed]
  split <;> split <;> omega

def high (a : Nat) := if a%8 < 4 then a%8 else 248+a%8
def longWord (a : Nat) (xs : List Nat) := placed (decide (4 ≤ a%8)) (high a) xs

theorem longValue (a : Nat) (h : ∀ i ∈ xs, i < 256) (len : xs.length ≤ 32) :
    decode33 (longWord a xs) = signed (unsigned (a%8) xs) (4*256^xs.length) := by
  have hh : 128 ≤ high a ↔ 4 ≤ a%8 := by unfold high;split <;> omega
  have hbase := capacity h (a%8)
  have eq : unsigned (a%8) xs = (a%8)*256^xs.length + unsigned 0 xs := by
    have e := foldValue (a%8 : Nat) xs
    have e' : write (a%8 : Nat) xs = unsigned (a%8) xs := by
      clear h len hh hbase e
      generalize a%8 = j
      induction xs generalizing j with
      | nil => rfl
      | cons d xs ih => simpa [write,unsigned] using ih (j*256+d)
    rw [e'] at e
    exact Int.ofNat_inj.mp (by simpa using e)
  rw [longWord,placedValue _ _ len (by simp [hh]),signed]
  have sign : unsigned (a%8) xs < 4*256^xs.length ↔ a%8 < 4 := by
    constructor
    · intro h
      apply Nat.lt_of_not_le
      intro hf
      have := Nat.mul_le_mul_right (256^xs.length) hf
      omega
    · intro h
      exact Nat.lt_of_lt_of_le hbase.2 (Nat.mul_le_mul_right _ h)
  simp only [high,decide_eq_true_eq,eq,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
  split <;> split <;> split <;> try omega
  all_goals grind

end Machine.Literal

namespace Machine.Literal
variable {xs : List Nat} {a : Nat}

theorem longRange (a : Nat) (h : ∀ i ∈ xs, i < 256) (ok : a < 248)
    (len : xs.length = a/8 + 2) :
    let x := decode33 (longWord a xs)
    (-(2^256) ≤ x ∧ x < 2^256) ↔ a ≤ 240 ∨ a = 247 := by
  dsimp only
  rw [longValue a h (by omega)]
  have b := capacity h (a%8)
  by_cases short : xs.length < 32
  · have hs := signedRange (unsigned (a%8) xs) (4*256^xs.length)
      (by rw [show 2*(4*256^xs.length) = 8*256^xs.length by omega]
          exact Nat.lt_of_lt_of_le b.2 (Nat.mul_le_mul_right _ (by omega)))
    have := Nat.pow_le_pow_right (show 0 < 256 by decide) (show xs.length ≤ 31 by omega)
    omega
  · have l : xs.length = 32 := by omega
    rw [l] at b
    rw [signed,l]
    split <;> omega

def longFault (a : Nat) := if a ≥ 248 then 6 else if a > 240 ∧ a ≠ 247 then 4 else 0

theorem longDecision (a : Nat) (xs : List Nat) (h : ∀ i ∈ xs, i < 256) :
    read 130 (a::xs) =
      if xs.length ≠ a/8+2 then (6,none) else
        (longFault a, if longFault a = 0 then some (decode33 (longWord a xs)) else none) := by
  by_cases ok : a < 248
  · by_cases len : xs.length = a/8+2
    · have hs := longRange a h ok len
      have limit : a/8+2 ≤ 32 := by omega
      change (if a/8+2 > 32 ∨ xs.length+1 ≠ a/8+2+1 then (6,none)
        else push (signed (unsigned (a%8) xs) (4*256^(a/8+2)))) = _
      rw [ite_eq_right (by omega),ite_eq_right (by omega),←len,←longValue a h (by omega)]
      simp only [push,hs,longFault]
      repeat' split
      all_goals first | rfl | omega
    · simp [read,len]
  · have bad : 32 < a/8+2 := by omega
    simp [read,bad,longFault,show 248 ≤ a by omega]

theorem filled (n : Nat) :
    unsigned 0 (List.replicate n 255) + 1 = 256^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ']
    simp only [unsigned,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
    rw [Nat.pow_succ]
    omega

theorem zeros (n : Nat) : unsigned 0 (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ];exact ih

def unit (n : Nat) := 2^(n%8)
def powerWord (op n : Nat) :=
  if op = 131 then placed false (unit n) (List.replicate (n/8) 0)
  else if op = 132 then placed false (unit n-1) (List.replicate (n/8) 255)
  else placed true (256-unit n) (List.replicate (n/8) 0)

theorem powerIdentity (n : Nat) : (2:Int)^n = unit n * (256:Int)^(n/8) := by
  have h : n = n%8+8*(n/8) := (Nat.mod_add_div _ _).symm
  conv => lhs;rw [h,Int.pow_add,Int.pow_mul]
  simp [unit]

theorem powerValue (op n : Nat) (ok : n ≤ 256) :
    decode33 (powerWord op n) = if op = 131 then (2:Int)^n else
      if op = 132 then 2^n-1 else -(2^n) := by
  have last : n/8 = 32 → unit n = 1 := by
    intro h;have : n = 256 := by omega
    rw [this]; rfl
  have pos : 1 ≤ unit n := Nat.pow_pos (by decide)
  have bound : unit n ≤ 128 :=
    Nat.pow_le_pow_right (by decide) (show n%8 ≤ 7 by omega)
  have len (d : Nat) : (List.replicate (n/8) d).length ≤ 32 := by simp;omega
  unfold powerWord
  split
  · rw [placedValue _ _ (len 0) (by simp;omega),List.length_replicate,zeros,powerIdentity];simp
  split
  · rw [placedValue _ _ (len 255) (by simp;omega),List.length_replicate,powerIdentity]
    have h := filled (n/8)
    have he : ((unsigned 0 (List.replicate (n/8) 255)):Int) + 1 = 256^(n/8) := by
      simpa using congrArg (fun a : Nat => (a:Int)) h
    rw [Int.natCast_sub pos]
    simp
    grind
  · rw [placedValue _ _ (len 0) (by simp;omega),List.length_replicate,zeros,powerIdentity]
    rw [Int.natCast_sub (by omega)]
    simp
    grind

end Machine.Literal

namespace Machine.Division
open Arithmetic
variable {xs : List Int} {a : Int}

theorem highDigit (u : represents xs a) :
    let d := xs[64]?.getD 0
    0 ≤ d ∧ d < 256 ∧ value xs = value (xs.take 64) + 256^64*d := by
  have l : (xs.drop 64).length = 1 := by simp [u.2.1]
  have t := foldValue (xs.take 64) (xs.drop 64)
  rw [List.take_append_drop,List.length_take,u.2.1] at t
  rw [←List.head?_drop]
  cases h : xs.drop 64 with
  | nil => simp [h] at l
  | cons d ds =>
    have e : ds = [] := by simpa [h] using l
    subst ds
    have v : d ∈ xs := List.mem_of_mem_drop (by rw [h];simp)
    have := u.1 _ v
    rw [h] at t
    simp [value] at t
    exact ⟨this.1,this.2,t⟩

theorem signByte (u : represents xs a) (h : a.natAbs < 2^513) :
    (128:Int) ≤ xs[64]?.getD 0 ↔ a < 0 := by
  have eq := (highDigit u).2.2
  have digit := (highDigit u).2.1
  have lo : legal (xs.take 64) := fun d hd => u.1 d (List.mem_of_mem_take hd)
  have b := range lo
  rw [List.length_take,u.2.1] at b
  change 0 ≤ value (xs.take 64) ∧ value (xs.take 64) < 256^64 at b
  rw [u.2.2] at eq
  omega

theorem previousMiss (u : represents xs (-(2^512) - 2^256)) : xs[64]?.getD 0 = 254 := by
  have eq := (highDigit u).2.2
  have lo : legal (xs.take 64) := fun d hd => u.1 d (List.mem_of_mem_take hd)
  have b := range lo
  rw [List.length_take,u.2.1] at b
  change 0 ≤ value (xs.take 64) ∧ value (xs.take 64) < 256^64 at b
  rw [u.2.2] at eq
  omega

def normalize (xs : List Int) := if (128:Int) ≤ xs[64]?.getD 0 then minus xs else xs

theorem absolute (u : represents xs a) (h : a.natAbs < 2^513) :
    represents (normalize xs) a.natAbs := by
  rw [normalize]
  have := signByte u h
  split
  · rw [show (a.natAbs:Int) = -a by omega]
    exact negateLoop u
  · rw [show (a.natAbs:Int) = a by omega]
    exact u

theorem unsignedRead (u : represents xs a) (h : a.natAbs < 2^513) :
    (value (normalize xs)).toNat = a.natAbs := by
  rw [readMagnitude (absolute u h) (by omega),Int.toNat_natCast]

theorem driver {ys zs ds : List Int} {m : Nat} (mode : m ≤ 2) (a b z d : Int)
    (ha : -(2^256) ≤ a ∧ a ≤ 2^256) (hb : -(2^256) ≤ b ∧ b ≤ 2^256)
    (hz : -(2^256) ≤ z ∧ z ≤ 2^256) (hd : d.natAbs ≤ 2^256) (nz : d ≠ 0)
    (u : represents xs a) (v : represents ys b) (w : represents zs z) (t : represents ds d) :
    let n := product xs ys zs
    long m (decide ((128:Int) ≤ n[64]?.getD 0)) (decide ((128:Int) ≤ ds[64]?.getD 0))
      (value (normalize n)).toNat (value (normalize ds)).toNat = signed m (a*b+z) d := by
  have p := addProduct u v w
  have h := numeratorBound ha hb hz
  have k : d.natAbs < 2^513 := by omega
  simp only [signByte p h,signByte t k,unsignedRead p h,unsignedRead t k]
  rw [result mode (by omega) (by omega),restored,restored]

end Machine.Division

namespace Machine.Literal

theorem powerDecision (op a : Nat) (which : op = 131 ∨ op = 132 ∨ op = 133) (byte : a < 256) :
    read op [a] =
      if op = 131 ∧ a = 255 then (0,none) else push (decode33 (powerWord op (a+1))) := by
  rw [powerValue op _ byte]
  rcases which with rfl|rfl|rfl <;> simp [read]

end Machine.Literal

#print axioms Machine.Literal.foldValue
#print axioms Machine.Literal.capacity
#print axioms Machine.Literal.padding
#print axioms Machine.Literal.placedLength
#print axioms Machine.Literal.placedValue
#print axioms Machine.Literal.tinyValue
#print axioms Machine.Literal.byteValue
#print axioms Machine.Literal.pairValue
#print axioms Machine.Literal.longValue
#print axioms Machine.Literal.longRange
#print axioms Machine.Literal.longDecision
#print axioms Machine.Literal.filled
#print axioms Machine.Literal.zeros
#print axioms Machine.Literal.powerIdentity
#print axioms Machine.Literal.powerValue
#print axioms Machine.Literal.powerDecision
#print axioms Machine.Division.digitStep
#print axioms Machine.Division.bitValue
#print axioms Machine.Division.highPart
#print axioms Machine.Division.quotient
#print axioms Machine.Division.remainderBound
#print axioms Machine.Division.positiveCase
#print axioms Machine.Division.negFloor
#print axioms Machine.Division.negativeCase
#print axioms Machine.Division.rounding
#print axioms Machine.Division.result
#print axioms Machine.Division.borrowBound
#print axioms Machine.Division.subBytes
#print axioms Machine.Division.subtractValue
#print axioms Machine.Division.shiftValue
#print axioms Machine.Division.addProduct
#print axioms Machine.Division.numeratorBound
#print axioms Machine.Division.numeral
#print axioms Machine.Division.readMagnitude
#print axioms Machine.Division.compareUnsigned
#print axioms Machine.Division.magnitudeBit
#print axioms Machine.Division.restored
#print axioms Machine.Division.composed
#print axioms Machine.Division.highDigit
#print axioms Machine.Division.signByte
#print axioms Machine.Division.previousMiss
#print axioms Machine.Division.absolute
#print axioms Machine.Division.unsignedRead
#print axioms Machine.Division.driver

namespace Machine.IntegerStore

-- Interpret a serialized payload as unsigned bits. The suffix stands for
-- the untouched part of a larger slice.
def bits (le : Bool) (w : Nat) (x : Int) := (payload le w x).map Int.toNat
def msb (w u : Nat) := (List.range w).map fun i => if u.testBit (w-1-i) then 1 else 0

theorem bitLength (le : Bool) (w : Nat) (x : Int) : (bits le w x).length = w := by
  simp [bits,payload]

theorem headBits (le : Bool) (w : Nat) (x : Int) (tail : List Nat) :
    ((bits le w x) ++ tail).take w = bits le w x := by
  rw [List.take_append_of_le_length (by simp [bitLength]),List.take_of_length_le (by simp [bitLength])]

theorem tailBits (le : Bool) (w : Nat) (x : Int) (tail : List Nat) :
    ((bits le w x) ++ tail).drop w = tail := by
  simp [bitLength]

theorem bigForm (w : Nat) (x : Int) : bits false w x = msb w (x % 2^w).toNat := by
  simp [bits,payload,List.map_map,Function.comp_def,index,msb,apply_ite Int.toNat]

theorem msbStep (w u : Nat) :
    msb (w+1) u = msb w (u/2) ++ [u%2] := by
  rw [msb,msb,List.range_succ,List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    rw [show u/2 = u/2^1 from rfl,Nat.testBit_div_two_pow]
    rw [show w+1-1-i = w-1-i+1 by omega]
  · simp [Nat.testBit_eq_decide_div_mod_eq]
    split <;> omega

theorem msbRead (w u : Nat) : Numbers.big (msb w u) = u % 2^w := by
  induction w generalizing u with
  | zero => simp [Numbers.big,msb,Nat.mod_one]
  | succ w ih =>
    rw [msbStep,Numbers.big,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change 2*Numbers.big (msb w (u/2))+u%2 = _
    rw [ih,Nat.pow_succ',Nat.mod_mul]
    omega

theorem littleBlock (m i : Nat) (x : Int) (tail : List Nat) (hi : i < m) :
    (((bits true (8*m) x) ++ tail).drop (8*i)).take 8 =
      msb 8 ((x % 2^(8*m)).toNat / 2^(8*i)) := by
  apply List.ext_getElem
  · simp [bitLength,msb];omega
  intro j hj hk
  have h : j < 8 := by simpa [msb] using hk
  rw [List.getElem_take,List.getElem_drop,List.getElem_append_left (by rw [bitLength];omega)]
  simp only [bits,payload,List.getElem_map,List.getElem_range,msb,index,ite_true,
    Nat.testBit_div_two_pow]
  rw [show ((8*i+j)/8*8+(7-(8*i+j)%8)) = (8-1-j)+8*i by omega]
  split <;> rfl

def collect (m u : Nat) :=
  (List.range m).foldr (fun i n => (u / 2^(8*i)) % 2^8 + 256*n) 0

theorem collectStep (m u : Nat) :
    collect (m+1) u = u%256 + 256 * collect m (u/256) := by
  rw [collect,collect,List.range_succ_eq_map,List.foldr_cons,List.foldr_map]
  have e (j : Nat) : u / 2^(8*(j+1)) = u/256/2^(8*j) := by
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm _ (2^8),Nat.div_div_eq_div_mul]
  simp only [e,Nat.mul_zero,Nat.pow_zero,Nat.div_one,show 2^8 = 256 by decide]

theorem collectValue (m u : Nat) : collect m u = u % 2^(8*m) := by
  induction m generalizing u with
  | zero => simp [collect,Nat.mod_one]
  | succ m ih =>
    rw [collectStep,ih,Nat.mul_succ,Nat.pow_add,Nat.mul_comm _ (2^8),Nat.mod_mul]

theorem littleRead (m : Nat) (x : Int) (tail : List Nat) :
    Numbers.little m (bits true (8*m) x ++ tail) = (x%2^(8*m)).toNat % 2^(8*m) := by
  rw [←collectValue,Numbers.little,collect]
  generalize eq : List.range m = is
  have bound : ∀ i ∈ is, i < m := by rw [←eq];simp
  clear eq
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldr_cons,List.foldr_cons,littleBlock _ _ _ _ (bound i (by simp)),msbRead]
    rw [ih (fun j hj => bound j (by simp [hj]))]

theorem trunc (w : Nat) (x : Int) :
    (x % 2^w).toNat % 2^w = (x % 2^w).toNat := by
  have h : (0:Int) < 2^w := Int.pow_pos (by decide)
  have := Int.emod_lt_of_pos x h
  apply Nat.mod_eq_of_lt
  rw [←Int.ofNat_lt,Int.natCast_pow, show ((2:Nat):Int) = 2 by decide]
  omega

theorem bigRead (w : Nat) (x : Int) :
    Numbers.big (bits false w x) = (x % 2^w).toNat := by
  rw [bigForm,msbRead,trunc]

end Machine.IntegerStore

namespace Machine.IntegerStore

variable {s le : Bool} {x : Int} {w : Nat}

theorem signedResidue (n : Nat) (h : Bits.fits true (n+1) x) :
    Literal.signed (x%2^(n+1)).toNat (2^n) = x := by
  simp only [Bits.fits,ite_true,Int.pow_succ] at h
  have pos : (0:Int) < 2^n := Int.pow_pos (by decide)
  have cast : ((2^n:Nat):Int) = 2^n := Int.natCast_pow 2 n
  have rem : x%2^(n+1) = (if x < 0 then x + 2^(n+1) else x) := by
    rw [Int.pow_succ]
    split
    · have t := Int.add_emod_right x (2^n*2)
      exact t.symm.trans (Int.emod_eq_of_lt (by omega) (by omega))
    · exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [Literal.signed,rem,Int.pow_succ]
  split <;> split <;> omega

theorem interpret (h : Bits.fits s w x) :
    (if s && w != 0 then Literal.signed (x%2^w).toNat (2^(w-1)) else
      Int.ofNat (x%2^w).toNat) = x := by
  cases s with
  | false =>
    simp [Bits.fits] at h
    rw [Int.emod_eq_of_lt h.1 h.2]
    exact Int.toNat_of_nonneg h.1
  | true =>
    cases w with
    | zero => rw [(zeroFits ..).mp h]; rfl
    | succ n => exact signedResidue n h

theorem bigRoundTrip (h : Bits.fits s w x) (tail : List Nat) :
    Numbers.value false s w (bits false w x ++ tail) = x := by
  simp only [Numbers.value,Bool.false_eq_true,ite_false,headBits,bigRead,List.length_append,
    bitLength,show w-(w+tail.length) = 0 by omega,Nat.pow_zero,Nat.mul_one]
  exact interpret h

theorem littleRoundTrip (h : Bits.fits s w x) (align : w%8 = 0) (tail : List Nat) :
    Numbers.value true s w (bits true w x ++ tail) = x := by
  have eq : Numbers.little (w/8) (bits true w x ++ tail) = (x%2^w).toNat := by
    have t := littleRead (w/8) x tail
    rw [show 8*(w/8) = w by omega,trunc] at t
    exact t
  simp only [Numbers.value,ite_true,eq]
  exact interpret h

theorem valueRoundTrip (h : Bits.fits s w x) (aligned : le = true → w%8 = 0) (tail : List Nat) :
    Numbers.value le s w (bits le w x ++ tail) = x := by
  cases le
  · exact bigRoundTrip h tail
  · exact littleRoundTrip h (aligned rfl) tail

theorem loadRoundTrip (h : Bits.fits s w x) (aligned : le = true → w%8 = 0) (tail : List Nat)
    (refs : Nat) (pre quiet : Bool) :
    Numbers.load le s pre quiet w refs (bits le w x ++ tail) =
      (0,Numbers.encode x ++ (if pre then [] else
        [Int.ofNat w,Int.ofNat (w+tail.length),0,Int.ofNat refs]) ++ if quiet then [-1] else []) := by
  simp only [Numbers.load,List.length_append,bitLength,valueRoundTrip h aligned,
    ite_eq_left (Nat.le_add_right w tail.length)]

theorem writeRead (h : Bits.fits s w x) (aligned : le = true → w%8 = 0)
    (tail : List Nat) (n refs : Nat) (room : n+w ≤ 1023) (rev : Bool) :
    let out := write false rev le s false n w x
    out.1 = 0 ∧ out.2.head? = some 0 ∧
    Numbers.load le s false false w refs (out.2.tail.map Int.toNat ++ tail) =
      (0,Numbers.encode x ++ [Int.ofNat w,Int.ofNat (w+tail.length),0,Int.ofNat refs]) := by
  have t := loadRoundTrip h aligned tail refs false false
  simpa [write,Nat.not_lt.mpr room,h,bits] using t

end Machine.IntegerStore

namespace Machine.VarInteger
open IntegerStore

variable {x : Int} {s : Bool} {w m : Nat}

def encoded (w m : Nat) (x : Int) := bits false w m ++ bits false (8*m) x

theorem encodeLength (w m : Nat) (x : Int) : (encoded w m x).length = w+8*m := by
  simp [encoded,bitLength]

theorem prefixSize (ok : m < 2^w) (tail : List Nat) :
    Numbers.big ((encoded w m x ++ tail).take w) = m := by
  rw [encoded,List.append_assoc,headBits,bigRead]
  have h : (m:Int) < 2^w := by simpa using Int.ofNat_lt.mpr ok
  rw [Int.emod_eq_of_lt (by omega) h,Int.toNat_natCast]

theorem consume (len : lengthFor s w x = some m) (tail : List Nat) (r : Nat) :
    read s w r (encoded w m x ++ tail) =
      (0,Numbers.encode x ++ [Int.ofNat (w+8*m), Int.ofNat (w+8*m+tail.length),0,Int.ofNat r]) := by
  obtain ⟨h,ok,_⟩ := (shortest ..).mp len
  rw [remainder s w r m _ (prefixSize ok tail) (by simp [encodeLength])]
  rw [List.length_append,encodeLength,encoded,List.append_assoc,tailBits,bigRoundTrip h]

theorem storeRead (len : lengthFor s w x = some m) (used : Nat) (room : used+w+8*m ≤ 1023)
    (tail : List Nat) (r : Nat) :
    let out := store s w used x
    out.1 = 0 ∧ read s w r (out.2.map Int.toNat ++ tail) =
      (0,Numbers.encode x ++ [Int.ofNat (w+8*m),Int.ofNat (w+8*m+tail.length),0,Int.ofNat r]) := by
  simpa [store,len,Nat.not_lt.mpr room,encoded,bits] using consume len tail r

end Machine.VarInteger

namespace Machine.Numbers

def binary (xs : List Nat) := ∀ a ∈ xs, a < 2
variable {xs ys : List Nat} {n m : Nat}

theorem binaryTake (h : binary xs) (n : Nat) : binary (xs.take n) :=
  fun _ ha => h _ (List.mem_of_mem_take ha)

theorem binaryDrop (h : binary xs) (n : Nat) : binary (xs.drop n) :=
  fun _ ha => h _ (List.mem_of_mem_drop ha)

theorem bigAppend (xs ys : List Nat) :
    big (xs ++ ys) = big xs * 2^ys.length + big ys := by
  unfold big
  rw [List.foldl_append]
  suffices aux : ∀ a b, ys.foldl (fun v i => 2*v+i) (a+b) =
      a*2^ys.length + ys.foldl (fun v i => 2*v+i) b by
    exact aux _ 0
  intro a b
  induction ys generalizing a b with
  | nil => simp
  | cons x ys ih =>
    rw [List.foldl_cons,List.foldl_cons,List.length_cons,Nat.pow_succ,
      show 2*(a+b)+x = 2*a+(2*b+x) by omega,ih]
    grind

theorem bigUnique (h : binary xs) (k : binary ys) (len : xs.length = ys.length)
    (eq : big xs = big ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      have l := Nat.succ.inj len
      have ha : binary xs := fun _ hx => h _ (by simp [hx])
      have hb : binary ys := fun _ hy => k _ (by simp [hy])
      have ta := bigBound xs ha
      have tb := bigBound ys hb
      change big ([a]++xs) = big ([b]++ys) at eq
      rw [bigAppend,bigAppend,l] at eq
      rw [l] at ta
      have one (d : Nat) : big [d] = d := by simp [big]
      rw [one,one] at eq
      have qa : a < 2 := h _ (by simp)
      have qb : b < 2 := k _ (by simp)
      have ea : a = b := by
        have ea : a = 0 ∨ a = 1 := by omega
        have eb : b = 0 ∨ b = 1 := by omega
        rcases ea with rfl|rfl <;> rcases eb with rfl|rfl <;>
          simp at eq <;> omega
      rw [ea] at eq
      exact List.cons.injEq .. |>.mpr ⟨ea,ih ha hb l (Nat.add_left_cancel eq)⟩

theorem littleStep (m : Nat) (xs : List Nat) :
    little (m+1) xs = big (xs.take 8) + 256*little m (xs.drop 8) := by
  rw [little,little,List.range_succ_eq_map,List.foldr_cons,List.foldr_map]
  have eq (i : Nat) : 8*(i+1) = 8+8*i := by omega
  simp only [Nat.mul_zero,List.drop_zero,List.drop_drop,eq]

theorem littleBound (h : binary xs) (m : Nat) : little m xs < 2^(8*m) := by
  induction m generalizing xs with
  | zero => simp [little]
  | succ m ih =>
    rw [littleStep,Nat.mul_succ,Nat.pow_add]
    have b := bigBound _ (binaryTake h 8)
    have t := Nat.pow_le_pow_right (show 0 < 2 by decide) (show (xs.take 8).length ≤ 8 by simp; omega)
    have := ih (binaryDrop h 8)
    omega

theorem littleUnique (h : binary xs) (k : binary ys)
    (a : xs.length = 8*m) (b : ys.length = 8*m) (eq : little m xs = little m ys) : xs = ys := by
  induction m generalizing xs ys with
  | zero => simp_all
  | succ m ih =>
    rw [littleStep,littleStep] at eq
    have la : (xs.take 8).length = 8 := by simp [a]; omega
    have lb : (ys.take 8).length = 8 := by simp [b]; omega
    have pa := bigBound _ (binaryTake h 8)
    have pb := bigBound _ (binaryTake k 8)
    rw [la] at pa
    rw [lb] at pb
    have top := bigUnique (binaryTake h 8) (binaryTake k 8) (la.trans lb.symm) (by omega)
    have rest := ih (binaryDrop h 8) (binaryDrop k 8)
      (by simp [a];omega) (by simp [b];omega) (by omega)
    exact (List.take_append_drop 8 xs).symm.trans
      ((congr (congrArg List.append top) rest).trans (List.take_append_drop 8 ys))

end Machine.Numbers

namespace Machine.IntegerStore
open Numbers
variable {s le : Bool} {w n : Nat} {xs : List Nat}

theorem legalBits (le : Bool) (w : Nat) (x : Int) : binary (bits le w x) := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  split <;> decide

def recover (s : Bool) (w u : Nat) : Int :=
  if s && w != 0 then Literal.signed u (2^(w-1)) else Int.ofNat u

theorem fitsRecovered (s : Bool) (h : n < 2^w) :
    Bits.fits s w (recover s w n) := by
  have b : (n:Int) < 2^w := by simpa using Int.ofNat_lt.mpr h
  cases s with
  | false => simp [recover,Bits.fits,b]
  | true =>
    cases w with
    | zero => rw [zeroFits];simp [recover];omega
    | succ w =>
      have u := signBoundary n (w+1) (by omega) h
      simp only [recover,Bits.fits,ite_true,Int.pow_succ]
      change -(2^w * 2 : Int) ≤ 2 * Literal.signed n (2^w) ∧ 2 * Literal.signed n (2^w) < 2^w * 2
      change -(2^w : Int) ≤ Literal.signed n (2^w) ∧ Literal.signed n (2^w) < 2^w at u
      omega

theorem recoverLow (s : Bool) (h : n < 2^w) :
    (recover s w n % 2^w).toNat = n := by
  have b : (n:Int) < 2^w := by simpa using Int.ofNat_lt.mpr h
  unfold recover
  split
  · cases w with
    | zero => simp_all
    | succ w =>
      simp only [Literal.signed,Nat.succ_sub_one]
      split
      · rw [Int.emod_eq_of_lt (by omega) b,Int.toNat_natCast]
      · have p : 2*((2^w:Nat):Int) = 2^(w+1) := by rw [Int.pow_succ',Int.natCast_pow];rfl
        rw [p,Int.sub_emod_right,Int.emod_eq_of_lt (by omega) b,Int.toNat_natCast]
  · change ((n:Int) % 2^w).toNat = _
    rw [Int.emod_eq_of_lt (by omega) b];rfl

def raw (le : Bool) (w : Nat) (xs : List Nat) :=
  if le then little (w/8) xs else big xs

theorem fitRaw (le : Bool) (h : binary xs) (l : xs.length = w) :
    raw le w xs < 2^w := by
  unfold raw
  split
  · exact Nat.lt_of_lt_of_le (littleBound h _) (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [←l];exact bigBound xs h

theorem readRaw (le s : Bool) (l : xs.length = w) :
    value le s w xs = recover s w (raw le w xs) := by
  simp [value,recover,raw,l,List.take_of_length_le (show xs.length ≤ w by omega)]

theorem fitsRead (le s : Bool) (h : binary xs) (l : xs.length = w) :
    Bits.fits s w (value le s w xs) := by
  rw [readRaw le s l]
  exact fitsRecovered s (fitRaw le h l)

theorem exactBits (s : Bool) (h : binary xs) (l : xs.length = w)
    (aligned : le = true → w%8 = 0) : bits le w (value le s w xs) = xs := by
  have t := recoverLow s (fitRaw le h l)
  rw [readRaw le s l]
  cases le with
  | false =>
    exact bigUnique (legalBits _ _ _) h (by rw [bitLength,l]) ((bigRead ..).trans t)
  | true =>
    have a := aligned rfl
    apply littleUnique (m := w/8) (legalBits _ _ _) h (by rw [bitLength];omega) (by omega)
    have r := littleRead (w/8) (recover s w (raw true w xs)) []
    rw [List.append_nil,show 8*(w/8) = w by omega,trunc,t] at r
    exact r

end Machine.IntegerStore

namespace Machine.VarInteger
open IntegerStore
variable {s : Bool} {w m : Nat} {x : Int}

def bytes (s : Bool) (x : Int) := (Bits.width s x + 7)/8

theorem required (s : Bool) (x : Int) (m : Nat) :
    Bits.fits s (8*m) x ↔ (s = false → 0 ≤ x) ∧ bytes s x ≤ m := by
  cases s
  · rw [←Bits.unsigned]
    simp [bytes]
    omega
  · rw [←Bits.signed]
    simp [bytes]
    omega

theorem selected (s : Bool) (w m : Nat) (x : Int) :
    lengthFor s w x = some m ↔ (s = false → 0 ≤ x) ∧ m = bytes s x ∧ m < 2^w := by
  rw [shortest,required]
  constructor
  · rintro ⟨⟨ok,le⟩,fit,least⟩
    have eq : m ≤ bytes s x := Nat.le_of_not_gt (fun h =>
      least _ h ((required ..).mpr ⟨ok,Nat.le_refl _⟩))
    exact ⟨ok,Nat.le_antisymm eq le,fit⟩
  · rintro ⟨ok,rfl,fit⟩
    refine ⟨⟨ok,Nat.le_refl _⟩,fit,?_⟩
    intro j lt h
    exact Nat.not_le_of_gt lt ((required ..).mp h).2

theorem compressed (h : Numbers.binary xs) (l : xs.length = 8*m)
    (fit : m < 2^w) (s : Bool) :
    let x := Numbers.value false s (8*m) xs
    lengthFor s w x = some (bytes s x) ∧ bytes s x ≤ m := by
  have h1 := (required ..).mp (fitsRead false s h l)
  exact ⟨(selected ..).mpr ⟨h1.1,rfl,Nat.lt_of_le_of_lt h1.2 fit⟩, h1.2⟩

theorem prefixRoundTrip (h : Numbers.binary xs) (l : xs.length = w) :
    bits false w (Numbers.big xs) = xs := by
  have e : Numbers.value false false w xs = Numbers.big xs := by
    rw [readRaw _ _ l]
    rfl
  rw [←e]
  exact exactBits false h l (by simp)

theorem complete (h : Numbers.binary xs) (l : xs.length = 8*m)
    (ok : m < 2^w) (s : Bool) :
    let x := Numbers.value false s (8*m) xs
    lengthFor s w x = some m ↔ bytes s x = m := by
  have t := compressed h l ok s
  dsimp only at *
  constructor
  · intro eq
    exact Option.some.inj (t.1.symm.trans eq)
  · intro eq
    exact t.1.trans (congrArg some eq)

theorem normal (s : Bool) (w : Nat) (data body : List Nat) (h : Numbers.binary data)
    (p : Numbers.binary body) (l : data.length = w) (span : body.length = 8*Numbers.big data) :
    let x := Numbers.value false s body.length body
    let reduced := encoded w (bytes s x) x
    reduced.length ≤ (data ++ body).length ∧
    (reduced = data ++ body ↔ lengthFor s w x = some (Numbers.big data)) := by
  have cap : Numbers.big data < 2^w := by rw [←l];exact Numbers.bigBound data h
  have small := compressed p span cap s
  have t := complete p span cap s
  dsimp only at *
  rw [encodeLength,List.length_append,l,span]
  refine ⟨by omega,?_⟩
  rw [t]
  constructor
  · intro e
    have le := congrArg List.length e
    rw [encodeLength,List.length_append,l,span] at le
    omega
  · intro eq
    rw [encoded,eq,prefixRoundTrip h l,exactBits s p span (by simp)]

theorem normalizedRead (s : Bool) (w r : Nat) (data body tail : List Nat)
    (h : Numbers.binary data) (p : Numbers.binary body) (l : data.length = w)
    (span : body.length = 8*Numbers.big data) :
    let x := Numbers.value false s body.length body
    let reduced := encoded w (bytes s x) x
    (read s w r (data ++ body ++ tail)).2.take 33 = Numbers.encode x ∧
    (read s w r (reduced ++ tail)).2.take 33 = Numbers.encode x := by
  have cap : Numbers.big data < 2^w := by rw [←l];exact Numbers.bigBound data h
  have small := compressed p span cap s
  dsimp only at *
  rw [span,consume small.1,List.append_assoc]
  have head : (data ++ (body ++ tail)).take w = data := by
    rw [←l,List.take_left]
  rw [remainder s w r _ _ (congrArg Numbers.big head) (by simp [span,l])]
  have v : Numbers.value false s (8*Numbers.big data) ((data ++ (body ++ tail)).drop w) =
      Numbers.value false s (8*Numbers.big data) body := by
    rw [show (data ++ (body ++ tail)).drop w = body ++ tail by rw [←l,List.drop_left]]
    simp [Numbers.value,List.take_append_of_le_length (show 8*Numbers.big data ≤ body.length by omega),
       span,Nat.sub_eq_zero_of_le (show 8*Numbers.big data ≤ 8*Numbers.big data+tail.length by omega)]
  rw [v]
  simp [Numbers.encodeWidth]

end Machine.VarInteger

namespace Machine.Numbers

-- Decode the signed response bytes separately from the original bit slice.
def lowBytes (n u : Nat) : List Int :=
  (List.range n).map fun i => Int.ofNat (u / 256^i % 256)

def response (xs : List Int) :=
  let n := Arithmetic.value xs.reverse
  if n < 2^263 then n else n - 2^264

theorem lowStep (n u : Nat) :
    lowBytes (n+1) u = (Int.ofNat (u % 256)) :: lowBytes n (u/256) := by
  rw [lowBytes,lowBytes,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp only [Function.comp_def,Nat.pow_zero,Nat.div_one,Nat.div_div_eq_div_mul,Nat.pow_succ']

theorem lowValue (n u : Nat) : Arithmetic.value (lowBytes n u) = ((u%256^n:Nat):Int) := by
  induction n generalizing u with
  | zero => simp [Arithmetic.value,lowBytes,Nat.mod_one]
  | succ n ih =>
    rw [lowStep,Arithmetic.value,ih,Nat.pow_succ',Nat.mod_mul,Int.natCast_add,Int.natCast_mul]
    rfl

theorem responseValue (x : Int) : Arithmetic.value (encode x).reverse = x % 256^33 := by
  have e : (encode x).reverse = lowBytes 33 (x%256^33).toNat := by
    simp [encode,lowBytes,List.map_reverse]
  rw [e,lowValue]
  have := Int.emod_nonneg x (show (256:Int)^33 ≠ 0 by decide)
  have := Int.emod_lt_of_pos x (show (0:Int) < 256^33 by decide)
  omega

theorem decoded (x : Int) (lo : -(2^263) ≤ x) (hi : x < 2^263) : response (encode x) = x := by
  rw [response,responseValue]
  dsimp only
  split <;> omega

set_option exponentiation.threshold 257 in
theorem decodedFit {x : Int} {w : Nat} {s : Bool} (h : Bits.fits s w x) (limit : w ≤ 257) :
    response (encode x) = x := by
  have b : (2:Int)^w ≤ 2^257 := by
    have := Int.ofNat_le.mpr (Nat.pow_le_pow_right (show 0 < 2 by decide) limit)
    rw [Int.natCast_pow,Int.natCast_pow] at this
    exact this
  apply decoded
  all_goals unfold Bits.fits at h;split at h <;> omega

theorem headResponse (x : Int) (tail : List Int) :
    (encode x ++ tail).take 33 = encode x := by simp [encodeWidth]

theorem paddedSuffix (n : Nat) (xs : List Nat) (h : xs.length ≤ n) :
    value false false n xs = value false false n (xs ++ List.replicate (n-xs.length) 0) := by
  have len : (xs ++ List.replicate (n-xs.length) 0).length = n := by simp; omega
  have zero (i : Nat) : big (List.replicate i 0) = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [List.replicate_succ];exact ih
  rw [padded n xs h,padded n _ (by omega),bigAppend,zero,len,List.length_replicate]
  simp

theorem loaded {s le : Bool} {w : Nat} {x : Int} (h : Bits.fits s w x) (limit : w ≤ 257)
    (aligned : le = true → w%8 = 0) (tail : List Nat) (refs : Nat) (pre quiet : Bool) :
    let out := load le s pre quiet w refs (IntegerStore.bits le w x ++ tail)
    out.1 = 0 ∧ response (out.2.take 33) = x := by
  rw [IntegerStore.loadRoundTrip h aligned]
  simp only [List.append_assoc,headResponse,decodedFit h limit,and_self]

end Machine.Numbers

namespace Machine.VarInteger
open IntegerStore
variable {s : Bool} {x : Int} {k m : Nat}

theorem readWritten (len : lengthFor s (width k) x = some m)
    (used : Nat) (room : used+width k+8*m ≤ 1023) (tail : List Nat) (r : Nat) :
    let out := store s (width k) used x
    let loaded := read s (width k) r (out.2.map Int.toNat ++ tail)
    out.1 = 0 ∧ loaded.1 = 0 ∧ Numbers.response (loaded.2.take 33) = x ∧
      loaded.2.drop 33 =
        [Int.ofNat (width k+8*m),Int.ofNat (width k+8*m+tail.length),0,Int.ofNat r] := by
  have t := storeRead len used room tail r
  have h := (shortest ..).mp len
  have b := limit _ _ _ _ len
  dsimp only at *
  rw [t.2]
  simp [t.1,Numbers.decodedFit h.1 (by split at b <;> omega),Numbers.encodeWidth]

theorem enough (s : Bool) (k : Nat) (x : Int) (ok : Bits.fits s (if k < 4 then 120 else 248) x) :
    lengthFor s (width k) x = some (bytes s x) := by
  rw [selected]
  by_cases small : k < 4
  · rw [ite_eq_left small] at ok
    have := (required s x 15).mp ok
    refine ⟨this.1,rfl,?_⟩
    simp [width,small]
    omega
  · rw [ite_eq_right small] at ok
    have := (required s x 31).mp ok
    refine ⟨this.1,rfl,?_⟩
    simp [width,small]
    omega

theorem precisely (s : Bool) (k : Nat) (x : Int) :
    (∃ m, lengthFor s (width k) x = some m) ↔
      Bits.fits s (if k < 4 then 120 else 248) x := by
  constructor
  · rintro ⟨m,h⟩
    have b := limit _ _ _ _ h
    have sel := (selected ..).mp h
    split <;> split at b <;> try contradiction
    · exact (required s x 15).mpr ⟨sel.1,by omega⟩
    · exact (required s x 31).mpr ⟨sel.1,by omega⟩
  · intro ok;exact ⟨_,enough _ _ _ ok⟩

theorem nonminimalZero (r : Nat) (s : Bool) :
    read s 4 r ([0,0,0,1] ++ List.replicate 8 0) =
      (0,Numbers.encode 0 ++ [12,12,0,Int.ofNat r]) ∧ store s 4 0 0 = (0,[0,0,0,0]) := by
  cases s <;> exact ⟨rfl,rfl⟩

end Machine.VarInteger

#print axioms Machine.Numbers.binaryTake
#print axioms Machine.Numbers.binaryDrop
#print axioms Machine.Numbers.bigAppend
#print axioms Machine.Numbers.bigUnique
#print axioms Machine.Numbers.littleStep
#print axioms Machine.Numbers.littleBound
#print axioms Machine.Numbers.littleUnique
#print axioms Machine.Numbers.lowStep
#print axioms Machine.Numbers.lowValue
#print axioms Machine.Numbers.responseValue
#print axioms Machine.Numbers.decoded
#print axioms Machine.Numbers.decodedFit
#print axioms Machine.Numbers.headResponse
#print axioms Machine.Numbers.paddedSuffix
#print axioms Machine.Numbers.loaded
#print axioms Machine.IntegerStore.bitLength
#print axioms Machine.IntegerStore.headBits
#print axioms Machine.IntegerStore.tailBits
#print axioms Machine.IntegerStore.bigForm
#print axioms Machine.IntegerStore.msbStep
#print axioms Machine.IntegerStore.msbRead
#print axioms Machine.IntegerStore.littleBlock
#print axioms Machine.IntegerStore.collectStep
#print axioms Machine.IntegerStore.collectValue
#print axioms Machine.IntegerStore.littleRead
#print axioms Machine.IntegerStore.trunc
#print axioms Machine.IntegerStore.bigRead
#print axioms Machine.IntegerStore.signedResidue
#print axioms Machine.IntegerStore.interpret
#print axioms Machine.IntegerStore.bigRoundTrip
#print axioms Machine.IntegerStore.littleRoundTrip
#print axioms Machine.IntegerStore.valueRoundTrip
#print axioms Machine.IntegerStore.loadRoundTrip
#print axioms Machine.IntegerStore.writeRead
#print axioms Machine.IntegerStore.legalBits
#print axioms Machine.IntegerStore.fitsRecovered
#print axioms Machine.IntegerStore.recoverLow
#print axioms Machine.IntegerStore.fitRaw
#print axioms Machine.IntegerStore.readRaw
#print axioms Machine.IntegerStore.fitsRead
#print axioms Machine.IntegerStore.exactBits
#print axioms Machine.VarInteger.encodeLength
#print axioms Machine.VarInteger.prefixSize
#print axioms Machine.VarInteger.consume
#print axioms Machine.VarInteger.storeRead
#print axioms Machine.VarInteger.required
#print axioms Machine.VarInteger.selected
#print axioms Machine.VarInteger.compressed
#print axioms Machine.VarInteger.prefixRoundTrip
#print axioms Machine.VarInteger.complete
#print axioms Machine.VarInteger.normal
#print axioms Machine.VarInteger.normalizedRead
#print axioms Machine.VarInteger.readWritten
#print axioms Machine.VarInteger.enough
#print axioms Machine.VarInteger.precisely
#print axioms Machine.VarInteger.nonminimalZero

namespace Machine.Windows

-- Views use absolute, half-open coordinates. The list may hold bits or child references.
def view (s : Span) (xs : List α) := (xs.drop s.start).take s.size

structure Op where
  mode : Nat
  skip : Nat
  width : Nat

def select (o : Op) (xs : List α) :=
  match o.mode with
  | 0 => xs.take o.skip
  | 1 => xs.drop o.skip
  | 2 => xs.drop (xs.length-o.skip)
  | 3 => xs.take (xs.length-o.skip)
  | _ => (xs.drop o.skip).take o.width

theorem full (xs : List α) : view ⟨0,xs.length⟩ xs = xs := by simp [view]

theorem length (s : Span) (xs : List α) (h : s.stop ≤ xs.length) :
    (view s xs).length = s.size := by
  unfold Span.stop at h
  simp only [view,List.length_take,List.length_drop]
  omega

theorem initial (s : Span) (xs : List α) (n : Nat) (h : n ≤ s.size) :
    view (cut 0 s n 0) xs = (view s xs).take n := by
  simp only [view,cut,List.take_take,Nat.min_eq_left h]

theorem remainder (s : Span) (xs : List α) (n : Nat) :
    view (cut 1 s n 0) xs = (view s xs).drop n := by
  simp [view,cut,List.drop_take,List.drop_drop]

theorem join (s : Span) (xs : List α) (n : Nat) (h : n ≤ s.size) :
    view (cut 0 s n 0) xs ++ view (cut 1 s n 0) xs = view s xs := by
  rw [initial _ _ _ h,remainder,List.take_append_drop]

theorem middle (s : Span) (xs : List α) (n m : Nat) (h : n+m ≤ s.size) :
    view (cut 4 s n m) xs = ((view s xs).drop n).take m := by
  rw [← remainder,← initial _ _ _ (show m ≤ (cut 1 s n 0).size from by simp [cut];omega)]
  rfl

theorem lastPart (s : Span) (n : Nat) (h : n ≤ s.size) :
    cut 2 s n 0 = cut 1 s (s.size-n) 0 := by
  simp [cut,Span.stop];omega

theorem segment (o : Op) (s : Span) (xs : List α) (h : s.stop ≤ xs.length)
    (fits : o.skip + o.width ≤ s.size) :
    view (cut o.mode s o.skip o.width) xs = select o (view s xs) := by
  have small : o.skip ≤ s.size := by omega
  unfold select
  split
  · rename_i e; rw [e];exact initial s xs _ small
  · rename_i e; rw [e];exact remainder s xs _
  · rename_i e; rw [e,length _ _ h,← remainder,← lastPart _ _ small];rfl
  · rename_i e; rw [e,length _ _ h,← initial _ _ _ (by omega)];rfl
  · rw [← middle _ _ _ _ fits]
    unfold cut
    split <;> first | rfl | contradiction

def walk (s : Span) : List Op → Option Span
  | [] => some s
  | o :: ops =>
    if o.skip + o.width ≤ s.size then walk (cut o.mode s o.skip o.width) ops else none

def replay (xs : List α) : List Op → Option (List α)
  | [] => some xs
  | o :: ops =>
    if o.skip + o.width ≤ xs.length then replay (select o xs) ops else none

theorem interpretation (s : Span) (xs : List α) (h : s.stop ≤ xs.length) (ops : List Op) :
    (walk s ops).map (fun t => view t xs) = replay (view s xs) ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons o ops ih =>
    rw [walk,replay,length s xs h]
    split
    · rename_i fits
      rw [ih _ (Nat.le_trans (inside _ _ _ _ fits).2 h),segment o s xs h fits]
    · rfl

theorem bounded (s t : Span) (ops : List Op) (ok : walk s ops = some t) :
    s.start ≤ t.start ∧ t.stop ≤ s.stop := by
  induction ops generalizing s with
  | nil => simp [walk] at ok;subst t; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons o ops ih =>
    rw [walk] at ok
    split at ok
    · rename_i fits
      obtain ⟨a,b⟩ := inside s o.mode o.skip o.width fits
      obtain ⟨c,d⟩ := ih _ ok
      exact ⟨Nat.le_trans a c,Nat.le_trans d b⟩
    · contradiction

theorem append (s : Span) (a b : List Op) :
    walk s (a++b) = (walk s a).bind (fun t => walk t b) := by
  induction a generalizing s with
  | nil => rfl
  | cons o a ih =>
    rw [List.cons_append,walk,walk]
    split
    · exact ih _
    · rfl

theorem firstFault (s t : Span) (a b : List Op) (o : Op) (ok : walk s a = some t)
    (bad : t.size < o.skip+o.width) : walk s (a++o::b) = none := by
  rw [append,ok];simp [walk,Nat.not_le.mpr bad]

theorem collapse (s t : Span) (ops : List Op) (ok : walk s ops = some t) :
    let offset := t.start-s.start
    offset + t.size ≤ s.size ∧ walk s [⟨4,offset,t.size⟩] = some t := by
  obtain ⟨a,b⟩ := bounded s t ops ok
  unfold Span.stop at b
  have small : t.start-s.start + t.size ≤ s.size := by omega
  simp [walk,small,cut, Nat.add_sub_of_le a]

-- A decoded strict window action advances the two spans atomically. On split we
-- follow the remainder and prove the two output frames separately.
structure Pair where
  code : Nat
  x : Nat
  y : Nat
  z : Nat
  w : Nat

def Pair.bits (p : Pair) : Op := ⟨if p.code = 0x36 then 1 else p.code%16,p.x,p.z⟩
def Pair.refs (p : Pair) : Op := ⟨if p.code = 0x36 then 1 else p.code%16,p.y,p.w⟩

def strictMode (p : Pair) := p.code ≠ 0x37

theorem splitBoth (b r : Span) (x y : Nat) (hb : x ≤ b.size) (hr : y ≤ r.size)
    (xs : List α) (ys : List β) (k : Nat) (hk : k = 0x36 ∨ k = 0x37) :
    applyCut k b r x y 0 0 =
      (0,frame (cut 0 b x 0) (cut 0 r y 0) ++ frame (cut 1 b x 0) (cut 1 r y 0) ++
        (if k = 0x37 then [-1] else [])) ∧
    view (cut 0 b x 0) xs ++ view (cut 1 b x 0) xs = view b xs ∧
    view (cut 0 r y 0) ys ++ view (cut 1 r y 0) ys = view r ys :=
  ⟨by simp [applyCut,hb,hr,hk],join _ _ _ hb,join _ _ _ hr⟩

def advance (s : Span × Span) (p : Pair) :=
  let reply := applyCut p.code s.1 s.2 p.x p.y p.z p.w
  if reply.1 = 0 then
    some (cut p.bits.mode s.1 p.x p.z,cut p.refs.mode s.2 p.y p.w)
  else none

theorem strict (p : Pair) (h : strictMode p) (b r : Span) :
    advance (b,r) p = if p.x+p.z ≤ b.size ∧ p.y+p.w ≤ r.size then
      some (cut p.bits.mode b p.x p.z,cut p.refs.mode r p.y p.w) else none := by
  unfold strictMode at h
  simp only [advance,applyCut,ite_eq_right h]
  split <;> simp [h] <;> split <;> rfl

theorem reported (b r u v : Span) (p : Pair) (h : strictMode p)
    (ok : advance (b,r) p = some (u,v)) :
    applyCut p.code b r p.x p.y p.z p.w =
      (0,(if p.code = 0x36 then frame (cut 0 b p.x 0) (cut 0 r p.y 0) else []) ++ frame u v) := by
  rw [strict p h] at ok
  split at ok
  · rename_i fits
    simp only [Option.some.injEq,Prod.mk.injEq] at ok
    rw [← ok.1,← ok.2]
    unfold strictMode at h
    by_cases splitMode : p.code = 0x36
    · simp [applyCut,fits,splitMode,Pair.bits,Pair.refs,cut]
    · simp [applyCut,fits,splitMode,h,Pair.bits,Pair.refs]
  · contradiction

def chain (s : Span × Span) : List Pair → Option (Span × Span)
  | [] => some s
  | p::ps => (advance s p).bind (fun t => chain t ps)

theorem together (b r : Span) (ps : List Pair) (h : ∀ p ∈ ps, strictMode p) :
    chain (b,r) ps = (walk b (ps.map Pair.bits)).bind fun u =>
      (walk r (ps.map Pair.refs)).map fun v => (u,v) := by
  induction ps generalizing b r with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.forall_mem_cons] at h
    rw [chain,strict p h.1,List.map_cons,List.map_cons,walk,walk]
    by_cases x : p.x+p.z ≤ b.size
    · by_cases y : p.y+p.w ≤ r.size
      · simpa only [x,y,and_self,ite_true,Option.bind_some,List.map_cons,Pair.refs,Pair.bits]
          using ih (cut p.bits.mode b p.x p.z) (cut p.refs.mode r p.y p.w) h.2
      · simp [x,y,Pair.bits,Pair.refs]
    · simp [x,Pair.bits]

theorem contents (b r u v : Span) (ps : List Pair) (h : ∀ p ∈ ps, strictMode p)
    (xs : List α) (ys : List β) (hb : b.stop ≤ xs.length) (hr : r.stop ≤ ys.length)
    (ok : chain (b,r) ps = some (u,v)) :
    replay (view b xs) (ps.map Pair.bits) = some (view u xs) ∧
    replay (view r ys) (ps.map Pair.refs) = some (view v ys) := by
  rw [together b r ps h] at ok
  rw [← interpretation b xs hb,← interpretation r ys hr]
  cases ob : walk b (ps.map Pair.bits) <;> cases orf : walk r (ps.map Pair.refs) <;>
    simp [ob,orf] at ok ⊢
  simp [ok.1,ok.2]

end Machine.Windows

namespace Machine.Loads

open Windows

theorem agreesSplit (quiet : Bool) (n refs x : Nat) :
    split false quiet n refs x =
      applyCut (if quiet then 0x37 else 0x36) ⟨0,n⟩ ⟨0,refs⟩ x 0 0 0 := by
  by_cases h : x ≤ n
  · cases quiet <;> simp [split,applyCut,h,frame,cut,Span.stop,Nat.add_sub_of_le h]
  · cases quiet <;> simp [split,applyCut,h,frame,Span.stop]

theorem consumeViews (xs : List α) (ys : List β) (x : Nat) (h : x ≤ xs.length)
    (quiet : Bool) :
    let b : Span := ⟨0,xs.length⟩
    let r : Span := ⟨0,ys.length⟩
    split false quiet xs.length ys.length x =
      (0, frame (cut 0 b x 0) (cut 0 r 0 0) ++ frame (cut 1 b x 0) (cut 1 r 0 0) ++
        (if quiet then [-1] else [])) ∧
    view (cut 0 b x 0) xs = xs.take x ∧ view (cut 1 b x 0) xs = xs.drop x ∧
    view (cut 0 r 0 0) ys = [] ∧ view (cut 1 r 0 0) ys = ys := by
  simp only [initial ⟨0,xs.length⟩ xs x h,remainder,full]
  simp [split,h,frame,cut,Span.stop,Nat.add_sub_of_le h,view]

theorem sequential (b : Span) (x y : Nat) :
    walk b [⟨1,x,0⟩,⟨1,y,0⟩] = walk b [⟨1,x+y,0⟩] := by
  simp [walk,cut,Nat.add_assoc,Nat.sub_sub]
  split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

theorem takeTwice (b : Span) (xs : List α) (x y : Nat) (h : x+y ≤ b.size) :
    view (cut 0 b x 0) xs ++ view (cut 0 (cut 1 b x 0) y 0) xs =
      view (cut 0 b (x+y) 0) xs := by
  have hy : y ≤ (cut 1 b x 0).size := by simp [cut];omega
  rw [initial _ _ _ (by omega),initial _ _ _ hy,remainder,initial _ _ _ h]
  exact List.take_add.symm

theorem field (xs tail : List Nat) (s le : Bool) (w : Nat) (x : Int)
    (h : Bits.fits s w x) (aligned : le = true → w%8 = 0) (small : w ≤ 257)
    (r : Nat) :
    let data := xs ++ IntegerStore.bits le w x ++ tail
    let part := view (cut 1 ⟨0,data.length⟩ xs.length 0) data
    let read := Numbers.load le s false false w r part
    read.1 = 0 ∧ Numbers.response (read.2.take 33) = x := by
  simp only [remainder,full,List.append_assoc,List.drop_left]
  exact Numbers.loaded h small aligned tail r false false

end Machine.Loads

namespace Machine.Begins

open Windows

theorem consumed (pat xs : List Nat) (r : Nat) :
    (check false xs pat r).1 = 0 ↔
    pat.length ≤ xs.length ∧ view (cut 0 ⟨0,xs.length⟩ pat.length 0) xs = pat := by
  constructor
  · intro ok
    have h := (exact pat xs r).mp ok
    have len : pat.length ≤ xs.length := by
      have l := congrArg List.length h
      simp at l
      omega
    rw [initial _ _ _ len,full]
    exact ⟨len, (List.prefix_iff_eq_take.mp ⟨_,h⟩).symm⟩
  · rintro ⟨len,h⟩
    rw [initial _ _ _ len,full] at h
    apply (exact pat xs r).mpr
    rw [← h];simp [List.length_take,Nat.min_eq_left len]

theorem matchesLoad (quiet : Bool) (xs p : List Nat) (r : Nat)
    (hit : (check false xs p r).1 = 0) :
    check quiet xs p r =
      (0,(Loads.split false quiet xs.length r p.length).2.drop 4) := by
  have eq := (exact p xs r).mp hit
  have ok := List.isPrefixOf_iff_prefix.mpr (show p <+: xs from ⟨_,eq⟩)
  simp [check,ok,Loads.split,((consumed _ _ _).mp hit).1]

theorem two (p q xs : List Nat) (r : Nat) :
    (check false xs (p++q) r).1 = 0 ↔
      (check false xs p r).1 = 0 ∧ (check false (xs.drop p.length) q r).1 = 0 := by
  rw [exact,exact,exact,List.length_append,List.append_assoc,← List.drop_drop]
  constructor
  · intro h
    have eq := congrArg (List.drop p.length) h
    simp only [List.drop_left] at eq
    exact ⟨by rw [← eq];exact h,eq⟩
  · rintro ⟨a,b⟩
    rw [b,a]

def consume (xs : List Nat) (r : Nat) : List (List Nat) → Option (List Nat)
  | [] => some xs
  | p::ps =>
    if (check false xs p r).1 = 0 then consume (xs.drop p.length) r ps else none

theorem sequence (xs : List Nat) (r : Nat) (ps : List (List Nat)) :
    consume xs r ps =
      if (check false xs ps.flatten r).1 = 0 then some (xs.drop ps.flatten.length) else none := by
  induction ps generalizing xs with
  | nil => simp [consume,check]
  | cons p ps ih =>
    simp only [consume,List.flatten_cons,two,List.length_append]
    split
    · rename_i hit
      rw [ih,List.drop_drop]
      simp [hit]
    · rename_i miss
      simp [miss]

theorem allMatched (xs tail : List Nat) (r : Nat) (ps : List (List Nat)) :
    consume xs r ps = some tail ↔ ps.flatten ++ tail = xs := by
  rw [sequence]
  constructor
  · split
    · rename_i ok
      intro h
      rw [← Option.some.inj h]
      exact (exact _ _ _).mp ok
    · simp
  · rintro rfl
    simp [matching]

theorem integer (ps : List (List Nat)) {s le : Bool} {w : Nat} {x : Int}
    (h : Bits.fits s w x) (aligned : le = true → w%8 = 0) (limit : w ≤ 257)
    (r : Nat) (tail : List Nat) :
    let xs := ps.flatten ++ (IntegerStore.bits le w x ++ tail)
    let load := fun bs => Numbers.load le s false false w r bs
    (consume xs r ps).map (fun bs => Numbers.response ((load bs).2.take 33)) = some x := by
  dsimp only
  rw [(allMatched _ _ r ps).mpr rfl,Option.map_some]
  exact congrArg some (Numbers.loaded h limit aligned tail r false false).2

theorem padStep (n : Nat) : List.replicate (n+1) 0 = List.replicate n 0 ++ [0] := by
  simpa using congrArg List.reverse (List.replicate_succ (n := n) (a := 0))

theorem classify (xs : List Nat) (h : Numbers.binary xs) :
    xs = List.replicate xs.length 0 ∨ ∃ n, xs = unpad xs ++ [1] ++ List.replicate n 0 := by
  generalize eq : xs.reverse = ys
  rw [show xs = ys.reverse from by rw [← eq,List.reverse_reverse]] at h ⊢
  clear eq xs
  induction ys with
  | nil => left; rfl
  | cons b ys ih =>
    rw [List.reverse_cons] at h ⊢
    let xs := ys.reverse
    have hb : b < 2 := h _ (by simp)
    have old := ih fun a ha => h a (by simp [ha])
    have separate : b = 0 ∨ b = 1 := by omega
    rcases separate with rfl | rfl
    · have eq : unpad (xs ++ [0]) = unpad xs := by simp [unpad]
      rcases old with zero | ⟨n,pad⟩
      · left
        simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
        rw [padStep, ← zero]
      · right
        refine ⟨n+1,?_⟩
        rw [eq,padStep,← List.append_assoc,← pad]
    · right
      exact ⟨0,by simp [unpad]⟩

theorem emptyOrShorter (xs : List Nat) (h : Numbers.binary xs) (nonempty : xs ≠ []) :
    (unpad xs).length < xs.length := by
  rcases classify xs h with eq | ⟨n,eq⟩
  · have short := congrArg unpad eq
    rw [zeros] at short
    rw [short]
    exact List.length_pos_iff.mpr nonempty
  · have shorter := congrArg List.length eq
    simp at shorter
    omega

theorem allImmediate (xs raw : List Nat) (r n : Nat) (q : Bool)
    (h : Numbers.binary raw) (len : raw.length = 8*n+3) :
    (raw = List.replicate (8*n+3) 0 ∧
      step true q n 2 0 r xs raw = check q xs [] r) ∨
    ∃ z, raw = unpad raw ++ [1] ++ List.replicate z 0 ∧
      step true q n 2 0 r xs raw = step false q 0 2 2 r xs (unpad raw) := by
  rcases classify raw h with eq | ⟨z,eq⟩
  · left
    rw [len] at eq
    simp [step,eq,zeros]
  · right
    exact ⟨z,eq,by simp [step,len]⟩

end Machine.Begins

#print axioms Machine.Windows.full
#print axioms Machine.Windows.length
#print axioms Machine.Windows.initial
#print axioms Machine.Windows.remainder
#print axioms Machine.Windows.join
#print axioms Machine.Windows.middle
#print axioms Machine.Windows.lastPart
#print axioms Machine.Windows.segment
#print axioms Machine.Windows.interpretation
#print axioms Machine.Windows.bounded
#print axioms Machine.Windows.append
#print axioms Machine.Windows.firstFault
#print axioms Machine.Windows.collapse
#print axioms Machine.Windows.splitBoth
#print axioms Machine.Windows.strict
#print axioms Machine.Windows.reported
#print axioms Machine.Windows.together
#print axioms Machine.Windows.contents
#print axioms Machine.Loads.agreesSplit
#print axioms Machine.Loads.consumeViews
#print axioms Machine.Loads.sequential
#print axioms Machine.Loads.takeTwice
#print axioms Machine.Loads.field
#print axioms Machine.Begins.consumed
#print axioms Machine.Begins.matchesLoad
#print axioms Machine.Begins.two
#print axioms Machine.Begins.sequence
#print axioms Machine.Begins.allMatched
#print axioms Machine.Begins.integer
#print axioms Machine.Begins.padStep
#print axioms Machine.Begins.classify
#print axioms Machine.Begins.emptyOrShorter
#print axioms Machine.Begins.allImmediate

namespace Machine.Slices

-- Strict prefix and suffix comparisons use the same nonempty extension.
theorem extension (a b : List Nat) (proper : Bool) :
    edge proper a b ↔ ∃ t, a ++ t = b ∧ (proper = true → t ≠ []) := by
  simp only [edge,Bool.and_eq_true,List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨⟨t,rfl⟩,p⟩
    exact ⟨t,rfl,fun h hz => by simp [h,hz] at p⟩
  · rintro ⟨t,rfl,p⟩
    refine ⟨List.prefix_append _ _,?_⟩
    cases proper
    · rfl
    · simpa using List.length_pos_iff.mpr (p rfl)

theorem trailing (a b : List Nat) (proper : Bool) :
    edge proper a.reverse b.reverse ↔ ∃ t, t ++ a = b ∧ (proper = true → t ≠ []) := by
  rw [extension]
  constructor
  · rintro ⟨t,h,p⟩
    exact ⟨t.reverse,by simpa using congrArg List.reverse h,by simpa using p⟩
  · rintro ⟨t,rfl,p⟩
    exact ⟨t.reverse,by simp,by simpa using p⟩

theorem trans (a b c : List Nat) (p q : Bool)
    (x : edge p a b) (y : edge q b c) : edge (p||q) a c := by
  obtain ⟨u,rfl,hu⟩ := (extension _ _ _).mp x
  obtain ⟨v,rfl,hv⟩ := (extension _ _ _).mp y
  refine (extension _ _ _).mpr ⟨u++v,by simp,?_⟩
  simp
  grind

theorem both (a b : List Nat) : edge false a b ∧ edge false b a ↔ a = b := by
  simp only [edge,Bool.and_eq_true,List.isPrefixOf_iff_prefix]
  simp
  constructor
  · rintro ⟨⟨x,rfl⟩,⟨y,h⟩⟩
    have n := congrArg List.length h
    simp at n
    simp [n.1]
  · rintro rfl
    simp

theorem comparable (a b xs : List Nat) (x : edge false a xs) (y : edge false b xs)
    (l : a.length ≤ b.length) : edge false a b := by
  simp [edge,List.isPrefixOf_iff_prefix,List.prefix_iff_eq_take] at *
  exact x.trans (by rw [y,List.take_take,Nat.min_eq_left l])

theorem strictCheck (a b : List Nat) (r : Nat) :
    edge false a b ↔ (Begins.check false b a r).1 = 0 := by
  simp [Begins.check,edge]
  split <;> simp_all

theorem small (a b : List Nat) :
    a < b ↔ edge true a b ∨
      ∃ (i : Nat) (h₁ : i < a.length) (h₂ : i < b.length),
        (∀ (j : Nat) (_ : j < i), a[j] = b[j]) ∧ a[i] < b[i] := by
  simp [List.lt_iff_exists,edge,List.isPrefixOf_iff_prefix,List.prefix_iff_eq_take]

theorem compareSmall (x y : List Nat) (r : Nat) : eval 4 r x y = -1 ↔ x < y := by
  simp [eval];split <;> simp_all <;> split <;> decide

theorem order (x y : List Nat) :
    (x < y ∧ ¬ y < x ∧ x ≠ y) ∨ x = y ∨ (y < x ∧ ¬ x < y ∧ x ≠ y) := by
  induction x generalizing y with
  | nil => cases y <;> simp
  | cons a xs ih =>
    cases y with
    | nil => simp
    | cons b ys =>
      simp only [List.cons_lt_cons_iff,List.cons.injEq]
      specialize ih ys
      grind

theorem never (x : List Nat) : ¬ x < x := by
  induction x with
  | nil => simp
  | cons a xs ih => simp [ih]

theorem compareEqual (x y : List Nat) (r : Nat) : eval 4 r x y = 0 ↔ x = y := by
  rcases order x y with ⟨lt,_,ne⟩ | rfl | ⟨gt,nlt,ne⟩
  · simp [eval,lt,ne]
  · simp [eval,never]
  · simp [eval,nlt,gt,ne]

theorem compareSwap (x y : List Nat) (r : Nat) :
    eval 4 r x y = - eval 4 r y x := by
  rcases order x y with ⟨lt,ngt,_⟩ | rfl | ⟨gt,nlt,_⟩
  · simp [eval,lt,ngt]
  · simp [eval,never]
  · simp [eval,nlt,gt]

theorem sameBits (x y : List Nat) (r : Nat) :
    eval 5 r x y = -1 ↔ eval 4 r x y = 0 := by
  rw [compareEqual];simp [eval,flag]

theorem common (x y z : List Nat) (r : Nat) :
    eval 4 r (z++x) (z++y) = eval 4 r x y := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    simp only [List.cons_append]
    rw [← ih]
    simp [eval]

theorem firstDifference (z xs ys : List Nat) (r a b : Nat) (diff : a ≠ b) :
    eval 4 r (z++(a::xs)) (z++(b::ys)) = if a < b then -1 else 1 := by
  rw [common]
  by_cases h : a < b
  · simp [eval,List.cons_lt_cons_iff,h]
  · have gt : b < a := by omega
    simp [eval,List.cons_lt_cons_iff,h,diff,gt]

theorem shorter (xs z : List Nat) (r : Nat) (extra : z ≠ []) :
    eval 4 r xs (xs++z) = -1 := by
  rw [compareSmall,small]
  exact Or.inl ((extension _ _ _).mpr ⟨z,rfl,fun _ => extra⟩)

theorem prefixOps (x y : List Nat) (r : Nat) :
    eval 8 r x y = flag (edge false x y) ∧ eval 9 r x y = flag (edge false y x) ∧
    eval 10 r x y = flag (edge true x y) ∧ eval 11 r x y = flag (edge true y x) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem suffixOps (x y : List Nat) (r : Nat) :
    eval 12 r x y = flag (edge false x.reverse y.reverse) ∧
    eval 13 r x y = flag (edge false y.reverse x.reverse) ∧
    eval 14 r x y = flag (edge true x.reverse y.reverse) ∧
    eval 15 r x y = flag (edge true y.reverse x.reverse) := ⟨rfl,rfl,rfl,rfl⟩

theorem highest (x y : List Nat) (r : Nat) :
    eval 3 r x y = -1 ↔ ∃ z, y = 1::z := by
  cases y with
  | nil => simp [eval,flag]
  | cons a ys => simp [eval,flag]

theorem ignoresRefs (a b : List Nat) (r s k : Nat) (h : 3 ≤ k) :
    step k 2 2 r a b = step k 2 2 s a b := by
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ 1 := by omega
  have h2 : k ≠ 2 := by omega
  simp [step,eval,h0,h1,h2]

open Numbers

theorem digit (x : Nat) (xs : List Nat) : big (x::xs) = x*2^xs.length + big xs := by
  rw [← List.singleton_append,bigAppend]
  simp [big]

theorem numeric (x y : List Nat) (bx : binary x) (by' : binary y) (l : x.length = y.length) :
    x < y ↔ big x < big y := by
  induction x generalizing y with
  | nil =>
    have hy : y = [] := by simpa using l.symm
    subst y
    simp
  | cons a xs ih =>
    cases y with
    | nil => simp at l
    | cons b ys =>
      have u : a < 2 := bx a (by simp)
      have v : b < 2 := by' b (by simp)
      have hx : binary xs := fun c hc => bx c (by simp [hc])
      have hy : binary ys := fun c hc => by' c (by simp [hc])
      simp only [List.length_cons,Nat.succ.injEq] at l
      rw [List.cons_lt_cons_iff,digit,digit,l,ih ys hx hy l]
      have lx := bigBound _ hx
      have ly := bigBound _ hy
      rw [l] at lx
      have a' : a = 0 ∨ a = 1 := by omega
      have b' : b = 0 ∨ b = 1 := by omega
      rcases a' with rfl|rfl <;> rcases b' with rfl|rfl <;> simp <;> omega

theorem ranked (x y : List Nat) (r : Nat) (bx : binary x) (by' : binary y)
    (l : x.length = y.length) :
    eval 4 r x y = if big x < big y then -1 else if big y < big x then 1 else 0 := by
  simp [eval,numeric x y bx by' l,numeric y x by' bx l.symm]

end Machine.Slices

namespace Machine.Reads

theorem stopped (b : Nat) (xs : List Nat) :
    (xs.drop (leading b xs)).head? ≠ some b := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
    by_cases h : c = b
    · subst c
      simpa [leading] using ih
    · simp [leading,h]

theorem threshold (b : Nat) (xs : List Nat) (n : Nat) :
    n ≤ leading b xs ↔ List.replicate n b <+: xs := by
  induction xs generalizing n with
  | nil => cases n <;> simp [leading]
  | cons c xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      by_cases h : c = b
      · subst c
        simp [leading,List.replicate_succ,← ih]
      · simp [leading,h,List.replicate_succ,Ne.symm h]

theorem greatest (b : Nat) (xs : List Nat) (n : Nat) :
    n = leading b xs ↔ List.replicate n b <+: xs ∧ ¬ List.replicate (n+1) b <+: xs := by
  rw [← threshold,← threshold];omega

theorem suffix (b : Nat) (xs : List Nat) (n : Nat) :
    n ≤ leading b xs.reverse ↔ ∃ t, t ++ List.replicate n b = xs := by
  rw [threshold]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t.reverse,by simpa using congrArg List.reverse h⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t.reverse,by simp⟩

theorem scan (x xs : List Nat) (r : Nat) :
    Slices.eval 16 r x xs = Int.ofNat (leading 0 xs) ∧
    Slices.eval 17 r x xs = Int.ofNat (leading 1 xs) ∧
    Slices.eval 18 r x xs = Int.ofNat (leading 0 xs.reverse) ∧
    Slices.eval 19 r x xs = Int.ofNat (leading 1 xs.reverse) := ⟨rfl,rfl,rfl,rfl⟩

theorem projected (xs : List Nat) (b r : Nat) :
    run b r xs =
      (0,Int.ofNat (leading b xs) ::
        (Begins.check false xs (List.replicate (leading b xs) b) r).2) := by
  have ok := List.isPrefixOf_iff_prefix.mpr ((threshold b xs _).mp (Nat.le_refl _))
  simp [run,Begins.check,ok]

theorem noFurtherRun (xs : List Nat) (b : Nat) : leading b (xs.drop (leading b xs)) = 0 := by
  have stop := stopped b xs
  cases h : xs.drop (leading b xs) with
  | nil => rfl
  | cons c cs =>
    rw [h] at stop
    simp at stop
    simp [leading,stop]

theorem continuation (xs ys : List Nat) (b : Nat) :
    leading b (xs ++ ys) =
      if leading b xs = xs.length then xs.length + leading b ys else leading b xs := by
  induction xs with
  | nil => simp [leading]
  | cons a xs ih =>
    by_cases h : a = b
    · subst a
      simp [leading] at ih ⊢
      rw [ih]
      split <;> simp_all <;> omega
    · simp [leading,h]

-- Resolve the output slot against the current child list, preserving
-- multiplicity even for equal children and repeated references.
def resolve (children : List α) (result : Nat × List Int) : Option α :=
  match result with
  | (0,i::_) => if i < 0 then none else children[i.toNat]?
  | _ => none

theorem indexed (children : List α) (i n : Nat) :
    resolve children (reference false i children.length n) = children[i]? := by
  by_cases h : i < children.length
  · rw [preload _ _ _ h]
    simp [resolve];omega
  · rw [shortage _ _ _ _ (by omega),List.getElem?_eq_none (by omega)]
    rfl

theorem selected (xs : List Nat) (children : List α) (i : Nat) (h : i < 4) :
    resolve children (step (0x4c+i) 2 0 children.length xs) = children[i]? ∧
    resolve children (step 0x48 2 (3+i) children.length xs) = children[i]? := by
  rw [fixedIndex _ _ _ h]
  have eq : step 0x48 2 (3+i) children.length xs = reference false i children.length xs.length := by
    have ht : Capacity.arg (3+i) 3 = 0 := by unfold Capacity.arg;split <;> first | omega | split <;> omega
    simp [step,ht]
  simp [eq,indexed]

theorem firstRef (xs : List Nat) (children : List α) :
    resolve children (step 0xd4 2 0 children.length xs) = children.head? := by
  cases children with
  | nil => rfl
  | cons c cs => rfl

def pop (xs : List Nat) (children : List α) : Option (α × List α) := do
  let result := step 0xd4 2 0 children.length xs
  let c ← resolve children result
  match result.2 with
  | [_,0,b,i,r] =>
    if b = Int.ofNat xs.length ∧ r = Int.ofNat children.length ∧ i ≥ 0 then
      some (c,children.drop i.toNat)
    else none
  | _ => none

theorem popNonempty (xs : List Nat) (c : α) (cs : List α) :
    pop xs (c::cs) = some (c,cs) := by
  simp only [pop,firstRef]
  simp [consume]

theorem popEmpty (xs : List Nat) : pop xs ([] : List α) = none := by rfl

def fetch (xs : List Nat) (children : List α) : Nat → Option (List α × List α)
  | 0 => some ([],children)
  | n+1 => do
    let (c,tail) ← pop xs children
    let (done,rest) ← fetch xs tail n
    return (c::done,rest)

theorem partition (xs : List Nat) (cs : List α) (n : Nat) :
    fetch xs cs n = if n ≤ cs.length then some (cs.take n,cs.drop n) else none := by
  induction n generalizing cs with
  | zero => simp [fetch]
  | succ n ih =>
    rw [fetch]
    cases cs with
    | nil => simp [popEmpty]
    | cons c cs =>
      by_cases h : n ≤ cs.length <;> simp [popNonempty,ih,h]

theorem allRefs (xs : List Nat) (cs : List α) :
    fetch xs cs cs.length = some (cs,[]) ∧ fetch xs cs (cs.length+1) = none := by
  simp [partition]

theorem afterFetch (xs : List Nat) (cs done rest : List α) (n i : Nat)
    (h : i < 4) (ok : fetch xs cs n = some (done,rest)) :
    resolve rest (step 0x48 2 (3+i) rest.length xs) = cs[n+i]? := by
  rw [partition] at ok
  split at ok
  · simp at ok
    rw [(selected _ _ _ h).2,← ok.2,List.getElem?_drop]
  · contradiction

theorem joined (xs : List Nat) (cs done rest : List α) (n : Nat)
    (ok : fetch xs cs n = some (done,rest)) : done ++ rest = cs ∧ done.length = n := by
  rw [partition] at ok
  split at ok
  · rename_i fit
    simp at ok
    rw [← ok.1,← ok.2]
    simp [Nat.min_eq_left fit]
  · contradiction

end Machine.Reads

#print axioms Machine.Slices.extension
#print axioms Machine.Slices.trailing
#print axioms Machine.Slices.trans
#print axioms Machine.Slices.both
#print axioms Machine.Slices.comparable
#print axioms Machine.Slices.strictCheck
#print axioms Machine.Slices.small
#print axioms Machine.Slices.compareSmall
#print axioms Machine.Slices.order
#print axioms Machine.Slices.never
#print axioms Machine.Slices.compareEqual
#print axioms Machine.Slices.compareSwap
#print axioms Machine.Slices.sameBits
#print axioms Machine.Slices.common
#print axioms Machine.Slices.firstDifference
#print axioms Machine.Slices.shorter
#print axioms Machine.Slices.prefixOps
#print axioms Machine.Slices.suffixOps
#print axioms Machine.Slices.highest
#print axioms Machine.Slices.ignoresRefs
#print axioms Machine.Slices.digit
#print axioms Machine.Slices.numeric
#print axioms Machine.Slices.ranked
#print axioms Machine.Reads.stopped
#print axioms Machine.Reads.threshold
#print axioms Machine.Reads.greatest
#print axioms Machine.Reads.suffix
#print axioms Machine.Reads.scan
#print axioms Machine.Reads.projected
#print axioms Machine.Reads.noFurtherRun
#print axioms Machine.Reads.continuation
#print axioms Machine.Reads.indexed
#print axioms Machine.Reads.selected
#print axioms Machine.Reads.firstRef
#print axioms Machine.Reads.popNonempty
#print axioms Machine.Reads.popEmpty
#print axioms Machine.Reads.partition
#print axioms Machine.Reads.allRefs
#print axioms Machine.Reads.afterFetch
#print axioms Machine.Reads.joined

namespace Machine.Compound

-- Concrete, top-first execution. Exchange reads both values before either
-- write. POP i writes the old top at i and then discards the top.
def perform (xs : List α) (s : Shuffle) (h : need s ≤ xs.length) : List α :=
  match s with
  | .nop => xs
  | .push i => xs[i]'(by simp [need] at h;omega) :: xs
  | .pop i => (xs.set i (xs[0]'(by simp [need] at h;omega))).tail
  | .exchange a b =>
    let x := xs[a]'(by simp [need] at h;omega)
    let y := xs[b]'(by simp [need] at h;omega)
    (xs.set b x).set a y

def execute (xs : List α) : List Shuffle → Option (List α)
  | [] => some xs
  | s :: ss => if h : need s ≤ xs.length then execute (perform xs s h) ss else none

theorem size (xs : List α) (s : Shuffle) (h : need s ≤ xs.length) :
    (perform xs s h).length = width s xs.length := by
  cases s <;> simp [perform,width]

theorem atSlot (xs : List α) (s : Shuffle) (h : need s ≤ xs.length)
    (i : Nat) (ok : i < width s xs.length) :
    (perform xs s h)[i]? = xs[slot s i]? := by
  cases s with
  | nop => rfl
  | push k =>
    cases i with
    | zero =>
      simp only [perform,List.getElem?_cons_zero,slot,ite_true]
      rw [List.getElem?_eq_getElem (by simp [need] at h;omega)]
    | succ j => rfl
  | pop k =>
    simp only [perform,List.getElem?_tail,List.getElem?_set,slot]
    by_cases eq : k = i+1
    · subst k
      simp [need] at h
      simp [show i+1 < xs.length from by omega,List.getElem?_eq_getElem (show 0 < xs.length from by omega)]
    · simp [eq,Ne.symm eq]
  | exchange a b =>
    have ha : a < xs.length := by simp [need] at h;omega
    have hb : b < xs.length := by simp [need] at h;omega
    simp only [perform,slot,List.getElem?_set,List.length_set,ha,hb,ite_true]
    by_cases eq : i = a
    · subst i; simp [List.getElem?_eq_getElem hb]
    · by_cases e : i = b
      · subst i;simp [eq,Ne.symm eq,List.getElem?_eq_getElem ha]
      · simp [eq,e,Ne.symm eq,Ne.symm e]

def values (xs : List α) (out : List Nat) := out.map (fun i => xs[i]?)

def wrap (xs : List α) := xs.map some

theorem identity (xs : List α) : values xs (List.range xs.length) = wrap xs := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < xs.length
  · simp [values,wrap,List.getElem?_map,List.getElem?_range h,List.getElem?_eq_getElem h]
  · simp [values,wrap,List.getElem?_eq_none (Nat.le_of_not_gt h),
      List.getElem?_eq_none (show (List.range xs.length).length ≤ i from by simp;omega)]

theorem injective (xs ys : List α) (h : wrap xs = wrap ys) : xs = ys := by
  simpa [wrap] using congrArg (List.filterMap id) h

theorem transport (xs : List α) (s : Shuffle) (h : need s ≤ xs.length) (out : List Nat)
    (ok : ∀ j ∈ out, j < width s xs.length) :
    values xs (out.map (slot s)) = values (perform xs s h) out := by
  rw [values,values,List.map_map,List.map_eq_map_iff]
  exact fun j hj => (atSlot xs s h j (ok j hj)).symm

theorem correspondence (xs : List α) (ss : List Shuffle) :
    (execute xs ss).map wrap = (sources ss xs.length).map (values xs) := by
  induction ss generalizing xs with
  | nil => simp [execute,sources,identity]
  | cons s ss ih =>
    rw [execute,sources]
    by_cases h : need s ≤ xs.length
    · rw [dite_eq_left h,ite_eq_left h,ih,size]
      cases eq : sources ss (width s xs.length) with
      | none => rfl
      | some out =>
        simp [transport xs s h out (allWithin _ _ _ eq)]
    · simp [h]

theorem fails (xs : List α) (ss : List Shuffle) :
    execute xs ss = none ↔ sources ss xs.length = none := by
  have h := correspondence xs ss
  cases e : execute xs ss <;> cases r : sources ss xs.length <;> simp [e,r] at h ⊢

theorem forward (xs : List α) (ss : List Shuffle) (out : List Nat)
    (ok : sources ss xs.length = some out) :
    ∃ ys, execute xs ss = some ys ∧ wrap ys = values xs out := by
  have h := correspondence xs ss
  cases e : execute xs ss <;> simp [e,ok] at h ⊢
  exact h

theorem backward (xs ys : List α) (ss : List Shuffle)
    (ok : execute xs ss = some ys) :
    ∃ out, sources ss xs.length = some out ∧ wrap ys = values xs out := by
  have h := correspondence xs ss
  cases r : sources ss xs.length <;> simp [ok,r] at h ⊢
  exact h

theorem iffResult (xs ys : List α) (ss : List Shuffle) :
    execute xs ss = some ys ↔
      ∃ out, sources ss xs.length = some out ∧ wrap ys = values xs out := by
  refine ⟨backward _ _ _,?_⟩
  rintro ⟨out,eq,h⟩
  obtain ⟨zs,ok,matchZ⟩ := forward _ _ _ eq
  rw [injective _ _ (h.trans matchZ.symm)]
  exact ok

theorem labels (n : Nat) (ss : List Shuffle) :
    execute (List.range n) ss = sources ss n := by
  cases e : sources ss n with
  | none => rw [fails,List.length_range,e]
  | some out =>
    rw [iffResult]
    refine ⟨out,by rw [List.length_range,e],?_⟩
    rw [values,wrap,List.map_eq_map_iff]
    exact fun j hj => (List.getElem?_range (allWithin _ _ _ e j hj)).symm

theorem append (xs : List α) (a b : List Shuffle) :
    execute xs (a++b) = (execute xs a).bind fun ys => execute ys b := by
  induction a generalizing xs with
  | nil => rfl
  | cons s ss ih =>
    rw [List.cons_append,execute,execute]
    split
    · exact ih _
    · rfl

theorem reject (xs ys : List α) (a b : List Shuffle) (s : Shuffle)
    (ok : execute xs a = some ys) (bad : ys.length < need s) :
    execute xs (a++s::b) = none := by
  rw [append,ok,Option.bind_some,execute,dite_eq_right (Nat.not_le.mpr bad)]

theorem sameSource (xs : List α) (a b : List Shuffle)
    (eq : sources a xs.length = sources b xs.length) : execute xs a = execute xs b := by
  have h := correspondence xs a
  rw [eq,← correspondence] at h
  cases ha : execute xs a <;> cases hb : execute xs b <;> simp [ha,hb] at h ⊢
  exact injective _ _ h

theorem universal (n : Nat) (a b : List Shuffle) :
    sources a n = sources b n ↔
      ∀ xs : List Nat, xs.length = n → execute xs a = execute xs b := by
  constructor
  · exact fun h xs l => sameSource xs a b (by rw [l,h])
  · intro h
    simpa only [labels] using h (List.range n) List.length_range

-- Preserve the stack only on success. Native entry/return and exception
-- charges belong to a single isolated opcode, not to each internal shuffle.
def metered (cost gas : Nat) (ops : Option (List Shuffle)) (xs : List α) :
    Nat × Nat × Option (List α) :=
  if gas < cost then (14,cost,none)
  else
    match ops.bind (execute xs) with
    | none => if gas < cost+50 then (14,cost+50,none)
              else (if ops.isSome then 2 else 6,cost+50,none)
    | some ys => if gas < cost+5 then (14,cost+5,none) else (0,cost+5,some ys)

theorem entry (xs : List α) (cost g : Nat) (ops : Option (List Shuffle)) (h : g < cost) :
    metered cost g ops xs = (14,cost,none) := by simp [metered,h]

theorem badOperand (xs : List α) (cost g : Nat) (h : cost ≤ g) :
    metered cost g none xs =
      (if g < cost+50 then 14 else 6,cost+50,none) := by
  simp [metered,Nat.not_lt.mpr h]
  split <;> rfl

theorem short (xs : List α) (cost g : Nat) (h : cost ≤ g)
    (ss : List Shuffle) (bad : execute xs ss = none) :
    metered cost g (some ss) xs =
      (if g < cost+50 then 14 else 2,cost+50,none) := by
  simp [metered,Nat.not_lt.mpr h,bad]
  split <;> rfl

theorem noReturn (xs ys : List α) (cost g : Nat) (h : cost ≤ g) (budget : g < cost+5)
    (ss : List Shuffle) (ok : execute xs ss = some ys) :
    metered cost g (some ss) xs = (14,cost+5,none) := by
  simp [metered,Nat.not_lt.mpr h,budget,ok]

theorem paid (xs : List α) (cost g : Nat) (ops : Option (List Shuffle)) :
    (metered cost g ops xs).1 = 0 ↔ cost+5 ≤ g ∧ (ops.bind (execute xs)).isSome := by
  unfold metered
  cases ops.bind (execute xs) <;> simp <;> repeat' first | omega | split | simp_all

theorem exactly (xs ys : List α) (cost g : Nat) (ops : Option (List Shuffle)) :
    (metered cost g ops xs).2.2 = some ys ↔
      cost+5 ≤ g ∧ (ops.bind (execute xs)) = some ys := by
  unfold metered
  cases ops.bind (execute xs) <;> simp <;> repeat' first | omega | split | simp_all

def receipt (t : Nat × Nat × Option (List Nat)) : Nat × Nat × List Nat :=
  (t.1,t.2.1,t.2.2.getD (if t.1 = 14 then [t.2.1] else [0]))

theorem multiple (op arg n g : Nat) :
    receipt (metered (baseGas op) g (plan op arg) (List.range n)) = compound op arg n g := by
  unfold compound metered
  cases h : plan op arg with
  | none => simp;split <;> first | rfl | split <;> rfl
  | some ss =>
    dsimp only
    cases e : sources ss n <;> simp [labels,e] <;> split <;> first | rfl | split <;> rfl

def plain (xs : List α) (result : Nat × Nat × List Nat) :=
  if result.1 = 0 then some (values xs result.2.2) else none

theorem generic (xs : List α) (ops : Option (List Shuffle)) (cost g : Nat) :
    let t := metered cost g ops xs
    let z := receipt (metered cost g ops (List.range xs.length))
    t.1 = z.1 ∧ t.2.1 = z.2.1 ∧ t.2.2.map wrap = plain xs z := by
  cases ops with
  | none =>
    simp [receipt,metered,plain]
    repeat' first | rfl | simp_all | split
  | some ss =>
    have h := correspondence xs ss
    cases e : execute xs ss <;> cases r : sources ss xs.length <;> simp [e,r] at h
    · simp [metered,labels,e,r,plain,receipt]
      repeat' first | rfl | simp_all | split
    · simp [metered,labels,e,r,plain,receipt]
      repeat' first | rfl | simp_all | split

theorem compoundValues (xs : List α) (op arg g : Nat) :
    let t := metered (baseGas op) g (plan op arg) xs
    let z := compound op arg xs.length g
    t.1 = z.1 ∧ t.2.1 = z.2.1 ∧ t.2.2.map wrap = plain xs z := by
  simpa only [multiple] using generic xs (plan op arg) (baseGas op) g

theorem concrete (xs ys : List α) (op arg g : Nat) :
    let z := compound op arg xs.length g
    (metered (baseGas op) g (plan op arg) xs).2.2 = some ys ↔
      z.1 = 0 ∧ wrap ys = values xs z.2.2 := by
  have eq := (compoundValues xs op arg g).2.2
  unfold plain at eq
  dsimp only
  cases e : (metered (baseGas op) g (plan op arg) xs).2.2 <;> rw [e] at eq <;> split at eq
  · contradiction
  · rename_i h;simp [h]
  · rename_i zs h
    simp at eq
    simp [h,← eq]
    exact ⟨fun e => by rw [e],fun e => injective _ _ e.symm⟩
  · contradiction

-- Minimum starting depth for a decoded plan. POP needs one additional
-- input before its successor. PUSH supplies one of the required inputs.
def required : List Shuffle → Nat
  | [] => 0
  | s :: ss => max (need s) (match s with
    | .push _ => required ss - 1
    | .pop _ => required ss + 1
    | _ => required ss)

theorem depth (n : Nat) (ss : List Shuffle) :
    (sources ss n).isSome ↔ required ss ≤ n := by
  induction ss generalizing n with
  | nil => simp [sources,required]
  | cons s ss ih =>
    by_cases h : need s ≤ n
    · rw [sources,ite_eq_left h,Option.isSome_map,ih]
      cases s <;> simp [required,width,need,Nat.max_le] at * <;> omega
    · rw [sources,ite_eq_right h]
      cases s <;> simp [required,Nat.max_le,h]

theorem admitted (xs : List α) (ss : List Shuffle) :
    (execute xs ss).isSome ↔ required ss ≤ xs.length := by
  rw [← depth]
  have eq := fails xs ss
  cases e : execute xs ss <;> cases h : sources ss xs.length <;> simp [e,h] at eq ⊢

theorem depthAndGas (xs : List α) (ss : List Shuffle) (cost g : Nat) :
    (metered cost g (some ss) xs).1 = 0 ↔ cost+5 ≤ g ∧ required ss ≤ xs.length := by
  rw [paid,Option.bind_some,admitted]

theorem compoundAccepted (op arg n g : Nat) :
    (compound op arg n g).1 = 0 ↔ baseGas op + 5 ≤ g ∧
      ∃ ss, plan op arg = some ss ∧ required ss ≤ n := by
  rw [← multiple]
  unfold receipt
  cases h : plan op arg with
  | none => simp [paid]
  | some ss => simp [depthAndGas]

theorem appended (xs tail : List α) (s : Shuffle) (h : need s ≤ xs.length) :
    perform (xs++tail) s (by simp;omega) = perform xs s h ++ tail := by
  cases s with
  | nop => rfl
  | push i =>
    have used : i < xs.length := h
    simp [perform,List.getElem_append_left used]
  | exchange a b =>
    have x : a < xs.length := by simp [need] at h;omega
    have y : b < xs.length := by simp [need] at h;omega
    simp [perform,List.getElem_append_left x,List.getElem_append_left y,
      List.set_append_left _ _ y,List.set_append_left _ _ (show a < (xs.set b xs[a]).length from by simp [x])]
  | pop i =>
    have x : i < xs.length := h
    have y : 0 < xs.length := by omega
    simp [perform,List.getElem_append_left y,List.set_append_left _ _ x,
      List.tail_append_of_ne_nil (show xs.set i xs[0] ≠ [] from List.length_pos_iff.mp (by simp [y]))]

theorem deeper (xs ys tail : List α) (ss : List Shuffle) (ok : execute xs ss = some ys) :
    execute (xs++tail) ss = some (ys++tail) := by
  induction ss generalizing xs with
  | nil => simp [execute] at ok; simp [execute,ok]
  | cons s ss ih =>
    rw [execute] at ok ⊢
    split at ok
    · rename_i h
      rw [dite_eq_left (show need s ≤ (xs++tail).length from by simp;omega),appended xs tail s h]
      exact ih _ ok
    · contradiction

theorem deeperLabels (n m : Nat) (ss : List Shuffle) (out : List Nat)
    (ok : sources ss n = some out) :
    sources ss (n+m) = some (out ++ (List.range m).map (fun j => n+j)) := by
  rw [← labels,List.range_add]
  exact deeper _ _ _ _ (by rw [labels,ok])

end Machine.Compound

namespace Machine.Shuffle
open Machine.Compound

theorem cancel (xs : List α) (a b : Nat) (h : max a b < xs.length) :
    execute xs [.exchange a b,.exchange a b] = some xs := by
  rw [iffResult]
  refine ⟨List.range xs.length, ?_, (identity _).symm⟩
  have req : need (.exchange a b) ≤ xs.length := h
  simp only [sources,req,width,ite_true,Option.map_some,List.map_map]
  simp [Function.comp_def,involution]

theorem duplicateDrop (xs : List α) (i : Nat) (h : i < xs.length) :
    execute xs [.push i,.pop 0] = some xs := by
  rw [iffResult]
  refine ⟨List.range xs.length, ?_, (identity _).symm⟩
  have req : need (.push i) ≤ xs.length := h
  simp only [sources,req,width,ite_true,Option.map_some]
  simp [need,List.map_map,Function.comp_def,restore]

theorem single (s : Shuffle) (n g : Nat) :
    receipt (metered 18 g (some [s]) (List.range n)) = shuffleResult s n g := by
  simp only [metered,Option.bind_some,labels,sources,shuffleResult]
  by_cases h : need s ≤ n
  · simp only [h,Nat.not_lt.mpr h,ite_true,ite_false,Option.map_some]
    split <;> first | rfl | split <;> rfl
  · simp only [h,Nat.lt_of_not_le h,ite_true,ite_false]
    split <;> first | rfl | split <;> rfl

theorem singleValues (xs : List α) (s : Shuffle) (g : Nat) :
    let t := metered 18 g (some [s]) xs
    let z := shuffleResult s xs.length g
    t.1 = z.1 ∧ t.2.1 = z.2.1 ∧ t.2.2.map wrap = plain xs z := by
  simpa only [single] using generic xs (some [s]) 18 g

theorem admittedSingle (xs : List α) (s : Shuffle) (g : Nat) :
    (metered 18 g (some [s]) xs).1 = 0 ↔ need s ≤ xs.length ∧ 23 ≤ g := by
  rw [(singleValues xs s g).1,shuffleSuccess]

theorem concrete (xs ys : List α) (s : Shuffle) (g : Nat) :
    let z := shuffleResult s xs.length g
    (metered 18 g (some [s]) xs).2.2 = some ys ↔
      z.1 = 0 ∧ wrap ys = values xs z.2.2 := by
  have eq := (singleValues xs s g).2.2
  unfold plain at eq
  dsimp only
  cases e : (metered 18 g (some [s]) xs).2.2 <;> rw [e] at eq <;> split at eq
  · contradiction
  · rename_i h;simp [h]
  · rename_i zs h
    simp at eq
    simp [h,← eq]
    exact ⟨fun e => by rw [e],fun e => injective _ _ e.symm⟩
  · contradiction

theorem copy (xs : List α) (i g : Nat) (fit : i < xs.length) (gas : 23 ≤ g) :
    (metered 18 g (some [.push i]) xs).2.2 = some (xs[i]::xs) := by
  rw [exactly]
  exact ⟨gas,by simp [execute,need,show i+1 ≤ xs.length from fit,perform]⟩

theorem discard (x : α) (xs : List α) (g : Nat) (gas : 23 ≤ g) :
    (metered 18 g (some [.pop 0]) (x::xs)).2.2 = some xs := by
  rw [exactly]
  exact ⟨gas,by simp [execute,need,perform]⟩

end Machine.Shuffle

#print axioms Machine.Shuffle.cancel
#print axioms Machine.Shuffle.duplicateDrop
#print axioms Machine.Shuffle.single
#print axioms Machine.Shuffle.singleValues
#print axioms Machine.Shuffle.admittedSingle
#print axioms Machine.Shuffle.concrete
#print axioms Machine.Shuffle.copy
#print axioms Machine.Shuffle.discard
#print axioms Machine.Compound.size
#print axioms Machine.Compound.atSlot
#print axioms Machine.Compound.identity
#print axioms Machine.Compound.injective
#print axioms Machine.Compound.transport
#print axioms Machine.Compound.correspondence
#print axioms Machine.Compound.fails
#print axioms Machine.Compound.forward
#print axioms Machine.Compound.backward
#print axioms Machine.Compound.iffResult
#print axioms Machine.Compound.labels
#print axioms Machine.Compound.append
#print axioms Machine.Compound.reject
#print axioms Machine.Compound.sameSource
#print axioms Machine.Compound.universal
#print axioms Machine.Compound.entry
#print axioms Machine.Compound.badOperand
#print axioms Machine.Compound.short
#print axioms Machine.Compound.noReturn
#print axioms Machine.Compound.paid
#print axioms Machine.Compound.exactly
#print axioms Machine.Compound.multiple
#print axioms Machine.Compound.generic
#print axioms Machine.Compound.compoundValues
#print axioms Machine.Compound.concrete
#print axioms Machine.Compound.depth
#print axioms Machine.Compound.admitted
#print axioms Machine.Compound.depthAndGas
#print axioms Machine.Compound.compoundAccepted
#print axioms Machine.Compound.appended
#print axioms Machine.Compound.deeper
#print axioms Machine.Compound.deeperLabels

namespace Machine.Dynamic

-- Stack values below the explicit operands. Use take/drop rather than
-- permuting position tags. Depth is the only operation inserting a value.
def move (depth : Nat → α) (op x y : Nat) (xs : List α) : List α :=
  match op with
  | 96 => (xs.drop x).take 1 ++ xs
  | 97 => (xs.drop x).take 1 ++ xs.take x ++ xs.drop (x+1)
  | 98 => (xs.drop 1).take x ++ xs.take 1 ++ xs.drop (x+1)
  | 99 => (xs.drop y).take x ++ xs.take y ++ xs.drop (x+y)
  | 100 => xs.take y ++ ((xs.drop y).take x).reverse ++ xs.drop (x+y)
  | 101 => xs.drop x
  | 103 => (xs.drop x).take 1 ++ (xs.drop 1).take (x-1) ++ xs.take (min x 1) ++ xs.drop (x+1)
  | 104 => depth xs.length :: xs
  | 106 => xs.take x
  | 107 => xs.drop (xs.length-x)
  | _ => xs

def supported (op : Nat) := 96 ≤ op ∧ op ≤ 107 ∧ op ≠ 102

variable (depth : Nat → α) (xs : List α)

theorem movedSize (op x y : Nat) (h : supported op) (ok : need op x y ≤ xs.length) :
    (move depth op x y xs).length = width op xs.length x := by
  unfold supported at h
  have cases : op = 96 ∨ op = 97 ∨ op = 98 ∨ op = 99 ∨ op = 100 ∨ op = 101 ∨ op = 103 ∨
      op = 104 ∨ op = 105 ∨ op = 106 ∨ op = 107 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [move,width,need] at ok ⊢ <;> omega

theorem picked (x j : Nat) (ok : x < xs.length) :
    (move depth 96 x 0 xs)[j]? = xs[slot 96 xs.length x 0 j]? := by
  simp [move,List.getElem?_append,
    List.getElem?_take,List.getElem?_drop,slot]
  repeat' first | rfl | split | congr 1 <;> omega | omega

theorem roll (x j : Nat) (ok : x < xs.length) :
    (move depth 97 x 0 xs)[j]? = xs[slot 97 xs.length x 0 j]? := by
  simp [move,List.getElem?_append,List.getElem?_take,List.getElem?_drop,slot]
  repeat' first | rfl | split | congr 1 <;> omega | omega

theorem rollBack (x j : Nat) (ok : x < xs.length) :
    (move depth 98 x 0 xs)[j]? = xs[slot 98 xs.length x 0 j]? := by
  simp [move,List.getElem?_append,List.getElem?_take,List.getElem?_drop,slot]
  repeat' first | rfl | split | congr 1 <;> omega | omega

theorem swapBlocks (x y j : Nat) (ok : x+y ≤ xs.length) :
    (move depth 99 x y xs)[j]? = xs[slot 99 xs.length x y j]? := by
  simp [move,List.getElem?_append,List.getElem?_take,List.getElem?_drop,slot]
  repeat' first | rfl | split | congr 1 <;> omega | omega

theorem exchanged (x j : Nat) (ok : x < xs.length) :
    (move depth 103 x 0 xs)[j]? = xs[slot 103 xs.length x 0 j]? := by
  simp [move,List.getElem?_append,List.getElem?_take,List.getElem?_drop,slot]
  repeat' first | rfl | omega | congr 1 <;> omega | split

theorem reversed (x y j : Nat) (ok : x+y ≤ xs.length) :
    (move depth 100 x y xs)[j]? = xs[slot 100 xs.length x y j]? := by
  have yl : (xs.take y).length = y := by simp [List.length_take,Nat.min_eq_left (show y ≤ xs.length by omega)]
  have xl : ((xs.drop y).take x).length = x := by simp [List.length_take,Nat.min_eq_left (show x ≤ xs.length-y by omega)]
  simp only [move,List.getElem?_append,List.length_append,yl,List.length_reverse,xl]
  by_cases p : j < y
  · rw [ite_eq_left (by omega),ite_eq_left p,List.getElem?_take,ite_eq_left p]
    simp [slot,show ¬ y ≤ j by omega]
  · by_cases q : j < y+x
    · rw [ite_eq_left q,ite_eq_right p,List.getElem?_reverse (by omega),xl,
        List.getElem?_take,ite_eq_left (by omega),List.getElem?_drop]
      simp [slot,q,show y ≤ j by omega]
      congr 1;omega
    · rw [ite_eq_right q,List.getElem?_drop]
      simp [slot,q]
      congr 1;omega

theorem drop (x j : Nat) :
    (move depth 101 x 0 xs)[j]? = xs[slot 101 xs.length x 0 j]? := by
  simp [move,List.getElem?_drop,slot,Nat.add_comm]

theorem keep (x j : Nat) (ok : j < x) :
    (move depth 106 x 0 xs)[j]? = xs[slot 106 xs.length x 0 j]? := by
  simp [move,slot,ok]

theorem last (x j : Nat) :
    (move depth 107 x 0 xs)[j]? = xs[slot 107 xs.length x 0 j]? := by
  simp [move,List.getElem?_drop,slot]

-- Resolve the one extra DEPTH position at the original length. Every
-- other returned position must point to an existing data value.
def lookup (depth : Nat → α) (xs : List α) (i : Nat) :=
  if i = xs.length then some (depth xs.length) else xs[i]?

theorem ordinary (op x y j : Nat) (h : supported op) (other : op ≠ 104)
    (ok : need op x y ≤ xs.length) (index : j < width op xs.length x) :
    (move depth op x y xs)[j]? = xs[slot op xs.length x y j]? := by
  unfold supported at h
  have cases : op = 96 ∨ op = 97 ∨ op = 98 ∨ op = 99 ∨ op = 100 ∨ op = 101 ∨ op = 103 ∨
      op = 105 ∨ op = 106 ∨ op = 107 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact picked depth xs _ _ (by simp [need] at ok;omega)
  · exact roll depth xs _ _ (by simp [need] at ok;omega)
  · exact rollBack depth xs _ _ (by simp [need] at ok;omega)
  · exact swapBlocks depth xs _ _ _ (by simp [need] at ok;omega)
  · exact reversed depth xs _ _ _ (by simp [need] at ok;omega)
  · exact drop depth xs _ _
  · exact exchanged depth xs _ _ (by simp [need] at ok;omega)
  · rfl
  · exact keep depth xs _ _ index
  · exact last depth xs _ _

theorem resolved (op x y j : Nat) (h : supported op)
    (ok : need op x y ≤ xs.length) (index : j < width op xs.length x) :
    (move depth op x y xs)[j]? = lookup depth xs (slot op xs.length x y j) := by
  by_cases special : op = 104
  · subst op
    cases j with
    | zero => simp [move,lookup,slot]
    | succ i =>
      have lt : i < xs.length := by simpa [width] using index
      simp [move,lookup,slot,Nat.ne_of_lt lt]
  · have lt := (within _ _ _ _ _ ok index).resolve_right (fun bad => special bad.1)
    rw [ordinary _ _ _ _ _ _ h special ok index,lookup,ite_eq_right (Nat.ne_of_lt lt)]

def tags (op n x y : Nat) := (List.range (width op n x)).map (slot op n x y)

theorem tagValues (op x y : Nat) (h : supported op) (ok : need op x y ≤ xs.length) :
    (move depth op x y xs).map some = (tags op xs.length x y).map (lookup depth xs) := by
  apply List.ext_getElem?
  intro i
  by_cases hit : i < width op xs.length x
  · have bound : i < (move depth op x y xs).length := by rw [movedSize _ _ _ _ _ h ok];exact hit
    simp only [tags,List.getElem?_map,List.getElem?_range hit,Option.map_some]
    rw [← resolved _ _ _ _ _ _ h ok hit,List.getElem?_eq_getElem bound]
    rfl
  · rw [List.getElem?_eq_none (by rw [List.length_map,movedSize _ _ _ _ _ h ok];omega),
        List.getElem?_eq_none (by simp [tags];omega)]

theorem positionLabels (op n x y : Nat) (h : supported op) (ok : need op x y ≤ n) :
    move id op x y (List.range n) = tags op n x y := by
  apply List.ext_getElem?
  intro i
  have fit : need op x y ≤ (List.range n).length := by simpa
  by_cases hit : i < width op n x
  · rw [resolved _ _ _ _ _ _ h fit (by simpa),List.length_range,tags,List.getElem?_map,List.getElem?_range hit]
    rcases within _ _ _ _ _ ok hit with lt|eq
    · simp [lookup,Nat.ne_of_lt lt,List.getElem?_range lt]
    · simp [lookup,eq.2.2]
  · rw [List.getElem?_eq_none (by rw [movedSize _ _ _ _ _ h fit,List.length_range];omega),
        List.getElem?_eq_none (by simp [tags];omega)]

theorem rollOther (n x j : Nat) : slot 98 n x 0 (slot 97 n x 0 j) = j := by
  simp [slot]
  repeat' first | omega | split

theorem bothRoll (x : Nat) (h : x < xs.length) :
    move depth 98 x 0 (move depth 97 x 0 xs) = xs ∧
    move depth 97 x 0 (move depth 98 x 0 xs) = xs := by
  have f : (move depth 97 x 0 xs).length = xs.length :=
    movedSize _ _ _ _ _ (by unfold supported; decide) (by simp [need];omega)
  have b : (move depth 98 x 0 xs).length = xs.length :=
    movedSize _ _ _ _ _ (by unfold supported; decide) (by simp [need];omega)
  constructor
  · apply List.ext_getElem?
    intro j
    rw [rollBack _ _ _ _ (by omega),f,roll _ _ _ _ h,rollInverse]
  · apply List.ext_getElem?
    intro j
    rw [roll _ _ _ _ (by omega),b,rollBack _ _ _ _ h,rollOther]

theorem swapOther (n x y j : Nat) :
    slot 99 n x y (slot 99 n y x j) = j := by
  simp [slot]
  repeat' first | omega | split

theorem bothSwap (x y : Nat) (h : x+y ≤ xs.length) :
    move depth 99 y x (move depth 99 x y xs) = xs := by
  have f : (move depth 99 x y xs).length = xs.length :=
    movedSize _ _ _ _ _ (by unfold supported; decide) (by simp [need,h])
  apply List.ext_getElem?
  intro j
  rw [swapBlocks _ _ _ _ _ (by omega),f,swapBlocks _ _ _ _ _ h,swapOther]

theorem revSlot (n x y j : Nat) :
    slot 100 n x y (slot 100 n x y j) = j := by
  simp [slot]
  repeat' first | omega | split

theorem bothRev (x y : Nat) (h : x+y ≤ xs.length) :
    move depth 100 x y (move depth 100 x y xs) = xs := by
  have f : (move depth 100 x y xs).length = xs.length :=
    movedSize _ _ _ _ _ (by unfold supported; decide) (by simp [need,h])
  apply List.ext_getElem?
  intro j
  rw [reversed _ _ _ _ _ (by omega),f,reversed _ _ _ _ _ h,revSlot]

theorem exchangeSlot (n x j : Nat) :
    slot 103 n x 0 (slot 103 n x 0 j) = j := by
  simp [slot]
  repeat' first | omega | split

theorem bothExchange (x : Nat) (h : x < xs.length) :
    move depth 103 x 0 (move depth 103 x 0 xs) = xs := by
  have f : (move depth 103 x 0 xs).length = xs.length :=
    movedSize _ _ _ _ _ (by unfold supported; decide) (by simp [need];omega)
  apply List.ext_getElem?
  intro j
  rw [exchanged _ _ _ _ (by omega),f,exchanged _ _ _ _ h,exchangeSlot]

theorem keepDrop (n : Nat) :
    move depth 106 n 0 xs ++ move depth 101 n 0 xs = xs := by
  exact List.take_append_drop _ _

theorem bothKeep (n : Nat) (h : n ≤ xs.length) :
    move depth 106 n 0 xs ++ move depth 107 (xs.length-n) 0 xs = xs := by
  simp only [move,Nat.sub_sub_self h,List.take_append_drop]

theorem operandOk (x : Nat) : operand x = 0 ↔ x < 2^30 := by
  unfold operand
  split <;> repeat' first | omega | split

theorem missingFirst (op n x y m : Nat) (other : op ≠ 104) (miss : m ≠ 0) :
    fault op n x y m = 2 := by simp [fault,other,miss]

theorem topFirst (op n x y : Nat) (pair : op = 99 ∨ op = 100) (bad : operand y ≠ 0) :
    fault op n x y 0 = operand y := by
  have other : op ≠ 104 := by omega
  simp [fault,pair,other,bad]

theorem ready (op n x y m : Nat) :
    fault op n x y m = 0 ↔ op = 104 ∨
      (m = 0 ∧ ((op = 99 ∨ op = 100) → y < 2^30) ∧ x < 2^30 ∧ need op x y ≤ n) := by
  rw [← operandOk,← operandOk]
  unfold fault
  split <;> simp_all <;> grind

theorem enough (op n x y m : Nat) (ok : fault op n x y m = 0) : need op x y ≤ n := by
  rcases (ready _ _ _ _ _).mp ok with rfl|ok
  · simp [need]
  · exact ok.2.2.2

theorem succeeded (op n x y m g : Nat) (ok : (run op n x y m g).1 = 0) :
    run op n x y m g = (0,23,tags op n x y) := by
  obtain ⟨f,budget⟩ := (success _ _ _ _ _ _).mp ok
  simp [run,f,tags,show ¬ g < 18 by omega,show ¬ g < 23 by omega]

theorem exhausted (op n x y m g : Nat) (low : g < 18) :
    run op n x y m g = (14,18,[18]) := by simp [run,low]

theorem shortReturn (op n x y m g : Nat) (ok : fault op n x y m = 0)
    (h : 18 ≤ g) (low : g < 23) : run op n x y m g = (14,23,[23]) := by
  simp [run,ok,Nat.not_lt.mpr h,low]

theorem error (op n x y m g : Nat) (bad : fault op n x y m ≠ 0) (h : 18 ≤ g) :
    run op n x y m g =
      if g < 68 then (14,68,[68]) else (fault op n x y m,68,[0]) := by
  simp [run,bad,Nat.not_lt.mpr h]

theorem actual (op x y m g : Nat) (h : supported op)
    (ok : (run op xs.length x y m g).1 = 0) :
    let result := run op xs.length x y m g
    result.2.1 = 23 ∧ result.2.2.map (lookup depth xs) = (move depth op x y xs).map some := by
  rw [succeeded _ _ _ _ _ _ ok]
  exact ⟨rfl,(tagValues _ _ _ _ _ h (enough _ _ _ _ _ ((success _ _ _ _ _ _).mp ok).1)).symm⟩

theorem labels (op n x y m g : Nat) (h : supported op)
    (ok : (run op n x y m g).1 = 0) :
    run op n x y m g = (0,23,move id op x y (List.range n)) := by
  rw [succeeded _ _ _ _ _ _ ok,positionLabels _ _ _ _ h
    (enough _ _ _ _ _ ((success _ _ _ _ _ _).mp ok).1)]

theorem price (op n x y m g : Nat) :
    (run op n x y m g).1 = 0 ↔ g ≥ 23 ∧ (op = 104 ∨
      (m = 0 ∧ ((op = 99 ∨ op = 100) → y < 2^30) ∧ x < 2^30 ∧ need op x y ≤ n)) := by
  rw [success,ready,and_comm]

theorem depthValue : move depth 104 0 0 xs = depth xs.length :: xs := by rfl

theorem identity (n : Nat) :
    move depth 105 n 0 xs = xs ∧ (fault 105 xs.length n 0 0 = 0 ↔ n < 2^30 ∧ n ≤ xs.length) := by
  simp [move,ready,need]

theorem pickSingle (x : Nat) (h : x < xs.length) :
    Compound.execute xs [.push x] = some (move depth 96 x 0 xs) := by
  have one : (xs.drop x).take 1 = [xs[x]] := by
    rw [List.take_one,List.head?_drop,List.getElem?_eq_getElem h];rfl
  simp [move,one,Compound.execute,Machine.need,show x+1 ≤ xs.length from h,Compound.perform]

theorem dropRepeated (n : Nat) (h : n ≤ xs.length) :
    Compound.execute xs (List.replicate n (.pop 0)) = some (move depth 101 n 0 xs) := by
  induction n generalizing xs with
  | zero => simp [move,Compound.execute]
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons c cs =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at h
      rw [List.replicate_succ,Compound.execute]
      simpa [move,Machine.need,Compound.perform] using ih cs h

end Machine.Dynamic

#print axioms Machine.Dynamic.movedSize
#print axioms Machine.Dynamic.picked
#print axioms Machine.Dynamic.roll
#print axioms Machine.Dynamic.rollBack
#print axioms Machine.Dynamic.swapBlocks
#print axioms Machine.Dynamic.exchanged
#print axioms Machine.Dynamic.reversed
#print axioms Machine.Dynamic.drop
#print axioms Machine.Dynamic.keep
#print axioms Machine.Dynamic.last
#print axioms Machine.Dynamic.ordinary
#print axioms Machine.Dynamic.resolved
#print axioms Machine.Dynamic.tagValues
#print axioms Machine.Dynamic.positionLabels
#print axioms Machine.Dynamic.rollOther
#print axioms Machine.Dynamic.bothRoll
#print axioms Machine.Dynamic.swapOther
#print axioms Machine.Dynamic.bothSwap
#print axioms Machine.Dynamic.revSlot
#print axioms Machine.Dynamic.bothRev
#print axioms Machine.Dynamic.exchangeSlot
#print axioms Machine.Dynamic.bothExchange
#print axioms Machine.Dynamic.keepDrop
#print axioms Machine.Dynamic.bothKeep
#print axioms Machine.Dynamic.operandOk
#print axioms Machine.Dynamic.missingFirst
#print axioms Machine.Dynamic.topFirst
#print axioms Machine.Dynamic.ready
#print axioms Machine.Dynamic.enough
#print axioms Machine.Dynamic.succeeded
#print axioms Machine.Dynamic.exhausted
#print axioms Machine.Dynamic.shortReturn
#print axioms Machine.Dynamic.error
#print axioms Machine.Dynamic.actual
#print axioms Machine.Dynamic.labels
#print axioms Machine.Dynamic.price
#print axioms Machine.Dynamic.depthValue
#print axioms Machine.Dynamic.identity
#print axioms Machine.Dynamic.pickSingle
#print axioms Machine.Dynamic.dropRepeated

namespace Machine.Builder

-- A list of child identities carries order and multiplicity. The model
-- uses ordinary builder contents, not how an implementation stores them.
structure Data (α : Type) where
  bits : List Int
  refs : List α

def valid (d : Data α) := d.bits.length ≤ 1023 ∧ d.refs.length ≤ 4

def join (d f : Data α) : Data α := ⟨d.bits ++ f.bits,d.refs ++ f.refs⟩

def chain (d : Data α) : List (Data α) → Option (Data α)
  | [] => some d
  | f :: fs =>
    let result := append d.bits.length d.refs.length f.bits.length f.refs.length
    if result.1 = 0 then chain (join d f) fs else none

def pack (fs : List (Data α)) : Data α :=
  ⟨(fs.map Data.bits).flatten,(fs.map Data.refs).flatten⟩

theorem accepted (d f : Data α) :
    fits d.bits.length d.refs.length f.bits.length f.refs.length ↔ valid (join d f) := by
  simp [valid,join,fits]

theorem assoc (d a b : Data α) : join (join d a) b = join d (join a b) := by
  simp [join]

theorem split (a b : List (Data α)) : pack (a++b) = join (pack a) (pack b) := by
  simp [pack,join]

theorem earlier (d f : Data α) (ok : valid (join d f)) : valid d := by
  simp [valid,join] at *
  omega

theorem later (d f : Data α) (ok : valid (join d f)) : valid f := by
  simp [valid,join] at *
  omega

theorem exactChain (d : Data α) (fs : List (Data α)) (initial : valid d) (result : Data α) :
    chain d fs = some result ↔ valid (join d (pack fs)) ∧ result = join d (pack fs) := by
  induction fs generalizing d with
  | nil => simp [chain,pack,join,initial,eq_comm]
  | cons f fs ih =>
    rw [chain]
    have eq : join d (pack (f::fs)) = join (join d f) (pack fs) := by simp [pack,join]
    rw [eq]
    dsimp only
    split
    · rename_i ok
      exact ih _ ((accepted _ _).mp ((appendAccepted _ _ _ _).mp ok))
    · rename_i bad
      simp [show ¬ valid (join (join d f) (pack fs)) from fun h => bad ((appendAccepted _ _ _ _).mpr ((accepted _ _).mpr (earlier _ _ h)))]

theorem overflowChain (d : Data α) (fs : List (Data α)) (initial : valid d) :
    chain d fs = none ↔ ¬ valid (join d (pack fs)) := by
  constructor
  · intro bad h
    have eq := (exactChain d fs initial _).mpr ⟨h,rfl⟩
    rw [bad] at eq
    contradiction
  · intro bad
    cases e : chain d fs with
    | none => rfl
    | some result => exact False.elim (bad ((exactChain d fs initial _).mp e).1)

theorem chainAppend (d : Data α) (a b : List (Data α)) :
    chain d (a++b) = (chain d a).bind (fun t => chain t b) := by
  induction a generalizing d with
  | nil => rfl
  | cons f a ih =>
    rw [List.cons_append,chain,chain]
    dsimp only
    split
    · exact ih _
    · rfl

theorem firstShort (d out f : Data α) (a b : List (Data α)) (ok : chain d a = some out)
    (bad : ¬ valid (join out f)) : chain d (a++f::b) = none := by
  rw [chainAppend,ok,Option.bind_some,chain]
  simp [appendAccepted,accepted,bad]

theorem recover (d f : Data α) :
    (join d f).bits.drop d.bits.length = f.bits ∧
    (join d f).refs.drop d.refs.length = f.refs ∧
    (join d f).bits.take d.bits.length = d.bits ∧
    (join d f).refs.take d.refs.length = d.refs := by
  simp [join]

theorem checkChain (d : Data α) (fs : List (Data α)) (initial : valid d) (q : Bool) :
    let f := pack fs
    check q d.bits.length d.refs.length f.bits.length f.refs.length =
      if (chain d fs).isSome then (0,if q then [-1] else []) else if q then (0,[0]) else (8,[]) := by
  cases e : chain d fs with
  | none =>
    have bad := (overflowChain d _ initial).mp e
    simp [check,accepted,bad]
  | some out =>
    have ok := ((exactChain d _ initial _).mp e).1
    simp [check,accepted,ok]

-- A charge list stops at the first unpaid amount and never visits later
-- charges. Natural-number models put no machine word bound on accounting.
theorem reached (g u : Nat) (xs : List Nat) :
    spend g u xs ≤ g ↔ u+xs.sum ≤ g := by
  induction xs generalizing u with
  | nil => simp [spend]
  | cons x xs ih =>
    rw [spend,List.sum_cons]
    split
    · omega
    · rw [ih];omega

theorem suffixCharge (g u : Nat) (xs ys : List Nat) (ok : u+xs.sum ≤ g) :
    spend g u (xs++ys) = spend g (u+xs.sum) ys := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons] at ok ⊢
    rw [List.cons_append,spend,ite_eq_right (by omega),ih (u+x) (by omega),Nat.add_assoc]

theorem firstOver (g u x : Nat) (a b : List Nat) (ok : u+a.sum ≤ g) (bad : g < u+a.sum+x) :
    spend g u (a++x::b) = u+a.sum+x := by
  rw [suffixCharge _ _ _ _ ok,firstUnfunded _ _ _ _ bad]

theorem firstWitness (g u : Nat) (xs : List Nat) (start : u ≤ g)
    (over : g < spend g u xs) :
    ∃ a x b, xs = a++x::b ∧ u+a.sum ≤ g ∧ g < u+a.sum+x ∧ spend g u xs = u+a.sum+x := by
  induction xs generalizing u with
  | nil => simp [spend] at over;omega
  | cons x xs ih =>
    rw [spend] at over ⊢
    split at over
    · rename_i bad
      exact ⟨[],x,xs,rfl,by simp [start],by simpa using bad,by simp [bad]⟩
    · rename_i paid
      obtain ⟨a,y,b,rfl,ok,bad,eq⟩ := ih _ (by omega) over
      exact ⟨x::a,y,b,rfl,by simp;omega,by simp;omega,by simp [paid,eq,Nat.add_assoc]⟩

theorem exactlyPaid (g u : Nat) (xs : List Nat) :
    (spend g u xs ≤ g ∧ spend g u xs = u+xs.sum) ↔ u+xs.sum ≤ g :=
  ⟨fun h => (reached _ _ _).mp h.1,fun h => ⟨(reached _ _ _).mpr h,spendCovered _ _ _ h⟩⟩

theorem paidCode (g : Nat) (costs : List Nat) (s : Nat × List Int) :
    (if g < spend g 0 costs then (14,spend g 0 costs,[Int.ofNat (spend g 0 costs)]) else
      (s.1,spend g 0 costs,s.2)).1 = 0 ↔ s.1 = 0 ∧ costs.sum ≤ g := by
  have ok := reached g 0 costs
  simp only [Nat.zero_add] at ok
  split <;> simp <;> omega

theorem completed (k tag g : Nat) (s : Nat × List Int) :
    (run k tag g s).1 = 0 ↔ s.1 = 0 ∧
      (charges k tag).sum + (if k = 0xc9 then 500 else 0) + 5 ≤ g := by
  let costs := charges k tag ++ (if k = 0xc9 ∧ s.1 = 0 then [500] else []) ++ [if s.1 = 0 then 5 else 50]
  have eq := paidCode g costs (s.1,if s.1 = 0 then s.2 else [0])
  refine eq.trans ?_
  by_cases ok : s.1 = 0
  · by_cases mode : k = 0xc9 <;> simp [costs,ok,mode,Nat.add_assoc]
  · simp [ok]

theorem restore (k t g : Nat) (s : Nat × List Int) (bad : s.1 ≠ 0) :
    run k t g s = if (charges k t).sum+50 ≤ g then (s.1,(charges k t).sum+50,[0])
      else let total := spend g 0 (charges k t ++ [50])
           (14,total,[Int.ofNat total]) := by
  unfold run
  simp [bad]
  by_cases ok : (charges k t).sum+50 ≤ g
  · rw [spendCovered _ _ _ (by simpa)]
    simp [ok,Nat.not_lt.mpr ok]
  · have low : g < spend g 0 (charges k t ++ [50]) :=
      Nat.lt_of_not_le (fun h => ok (by simpa using (reached _ _ _).mp h))
    simp [ok,low]

end Machine.Builder

namespace Machine.Store
open Builder

-- Link stores append one supplied identity while inline stores append
-- both lists. The caller has already validated the child itself.
def fragment (k : Nat) (child : α) (source : Data α) : Data α :=
  if k < 2 then ⟨[],[child]⟩ else source

def result (d source : Data α) (k : Nat) (rev q : Bool) :=
  store k rev q d.bits.length d.refs.length source.bits.length source.refs.length

theorem accepts (d source : Data α) (child : α) (k : Nat) (ok : valid d) :
    room k d.bits.length d.refs.length source.bits.length source.refs.length ↔
      valid (join d (fragment k child source)) := by
  by_cases mode : k < 2
  · simp [room,valid,join,fragment,mode] at *
    omega
  · simp [room,fragment,mode,accepted]

theorem commit (d source : Data α) (child : α) (k : Nat) (rev q : Bool) (ok : valid d)
    (fit : valid (join d (fragment k child source))) :
    let out := join d (fragment k child source)
    result d source k rev q = (0,[if k < 2 then 3 else 2,Int.ofNat out.bits.length,
      Int.ofNat out.refs.length] ++ (if q then [0] else [])) := by
  have yes := (accepts _ _ _ _ ok).mpr fit
  by_cases mode : k < 2 <;> simp [result,store,yes,mode,join,fragment]

theorem rollbackPair (d source : Data α) (child : α) (k : Nat) (rev : Bool) (ok : valid d)
    (bad : ¬ valid (join d (fragment k child source))) :
    result d source k rev true = (0,rollback rev) ∧ result d source k rev false = (8,[]) := by
  have no := (not_congr (accepts d source child k ok)).mpr bad
  simp [result,store,no]

theorem exactRoom (d source : Data α) (child : α) (k : Nat) (rev : Bool) (ok : valid d) :
    (result d source k rev false).1 = 0 ↔ (chain d [fragment k child source]).isSome := by
  simp [result,store,chain,appendAccepted,accepted,← accepts d source child k ok]
  split <;> simp_all

theorem pass (n r x y k : Nat) (rev q : Bool) :
    (step 3 k rev q n r x y).1 = 0 ↔ room k n r x y ∨ q := by
  simp [step,store]
  split <;> cases q <;> simp_all

theorem paid (k budget tag n r x y : Nat) :
    let op := if k = 0xcc then 0 else if k = 0xcd then 5 else k-16
    let kind := op%4
    let rev := decide (op%8 ≥ 4)
    let quiet := decide (op ≥ 8)
    (run k budget tag n r x y).1 = 0 ↔
      tag = 3 ∧ (room kind n r x y ∨ quiet) ∧
      setup tag kind rev * 18 + (if k < 0xcc then 26 else 18) +
        (if kind = 1 ∧ room kind n r x y then 500 else 0) + 5 ≤ budget := by
  let op := if k = 0xcc then 0 else if k = 0xcd then 5 else k-16
  let kind := op%4
  let rev := decide (op%8 ≥ 4)
  let quiet := decide (op ≥ 8)
  let s := step tag kind rev quiet n r x y
  let prior := List.replicate (setup tag kind rev) 18
  let fees := prior ++ [if k < 0xcc then 26 else 18] ++ allocation kind tag n r x y ++ [if s.1 = 0 then 5 else 50]
  have eq := paidCode budget fees (s.1,if s.1 = 0 then s.2 else [0])
  refine eq.trans ?_
  by_cases validTag : tag = 3
  · subst tag
    change s.1 = 0 ∧ fees.sum ≤ budget ↔ 3 = 3 ∧ (room kind n r x y ∨ quiet) ∧ setup 3 kind rev * 18 + (if k < 0xcc then 26 else 18) + (if kind = 1 ∧ room kind n r x y then 500 else 0) + 5 ≤ budget
    have success : s.1 = 0 ↔ room kind n r x y ∨ quiet := pass _ _ _ _ _ _ _
    by_cases ok : s.1 = 0
    · have f := success.mp ok
      by_cases charge : kind = 1 <;> by_cases good : room kind n r x y <;>
        simp_all [fees,allocation,prior,Nat.add_assoc]
    · simp [ok,(not_congr success).mp ok]
  · have bad : s.1 ≠ 0 := by unfold s step;split <;> simp_all
    simp [bad,validTag]

end Machine.Store

namespace Machine.BitStore

open IntegerStore

theorem stream (w u : Nat) :
    (List.range w).reverse.map (fun i => if u.testBit i then (1 : Int) else 0) =
      (msb w u).map Int.ofNat := by
  apply List.ext_getElem
  · simp [msb]
  intro i h k
  simp only [List.getElem_map,List.getElem_reverse,List.getElem_range,List.length_range,msb]
  split <;> rfl

theorem castTrim (xs : List Nat) (h : Numbers.binary xs) :
    trim (xs.map Int.ofNat) = (Begins.unpad xs).map Int.ofNat := by
  rcases Begins.classify xs h with blank|⟨z,eq⟩
  · have eq := congrArg Begins.unpad blank
    rw [Begins.zeros] at eq
    rw [eq,blank,List.map_replicate]
    exact BitStore.blank _
  · calc
      _ = trim ((Begins.unpad xs ++ [1] ++ List.replicate z 0).map Int.ofNat) := by
        exact congrArg (fun ys => trim (ys.map Int.ofNat)) eq
      _ = _ := by rw [List.map_append,List.map_append,List.map_replicate];exact marked _ _

theorem fieldBinary (w u : Nat) : Numbers.binary (msb w u) := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  split <;> decide

theorem literalDecoded (w raw : Nat) :
    literal w raw = (Begins.unpad (msb (2+8*w) raw)).map Int.ofNat := by
  dsimp only [literal]
  rw [stream,castTrim _ (fieldBinary _ _)]

theorem canonical (xs : List Nat) (h : Numbers.binary xs) :
    msb xs.length (Numbers.big xs) = xs := by
  apply Numbers.bigUnique (fieldBinary _ _) h
  · simp [msb]
  · rw [msbRead,Nat.mod_eq_of_lt (Numbers.bigBound _ h)]

theorem encode (xs : List Nat) (w z : Nat) (h : Numbers.binary xs)
    (width : xs.length + 1 + z = 2+8*w) :
    let data := xs ++ [1] ++ List.replicate z 0
    let raw := Numbers.big data
    raw < 2^(2+8*w) ∧ literal w raw = xs.map Int.ofNat := by
  let data := xs ++ [1] ++ List.replicate z 0
  have len : data.length = 2+8*w := by simp [data];omega
  have ok : Numbers.binary data := by
    intro b hb
    simp only [data,List.mem_append,List.mem_singleton,List.mem_replicate] at hb
    rcases hb with (hx|rfl)|⟨_,rfl⟩
    · exact h _ hx
    · decide
    · decide
  refine ⟨by rw [← len];exact Numbers.bigBound _ ok,?_⟩
  change literal w (Numbers.big data) = _
  rw [literalDecoded,← len,canonical data ok]
  exact congrArg (List.map Int.ofNat) (Begins.unpadMarker xs z)

theorem deliver (xs : List Nat) (w z n r refs links : Nat) (h : Numbers.binary xs)
    (width : xs.length + 1 + z = 2+8*w) (enough : refs ≤ links)
    (ok : Builder.fits n r xs.length refs) :
    inline 128 2 n r w refs links (Numbers.big (xs ++ [1] ++ List.replicate z 0)) =
      (0,Int.ofNat refs :: xs.map Int.ofNat) := by
  obtain ⟨small,exactBits⟩ := encode xs w z h width
  simp [-List.append_assoc,inline,Nat.not_lt.mpr enough,Nat.not_le.mpr small,exactBits,append,ok]

theorem nullLiteral (w : Nat) : literal w 0 = [] := by
  rw [literalDecoded]
  simp [msb,List.map_const',Begins.zeros]

theorem literalBinary (w raw : Nat) :
    Numbers.binary ((literal w raw).map Int.toNat) := by
  rw [literalDecoded,List.map_map]
  have asNat : Int.toNat ∘ Int.ofNat = id := by funext a;rfl
  rw [asNat,List.map_id]
  have h := fieldBinary (2+8*w) raw
  rcases Begins.classify _ h with eq|⟨n,eq⟩
  · rw [eq,Begins.zeros]
    simp [Numbers.binary]
  · intro a ha
    exact h a (by rw [eq];simp [ha])

theorem recheckPrefix (w raw : Nat) (suffix : List Nat) (r : Nat) :
    let xs := (literal w raw).map Int.toNat
    let pat := Begins.unpad (msb (2+8*w) raw)
    (Begins.check false (xs++suffix) pat r).1 = 0 ∧ (xs++suffix).drop pat.length = suffix := by
  have asNat : Int.toNat ∘ Int.ofNat = id := by funext a;rfl
  simp only [literalDecoded,List.map_map,asNat,List.map_id,Begins.matching,List.drop_left]
  simp

theorem appendChain (d f : Builder.Data α) :
    (append d.bits.length d.refs.length f.refs.length f.bits).1 = 0 ↔
      (Builder.chain d [f]).isSome := by
  rw [successIff]
  simp [Builder.chain,Builder.appendAccepted]
  rfl

theorem exactInline (n r w refs links raw : Nat) :
    (inline 128 2 n r w refs links raw).1 = 0 ↔
    refs ≤ links ∧ raw < 2^(2+8*w) ∧ Builder.fits n r (literal w raw).length refs := by
  simp [inline]
  split <;> simp_all [successIff,Builder.fits] <;> omega

end Machine.BitStore

namespace Machine.Store
open Builder

theorem feeWhenFull (n r x y : Nat) (k : Nat) (rev q : Bool) (bad : ¬room k n r x y) :
    allocation k 3 n r x y = [] ∧
    (step 3 k rev q n r x y) = if q then (0,rollback rev) else (8,[]) := by
  simp [allocation,step,store,bad]

theorem quietInline (d source : Data α) (child : α) (k : Nat) (rev : Bool) (ok : valid d)
    (bad : ¬ valid (join d (fragment k child source))) :
    let out := result d source k rev true
    out.1 = 0 ∧ out.2 = rollback rev ∧ allocation k 3 d.bits.length d.refs.length
      source.bits.length source.refs.length = [] := by
  have no := (not_congr (accepts d source child k ok)).mpr bad
  simp [(rollbackPair d source child k rev ok bad).1,allocation,no]

theorem paidQuiet (k budget n r x y : Nat) (code : 24 ≤ k ∧ k ≤ 31) :
    (run k budget 3 n r x y).1 = 0 ↔
      setup 3 ((k-16)%4) (decide ((k-16)%8 ≥ 4)) * 18 + 26 +
        (if (k-16)%4 = 1 ∧ room ((k-16)%4) n r x y then 500 else 0) + 5 ≤ budget := by
  have m : k ≠ 0xcc := by omega
  have n' : k ≠ 0xcd := by omega
  have a : 8 ≤ k-16 := by omega
  have b : k < 0xcc := by omega
  simp [paid,m,n',a,b]

end Machine.Store

#print axioms Machine.Builder.accepted
#print axioms Machine.Builder.assoc
#print axioms Machine.Builder.split
#print axioms Machine.Builder.earlier
#print axioms Machine.Builder.later
#print axioms Machine.Builder.exactChain
#print axioms Machine.Builder.overflowChain
#print axioms Machine.Builder.chainAppend
#print axioms Machine.Builder.firstShort
#print axioms Machine.Builder.recover
#print axioms Machine.Builder.checkChain
#print axioms Machine.Builder.reached
#print axioms Machine.Builder.suffixCharge
#print axioms Machine.Builder.firstOver
#print axioms Machine.Builder.firstWitness
#print axioms Machine.Builder.exactlyPaid
#print axioms Machine.Builder.paidCode
#print axioms Machine.Builder.completed
#print axioms Machine.Builder.restore
#print axioms Machine.Store.accepts
#print axioms Machine.Store.commit
#print axioms Machine.Store.rollbackPair
#print axioms Machine.Store.exactRoom
#print axioms Machine.Store.pass
#print axioms Machine.Store.paid
#print axioms Machine.Store.feeWhenFull
#print axioms Machine.Store.quietInline
#print axioms Machine.Store.paidQuiet
#print axioms Machine.BitStore.stream
#print axioms Machine.BitStore.castTrim
#print axioms Machine.BitStore.fieldBinary
#print axioms Machine.BitStore.literalDecoded
#print axioms Machine.BitStore.canonical
#print axioms Machine.BitStore.encode
#print axioms Machine.BitStore.deliver
#print axioms Machine.BitStore.nullLiteral
#print axioms Machine.BitStore.literalBinary
#print axioms Machine.BitStore.recheckPrefix
#print axioms Machine.BitStore.appendChain
#print axioms Machine.BitStore.exactInline

namespace Machine.Tuples

-- Quiet read observes a missing index as null. Quiet replacement with
-- null may change an existing element but cannot grow the tuple.
def get (xs : List Nat) (i : Nat) := xs[i]?.getD nil

theorem before (xs : List Nat) (i : Nat) (h : i < xs.length) :
    get xs i = xs[i] := by simp [get,List.getElem?_eq_getElem h]

theorem beyond (xs : List Nat) (i : Nat) (h : xs.length ≤ i) :
    get xs i = nil := by simp [get,List.getElem?_eq_none h]

theorem filler (xs : List Nat) (i n : Nat) :
    get (xs ++ List.replicate n nil) i = get xs i := by
  by_cases h : i < xs.length
  · simp [get,List.getElem?_append,h]
  · rw [beyond xs _ (by omega)]
    simp [get,List.getElem?_append,h,List.getElem?_replicate]
    split <;> rfl

theorem old (xs : List Nat) (i v : Nat) (h : i < xs.length) :
    update xs i v = xs.set i v := by
  simp [update,Nat.not_le.mpr h,show i+1-xs.length = 0 by omega]

theorem replace (xs : List Nat) (i v : Nat) (h : xs.length ≤ i) (h' : v ≠ nil) :
    update xs i v = xs ++ List.replicate (i-xs.length) nil ++ [v] := by
  have l : i+1-xs.length = (i-xs.length)+1 := by omega
  have add : List.replicate (i+1-xs.length) nil =
      List.replicate (i-xs.length) nil ++ [nil] := by
    rw [l]
    simpa using congrArg List.reverse (List.replicate_succ (n := i-xs.length) (a := nil))
  simp only [update,h',and_false,ite_false,add,← List.append_assoc]
  rw [List.set_append_right _ _ (by simp;omega)]
  simp [show i-(xs.length+(i-xs.length))=0 by omega]

theorem writes (xs : List Nat) (i v : Nat) :
    get (update xs i v) i = v := by
  by_cases h : i < xs.length
  · simp [get,old _ _ _ h,List.getElem?_set_self h]
  · by_cases eq : v = nil
    · subst v
      rw [quietNull _ _ (by omega),beyond _ _ (by omega)]
    · rw [replace _ _ _ (by omega) eq,get,List.getElem?_append_right (by simp;omega)]
      simp [show i-(xs.length+(i-xs.length)) = 0 by omega]

theorem others (xs : List Nat) (i j v : Nat) (h : i ≠ j) :
    get (update xs i v) j = get xs j := by
  unfold update
  split
  · rfl
  · rw [← filler xs j (i+1-xs.length)]
    simp [get,h]

theorem readAfter (xs : List Nat) (i j v : Nat) :
    get (update xs i v) j = if j = i then v else get xs j := by
  by_cases h : j = i
  · subst j;simp [writes]
  · simp [others _ _ _ _ (Ne.symm h),h]

theorem extensional (xs ys : List Nat) (l : xs.length = ys.length)
    (eq : ∀ i, get xs i = get ys i) : xs = ys := by
  apply List.ext_getElem l
  intro i hx hy
  rw [← before _ _ hx,← before _ _ hy,eq]

theorem stable (xs : List Nat) (i : Nat) : update xs i (get xs i) = xs := by
  by_cases h : i < xs.length
  · simp [old _ _ _ h,before _ _ h]
  · rw [beyond _ _ (by omega),quietNull _ _ (by omega)]

theorem idempotent (xs : List Nat) (i v : Nat) :
    update (update xs i v) i v = update xs i v := by
  simpa [writes] using stable (update xs i v) i

theorem commute (xs : List Nat) (i j a b : Nat) (h : i ≠ j) :
    update (update xs i a) j b = update (update xs j b) i a := by
  apply extensional
  · simp only [updateLength]
    repeat' first | omega | split
  · intro k
    simp only [readAfter]
    split <;> split <;> first | rfl | omega

def edit (xs : List Nat) (action : Nat × Nat) := update xs action.1 action.2

def readEdits (edits : List (Nat × Nat)) (i : Nat) :=
  (edits.reverse.find? (fun e => e.1 == i)).map Prod.snd

theorem appendEdit (edits : List (Nat × Nat)) (i j v : Nat) :
    readEdits (edits++[(j,v)]) i =
      if i = j then some v else readEdits edits i := by
  by_cases eq : i = j
  · subst j;simp [readEdits]
  · simp [readEdits,eq,Ne.symm eq]

theorem latest (xs : List Nat) (edits : List (Nat × Nat)) (i : Nat) :
    get (edits.foldl edit xs) i = (readEdits edits i).getD (get xs i) := by
  generalize e : edits.reverse = es
  rw [show edits = es.reverse from by rw [← e,List.reverse_reverse]]
  clear e edits
  induction es with
  | nil => rfl
  | cons a es ih =>
    obtain ⟨j,v⟩ := a
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,edit,readAfter,appendEdit]
    rw [ih];split <;> rfl

theorem bound (xs : List Nat) (edits : List (Nat × Nat)) (cap : Nat) :
    (edits.foldl edit xs).length ≤ cap ↔
      xs.length ≤ cap ∧ ∀ a ∈ edits, a.2 ≠ nil → a.1 < cap := by
  induction edits generalizing xs with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons,ih,edit,updateLength]
    simp only [List.forall_mem_cons]
    split <;> grind

theorem covered (xs : List Nat) (edits : List (Nat × Nat)) :
    xs.length ≤ (edits.foldl edit xs).length := by
  exact ((bound xs edits _).mp (Nat.le_refl _)).1

theorem bounded (xs : List Nat) (edits : List (Nat × Nat)) (ok : xs.length ≤ 255)
    (h : ∀ e ∈ edits, e.1 < 255) : (edits.foldl edit xs).length ≤ 255 :=
  (bound xs edits _).mpr ⟨ok,fun a ha _ => h a ha⟩

theorem unique (xs : List Nat) (a b : List (Nat × Nat)) (perm : a.Perm b)
    (same : ∀ i, readEdits a i = readEdits b i) :
    a.foldl edit xs = b.foldl edit xs := by
  have eq (k : Nat) : (a.foldl edit xs).length ≤ k ↔ (b.foldl edit xs).length ≤ k := by
    simp only [bound,perm.mem_iff]
  apply extensional
  · exact Nat.le_antisymm ((eq _).mpr (Nat.le_refl _)) ((eq _).mp (Nat.le_refl _))
  · intro i;rw [latest,latest,same]

theorem typedQuietRead (n i : Nat) (h : i < 255) :
    typed 6 n i 0 = (0,0,[get (List.range n) i]) := by
  simp [typed,get,show ¬i>255 by omega,show i ≠ 255 by omega]

theorem typedQuietWrite (n i : Nat) (h : i < 255) (v : Bool) :
    let val := if v then nil else 777
    let xs := List.range n
    let ys := update xs i val
    typed 7 n i (if v then 4 else 0) =
      (0,if v ∧ n ≤ i then 0 else ys.length,wrap ys) := by
  cases v <;> by_cases hit : n ≤ i
  · simp [typed,show ¬i>255 by omega,show i ≠ 255 by omega,nil]
  · simp [typed,show ¬i>255 by omega,show i ≠ 255 by omega,hit]
  · simp [typed,show ¬i>255 by omega,show i ≠ 255 by omega,hit,
      quietNull (List.range n) i (by simpa)]
  · simp [typed,show ¬i>255 by omega,show i ≠ 255 by omega,hit]

theorem nullOnNull (i : Nat) (h : i < 255) :
    typed 7 0 i 5 = (0,0,[nil]) := by
  simp [typed,show ¬i>255 by omega,show i ≠ 255 by omega]

theorem nullExtend (i : Nat) (h : i < 255) :
    typed 7 0 i 1 = (0,i+1,wrap (List.replicate i nil ++ [777])) := by
  have eq : update [] i 777 = List.replicate i nil ++ [777] := by
    simpa using replace [] i 777 (by simp) (by decide)
  simp [typed,show ¬i>255 by omega,show i ≠ 255 by omega,eq]
  decide

theorem strictReplace (n i : Nat) (h : i < 255) :
    typed 5 n i 0 = if i < n then typed 7 n i 0 else (5,0,[]) := by
  have bound : ¬ i > 255 := by omega
  have ne : i ≠ 255 := by omega
  by_cases inside : i < n
  · simp [typed,bound,ne,inside,Nat.not_le.mpr inside,old _ _ _ (show i < (List.range n).length from by simpa)]
  · simp [typed,bound,ne,inside]

theorem indexBound (i n shape k : Nat) (large : i ≥ 255)
    (mode : k = 1 ∨ 5 ≤ k ∧ k ≤ 7) : typed k n i shape = (5,0,[]) := by
  have limit : i > 255 ∨ i = 255 := by omega
  simp [typed,mode,limit]

theorem quietGas (base g n i : Nat) (h : i < 255) (null : Bool) :
    (meter base g (typed 7 n i (if null then 4 else 0))).1 = 0 ↔
      base + (if null then if n ≤ i then 0 else n else max n (i+1)) + 5 ≤ g := by
  rw [typedQuietWrite _ _ h,completes,updateLength,List.length_range]
  cases null <;> simp [nil]

-- Concrete non-shared nesting. A successful walk counts each edge once
-- and uses the child value stored at the selected position.
inductive Node where
  | leaf (value : Nat)
  | tuple (children : List Node)

def tree (n : Nat) : Nat → Nat → Node
  | 0, value => .leaf value
  | d+1, value => .tuple ((List.range n).map (fun i => tree n d (value*4+i)))

def follow : List Nat → Node → Option Nat
  | [], .leaf x => some x
  | [], .tuple _ => none
  | _::_, .leaf _ => none
  | i::rest, .tuple ys => ys[i]?.bind (follow rest)

def number (value : Nat) (digits : List Nat) :=
  digits.foldl (fun a x => 4*a+x) value

theorem lookup (n value : Nat) (digits : List Nat) :
    follow digits (tree n digits.length value) =
      if digits.all (· < n) then some (number value digits) else none := by
  induction digits generalizing value with
  | nil => rfl
  | cons i rest ih =>
    by_cases h : i < n
    · simp [tree,follow,ih,h]
      simp [number,Nat.mul_comm]
    ·
      simp [tree,follow,h]

theorem numberStep (value i : Nat) (ds : List Nat) :
    number value (ds++[i]) = 4*number value ds+i := by simp [number]

theorem uniquePath (xs ys : List Nat) (hx : ∀ i ∈ xs, i < 4) (hy : ∀ i ∈ ys, i < 4)
    (l : xs.length = ys.length) (v : number 0 xs = number 0 ys) : xs = ys := by
  generalize ex : xs.reverse = a
  generalize ey : ys.reverse = b
  rw [show xs = a.reverse from by rw [← ex,List.reverse_reverse]] at hx l v ⊢
  rw [show ys = b.reverse from by rw [← ey,List.reverse_reverse]] at hy l v ⊢
  clear xs ys ex ey
  induction a generalizing b with
  | nil => simp at l; exact congrArg List.reverse (List.length_eq_zero_iff.mp l.symm).symm
  | cons i a ih =>
    cases b with
    | nil => simp at l
    | cons j b =>
      simp only [List.reverse_cons,List.forall_mem_append,List.forall_mem_singleton,
        List.length_append,List.length_cons,List.length_nil,numberStep] at hx hy l v
      have eq := ih hx.1 b (by omega) (by omega) hy.1
      rw [List.reverse_cons,List.reverse_cons,eq,show i = j by omega]

theorem pathBound (ds : List Nat) (h : ∀ i ∈ ds, i < 4) :
    number 0 ds < 4^ds.length := by
  generalize ex : ds.reverse = a
  rw [show ds = a.reverse from by rw [← ex,List.reverse_reverse]] at h ⊢
  clear ds ex
  induction a with
  | nil => decide
  | cons i a ih =>
    simp only [List.reverse_cons,List.forall_mem_append,List.forall_mem_singleton] at h
    rw [List.reverse_cons,numberStep,List.length_append,List.length_singleton,Nat.pow_succ]
    specialize ih h.1
    omega

def digits (op : Nat) :=
  if op < 192 then [op%16/4,op%4] else [op%64/16,op%16/4,op%4]

theorem digitRange (op : Nat) : ∀ i ∈ digits op, i < 4 := by
  unfold digits
  split <;> simp <;> omega

theorem depth (op : Nat) : (digits op).length = if op < 192 then 2 else 3 := by
  unfold digits;split <;> rfl

theorem nested (op n arg : Nat) (lo : 176 ≤ op) (hi : op < 256) :
    trial op n arg 0 =
      match follow (digits op) (tree n (digits op).length 0) with
      | some value => (0,0,[value])
      | none => (5,0,[]) := by
  rw [lookup]
  simp [trial,show op ≠ 256 by omega,show op ≠ 257 by omega,lo,digits,number]
  split <;> split <;> rfl

theorem code (op : Nat) (lo : 176 ≤ op) (hi : op < 256) :
    number 0 (digits op) + (if op < 192 then 176 else 192) = op := by
  simp [number,digits]
  split <;> simp <;> omega

theorem distinct (x y : Nat) (hx : 176 ≤ x ∧ x < 256) (hy : 176 ≤ y ∧ y < 256)
    (same : digits x = digits y) : x = y := by
  have a := code x hx.1 hx.2
  have b := code y hy.1 hy.2
  have l := congrArg List.length same
  rw [depth,depth] at l
  rw [same] at a
  split at l <;> split at l <;> simp_all

theorem nestedValue (op n value : Nat)
    (ok : follow (digits op) (tree n (digits op).length 0) = some value) :
    value < 64 := by
  rw [lookup] at ok
  split at ok
  · cases ok
    have q := pathBound (digits op) (digitRange op)
    rw [depth] at q
    split at q <;> omega
  · contradiction

theorem wide (op arg : Nat) (lo : 176 ≤ op) (hi : op < 256) :
    trial op 4 arg 0 = (0,0,[op - (if op < 192 then 176 else 192)]) := by
  have ready : (digits op).all (· < 4) := List.all_eq_true.mpr
    (fun i hi => decide_eq_true (digitRange op i hi))
  rw [nested _ _ _ lo hi,lookup]
  simp only [ready,↓reduceIte]
  have a := code op lo hi
  rw [show op - (if op < 192 then 176 else 192) = number 0 (digits op) by omega]

theorem nestedFailure (op n arg : Nat) (lo : 176 ≤ op) (hi : op < 256) :
    trial op n arg 0 = (5,0,[]) ↔ ∃ i ∈ digits op, n ≤ i := by
  rw [nested _ _ _ lo hi,lookup]
  split <;> simp_all

theorem baseFailure (base g : Nat) (t : Trial) (low : g < base) :
    meter base g t = (14,base,[base]) := by simp [meter,low]

theorem costFailure (base g k : Nat) (xs : List Nat) (ok : base ≤ g)
    (low : g < base + k) : meter base g (0,k,xs) = (14,base+k,[base+k]) := by
  simp [meter,Nat.not_lt.mpr ok,low]

theorem returnFailure (base g k : Nat) (xs : List Nat) (ok : base+k ≤ g)
    (low : g < base+k+5) : meter base g (0,k,xs) = (14,base+k+5,[base+k+5]) := by
  simp [meter,show ¬g < base by omega,Nat.not_lt.mpr ok,low]

theorem faultFailure (base g f : Nat) (ok : base ≤ g) (low : g < base+50)
    (err : f ≠ 0) : meter base g (f,0,[]) = (14,base+50,[base+50]) := by
  simp [meter,Nat.not_lt.mpr ok,err,low]

theorem returns (base g k : Nat) (xs : List Nat) (ok : base+k+5 ≤ g) :
    meter base g (0,k,xs) = (0,base+k+5,xs) := by
  simp [meter,show ¬g < base by omega,show ¬g < base+k by omega,Nat.not_lt.mpr ok]

theorem pack (n k : Nat) (ok : k ≤ 255) (enough : k ≤ n) :
    typed 0 n k 0 = (0,k,(List.range n).take (n-k) ++ wrap ((List.range n).drop (n-k))) := by
  simp [typed,show ¬k > 255 by omega,enough]

theorem packShort (n k : Nat) (ok : k ≤ 255) (short : n < k) :
    typed 0 n k 0 = (2,0,[]) := by simp [typed,show ¬k > 255 by omega,Nat.not_le.mpr short]

theorem packFull (n : Nat) (ok : n ≤ 255) :
    typed 0 n n 0 = (0,n,wrap (List.range n)) ∧ typed 2 n n 0 = (0,n,List.range n) := by
  simp [typed,show ¬n > 255 by omega]

theorem packMetered (n k base g : Nat) (ok : k ≤ 255) :
    (meter base g (typed 0 n k 0)).1 = 0 ↔ k ≤ n ∧ base+k+5 ≤ g := by
  by_cases enough : k ≤ n
  · rw [pack _ _ ok enough,completes]
    simp [enough]
  · rw [packShort _ _ ok (by omega)]
    simp [meter,enough]
    split <;> first | simp | split <;> simp

end Machine.Tuples
namespace Machine.GlobalReg

-- Decode the quiet tuple representation into the c7 projection.
def decode (x : Nat) := if x = Tuples.nil then 0 else x
def seed (n : Nat) := (List.range n).map (·+1)
def action (i s : Nat) := (i, if s = 1 then Tuples.nil else 999)

def applySlot (k i n s : Nat) :=
  if k < 2 then seed n else Tuples.edit (seed n) (action i s)

theorem source (n i : Nat) (ok : n ≤ 255) :
    decode (Tuples.get (seed n) i) = old n i := by
  by_cases h : i < n
  · simp [decode,Tuples.get,seed,old,h,Tuples.nil]
    omega
  · simp [decode,Tuples.get,seed,old,h]

theorem actionValue (s : Nat) : decode (if s = 1 then Tuples.nil else 999) =
    if s = 1 then 0 else 999 := by split <;> rfl

theorem slot (k i n s j : Nat) (ok : n ≤ 255) :
    decode (Tuples.get (applySlot k i n s) j) = item k i n s j := by
  by_cases read : k < 2
  · simp [applySlot,read,source _ _ ok,item,show ¬k ≥ 2 by omega]
  · rw [applySlot,ite_eq_right read,Tuples.edit,Tuples.readAfter]
    by_cases h : j = i
    · subst j; simp [action,actionValue,replacement _ _ _ _ (show k ≥ 2 by omega)]
    · simp [action,h,source _ _ ok,item,Ne.symm h]

theorem resultSize (k i n s : Nat) :
    (applySlot k i n s).length = size k i n s := by
  by_cases read : k < 2
  · simp [applySlot,read,getSize _ _ _ _ read,seed]
  · by_cases clear : s = 1
    · simp [applySlot,read,Tuples.edit,action,Tuples.updateLength,seed,size,charge,clear]
      split <;> omega
    · simp [applySlot,read,Tuples.edit,action,Tuples.updateLength,seed,size,charge,clear,Tuples.nil]
      split <;> omega

theorem registers (k i n s : Nat) (ok : n ≤ 255) :
    (applySlot k i n s).map decode = values k i n s := by
  apply List.ext_getElem
  · rw [List.length_map,resultSize,width]
  · intro j hj hy
    have h : j < (applySlot k i n s).length := by simpa using hj
    have h' := slot k i n s j ok
    rw [Tuples.before _ _ h] at h'
    simp [values,h']

theorem observe (k i n s : Nat) (ok : n ≤ 255) :
    let ys := applySlot k i n s
    let output := ys.length :: ys.map decode
    stack k i n s = if k < 2 then decode (Tuples.get (seed n) i) :: output else output := by
  simp [stack,registers _ _ _ _ ok,source _ _ ok,resultSize,width]

theorem fee (k i n s : Nat) :
    charge k i n s =
    if k < 2 ∨ n ≤ i ∧ s = 1 then 0 else (applySlot k i n s).length := by
  rw [resultSize]
  simp only [size,charge]
  repeat' first | omega | split

theorem paid (k i n s g : Nat) :
    (run k i n s g).1 = 0 ↔ fault s = 0 ∧ 57 + charge k i n s ≤ g := by
  simp [run]
  repeat' first | omega | split

theorem readbackExhaustion (k i n s g : Nat) (e : fault s = 0) (ok : 26+charge k i n s ≤ g)
    (low : g < 52+charge k i n s) :
    run k i n s g = (14,52+charge k i n s,[52+charge k i n s]) := by
  simp [run,e]
  repeat' first | omega | split | congr 1

theorem returnExhaustion (k i n s g : Nat) (e : fault s = 0) (ok : 52+charge k i n s ≤ g)
    (low : g < 57+charge k i n s) :
    run k i n s g = (14,57+charge k i n s,[57+charge k i n s]) := by
  simp [run,e]
  repeat' first | omega | split | congr 1

-- One write costs 26 plus the tuple charge. Only the final PUSH c7
-- and implicit return cost the additional 31. Inputs are already supplied.
abbrev Write := Nat × Nat

def stepCost (xs : List Nat) (a : Write) :=
  26 + if xs.length ≤ a.1 ∧ a.2 = Tuples.nil then 0 else (Tuples.edit xs a).length

def charges (xs : List Nat) : List Write → Nat
  | [] => 0
  | e::es => stepCost xs e + charges (Tuples.edit xs e) es

def advance (xs : List Nat) (g : Nat) : List Write → Receipt
  | [] => if g < 26 then (14,26,[26])
          else if g < 31 then (14,31,[31])
          else (0,31,xs.length :: xs.map decode)
  | e::es =>
    if g < 26 then (14,26,[26])
    else if g < stepCost xs e then (14,stepCost xs e,[stepCost xs e])
    else
      let (code,cost,out) := advance (Tuples.edit xs e) (g-stepCost xs e) es
      let total := stepCost xs e + cost
      (code,total,if code = 0 then out else [total])

theorem singleCost (k i n s : Nat) (h : k ≥ 2) :
    stepCost (seed n) (action i s) = 26 + charge k i n s := by
  rw [fee]
  simp [stepCost,applySlot,show ¬k < 2 by omega,action,seed,Tuples.nil]

theorem single (k i n s g : Nat) (h : k ≥ 2) (ok : n ≤ 255) (e : fault s = 0) :
    advance (seed n) g [action i s] = run k i n s g := by
  rw [run,observe _ _ _ _ ok,advance,singleCost _ _ _ _ h]
  simp only [advance,applySlot,show ¬k < 2 by omega,e,ne_eq,not_true_eq_false,↓reduceIte]
  repeat' first | rfl | omega | split

theorem appendCharges (xs : List Nat) (a b : List Write) :
    charges xs (a++b) = charges xs a + charges (a.foldl Tuples.edit xs) b := by
  induction a generalizing xs with
  | nil => simp [charges]
  | cons e es ih => simp [charges,ih,Nat.add_assoc]

theorem chargeLower (xs : List Nat) (es : List Write) :
    26 * es.length ≤ charges xs es := by
  induction es generalizing xs with
  | nil => simp
  | cons e es ih =>
    have h := ih (Tuples.edit xs e)
    rw [charges,stepCost,List.length_cons]
    omega

theorem chargeUpper (xs : List Nat) (es : List Write) (ok : xs.length ≤ 255)
    (indices : ∀ a ∈ es, a.1 < 255) : charges xs es ≤ 281 * es.length := by
  induction es generalizing xs with
  | nil => simp [charges]
  | cons e es ih =>
    simp only [List.forall_mem_cons] at indices
    have one : (Tuples.edit xs e).length ≤ 255 := by
      rw [Tuples.edit,Tuples.updateLength]
      have := indices.1
      split <;> omega
    have rest := ih _ one indices.2
    rw [charges,stepCost,List.length_cons]
    split <;> omega

theorem funded (xs : List Nat) (g : Nat) (es : List Write)
    (ok : charges xs es + 31 ≤ g) :
    let last := es.foldl Tuples.edit xs
    advance xs g es = (0,charges xs es + 31,last.length :: last.map decode) := by
  induction es generalizing xs g with
  | nil => simp [charges] at ok;simp [advance,charges,show ¬g < 26 by omega,Nat.not_lt.mpr ok]
  | cons e es ih =>
    rw [charges] at ok
    have first : 26 ≤ stepCost xs e := by unfold stepCost;omega
    simp only [advance,charges,show ¬g < 26 by omega,show ¬g < stepCost xs e by omega,
      ↓reduceIte,ih (Tuples.edit xs e) (g-stepCost xs e) (by omega),List.foldl_cons,Nat.add_assoc]

theorem unpaidChain (xs : List Nat) (g : Nat) (es : List Write)
    (low : g < charges xs es + 31) :
    ∃ c, g < c ∧ c ≤ charges xs es + 31 ∧ advance xs g es = (14,c,[c]) := by
  induction es generalizing xs g with
  | nil =>
    simp [charges] at low
    by_cases h : g < 26
    · exact ⟨26,h,by simp [charges],by simp [advance,h]⟩
    · exact ⟨31,low,by simp [charges],by simp [advance,h,low]⟩
  | cons e es ih =>
    rw [charges] at low ⊢
    by_cases h : g < 26
    · exact ⟨26,h,by unfold stepCost;omega,by simp [advance,h]⟩
    by_cases j : g < stepCost xs e
    · exact ⟨_,j,by omega,by simp [advance,h,j]⟩
    obtain ⟨c,p,q,r⟩ := ih (Tuples.edit xs e) (g-stepCost xs e) (by omega)
    exact ⟨stepCost xs e+c,by omega,by omega,by simp [advance,h,j,r]⟩

theorem accepted (xs : List Nat) (g : Nat) (es : List Write) :
    (advance xs g es).1 = 0 ↔ charges xs es + 31 ≤ g := by
  by_cases h : charges xs es + 31 ≤ g
  · simp [funded _ _ _ h,h]
  · obtain ⟨c,_,_,r⟩ := unpaidChain xs g es (by omega)
    simp [r,h]

theorem lastRead (xs : List Nat) (g : Nat) (es : List Write) (i : Nat)
    (ok : (advance xs g es).1 = 0) :
    ((advance xs g es).2.2[i+1]?).getD 0 =
      decode ((Tuples.readEdits es i).getD (Tuples.get xs i)) := by
  rw [funded _ _ _ ((accepted _ _ _).mp ok),← Tuples.latest]
  simp [Tuples.get]
  cases (es.foldl Tuples.edit xs)[i]? <;> rfl

end Machine.GlobalReg

#print axioms Machine.Tuples.before
#print axioms Machine.Tuples.beyond
#print axioms Machine.Tuples.filler
#print axioms Machine.Tuples.old
#print axioms Machine.Tuples.replace
#print axioms Machine.Tuples.writes
#print axioms Machine.Tuples.others
#print axioms Machine.Tuples.readAfter
#print axioms Machine.Tuples.extensional
#print axioms Machine.Tuples.stable
#print axioms Machine.Tuples.idempotent
#print axioms Machine.Tuples.commute
#print axioms Machine.Tuples.appendEdit
#print axioms Machine.Tuples.latest
#print axioms Machine.Tuples.bound
#print axioms Machine.Tuples.covered
#print axioms Machine.Tuples.bounded
#print axioms Machine.Tuples.unique
#print axioms Machine.Tuples.typedQuietRead
#print axioms Machine.Tuples.typedQuietWrite
#print axioms Machine.Tuples.nullOnNull
#print axioms Machine.Tuples.nullExtend
#print axioms Machine.Tuples.strictReplace
#print axioms Machine.Tuples.indexBound
#print axioms Machine.Tuples.quietGas
#print axioms Machine.Tuples.lookup
#print axioms Machine.Tuples.numberStep
#print axioms Machine.Tuples.uniquePath
#print axioms Machine.Tuples.pathBound
#print axioms Machine.Tuples.digitRange
#print axioms Machine.Tuples.depth
#print axioms Machine.Tuples.nested
#print axioms Machine.Tuples.code
#print axioms Machine.Tuples.distinct
#print axioms Machine.Tuples.nestedValue
#print axioms Machine.Tuples.wide
#print axioms Machine.Tuples.nestedFailure
#print axioms Machine.Tuples.baseFailure
#print axioms Machine.Tuples.costFailure
#print axioms Machine.Tuples.returnFailure
#print axioms Machine.Tuples.faultFailure
#print axioms Machine.Tuples.returns
#print axioms Machine.Tuples.pack
#print axioms Machine.Tuples.packShort
#print axioms Machine.Tuples.packFull
#print axioms Machine.Tuples.packMetered
#print axioms Machine.GlobalReg.source
#print axioms Machine.GlobalReg.actionValue
#print axioms Machine.GlobalReg.slot
#print axioms Machine.GlobalReg.resultSize
#print axioms Machine.GlobalReg.registers
#print axioms Machine.GlobalReg.observe
#print axioms Machine.GlobalReg.fee
#print axioms Machine.GlobalReg.paid
#print axioms Machine.GlobalReg.readbackExhaustion
#print axioms Machine.GlobalReg.returnExhaustion
#print axioms Machine.GlobalReg.singleCost
#print axioms Machine.GlobalReg.single
#print axioms Machine.GlobalReg.appendCharges
#print axioms Machine.GlobalReg.chargeLower
#print axioms Machine.GlobalReg.chargeUpper
#print axioms Machine.GlobalReg.funded
#print axioms Machine.GlobalReg.unpaidChain
#print axioms Machine.GlobalReg.accepted
#print axioms Machine.GlobalReg.lastRead

namespace Machine.DictWrite

-- Abstract uncompressed trie. A key is a finite root-to-node path.
-- No edge encoding, cell allocation or path compression is assumed.
inductive Trie (α : Type) where
  | empty
  | node (value : Option α) (zero one : Trie α)

variable {α : Type}

def payload : Trie α → Option α
  | .empty => none
  | .node v _ _ => v

def child (bit : Bool) : Trie α → Trie α
  | .empty => .empty
  | .node _ l r => if bit then r else l

def join : Option α → Trie α → Trie α → Trie α
  | none, .empty, .empty => .empty
  | v, l, r => .node v l r

def good : Trie α → Prop
  | .empty => True
  | .node v l r => good l ∧ good r ∧ (v ≠ none ∨ l ≠ .empty ∨ r ≠ .empty)

def lookup : List Bool → Trie α → Option α
  | [], t => payload t
  | b::bs, t => lookup bs (child b t)

def write (v : Option α) : List Bool → Trie α → Trie α
  | [], t => join v (child false t) (child true t)
  | false::bs, t => join (payload t) (write v bs (child false t)) (child true t)
  | true::bs, t => join (payload t) (child false t) (write v bs (child true t))

theorem payloadJoin (v : Option α) (l r : Trie α) : payload (join v l r) = v := by
  unfold join;split <;> rfl

theorem childJoin (b : Bool) (v : Option α) (l r : Trie α) :
    child b (join v l r) = if b then r else l := by
  unfold join;split <;> cases b <;> rfl

theorem childGood (b : Bool) {t : Trie α} (h : good t) : good (child b t) := by
  cases t with
  | empty => trivial
  | node v l r => cases b; exact h.1; exact h.2.1

theorem joinGood (v : Option α) {l r : Trie α} (a : good l) (b : good r) :
    good (join v l r) := by
  unfold join
  split
  · trivial
  · rw [good]
    grind

theorem rebuild {t : Trie α} (ok : good t) :
    join (payload t) (child false t) (child true t) = t := by
  cases t with
  | empty => rfl
  | node v l r =>
    simp only [payload,child,Bool.false_eq_true,↓reduceIte]
    rw [good] at ok
    unfold join; split <;> grind

theorem preserved (v : Option α) (key : List Bool) {t : Trie α} (ok : good t) :
    good (write v key t) := by
  induction key generalizing t with
  | nil => exact joinGood _ (childGood _ ok) (childGood _ ok)
  | cons b bs ih =>
    cases b
    · exact joinGood _ (ih (childGood _ ok)) (childGood _ ok)
    · exact joinGood _ (childGood _ ok) (ih (childGood _ ok))

theorem emptyRead (k : List Bool) : lookup k (.empty : Trie α) = none := by
  induction k with
  | nil => rfl
  | cons b bs ih => exact ih

theorem same (v : Option α) (k : List Bool) (t : Trie α) :
    lookup k (write v k t) = v := by
  induction k generalizing t with
  | nil => simp [lookup,write,payloadJoin]
  | cons b bs ih => cases b <;> simp [lookup,write,childJoin,ih]

theorem different (v : Option α) (k j : List Bool) (t : Trie α) (h : j ≠ k) :
    lookup j (write v k t) = lookup j t := by
  induction k generalizing j t with
  | nil =>
    cases j with
    | nil => contradiction
    | cons b bs => cases b <;> simp [write,lookup,childJoin]
  | cons b bs ih =>
    cases j with
    | nil => cases b <;> simp [write,lookup,payloadJoin]
    | cons c cs =>
      cases b <;> cases c <;> simp_all [write,lookup,childJoin]

theorem readWrite (v : Option α) (k j : List Bool) (t : Trie α) :
    lookup j (write v k t) = if j = k then v else lookup j t := by
  by_cases h : j = k
  · subst j;simp [same]
  · simp [different _ _ _ _ h,h]

theorem nullTrie (t : Trie α) (ok : good t) (noneFound : ∀ k, lookup k t = none) :
    t = .empty := by
  induction t with
  | empty => rfl
  | node v l r ihl ihr =>
    have a : v = none := noneFound []
    have b := ihl ok.1 (fun k => noneFound (false::k))
    have c := ihr ok.2.1 (fun k => noneFound (true::k))
    rw [good] at ok
    grind

theorem equal (t u : Trie α) (a : good t) (b : good u)
    (h : ∀ k, lookup k t = lookup k u) : t = u := by
  induction t generalizing u with
  | empty => exact (nullTrie _ b (fun k => (h k).symm.trans (emptyRead k))).symm
  | node v l r ihl ihr =>
    have p : v = payload u := h []
    have q := ihl (child false u) a.1 (childGood _ b) (fun k => h (false::k))
    have z := ihr (child true u) a.2.1 (childGood _ b) (fun k => h (true::k))
    calc
      _ = join v l r := (rebuild a).symm
      _ = u := by rw [p,q,z,rebuild b]

theorem restore (t : Trie α) (ok : good t) (k : List Bool) :
    write (lookup k t) k t = t := by
  apply equal _ _ (preserved _ _ ok) ok
  intro j;rw [readWrite];split <;> simp_all

theorem overwrite (t : Trie α) (ok : good t) (k : List Bool) (a b : Option α) :
    write b k (write a k t) = write b k t := by
  apply equal _ _ (preserved _ _ (preserved _ _ ok)) (preserved _ _ ok)
  intro j;by_cases hj : j = k <;> simp [readWrite,hj]

theorem commute (t : Trie α) (ok : good t) (k j : List Bool) (a b : Option α) (h : k ≠ j) :
    write b j (write a k t) = write a k (write b j t) := by
  apply equal _ _ (preserved _ _ (preserved _ _ ok)) (preserved _ _ (preserved _ _ ok))
  intro z; simp only [readWrite]; split <;> split <;> grind

def path (w n : Nat) := (List.range w).map (fun i => n.testBit (w-1-i))

theorem pathLength (w n : Nat) : (path w n).length = w := by simp [path]

theorem pathRead (w n : Nat) : Numbers.big ((path w n).map Bool.toNat) = n % 2^w := by
  rw [← IntegerStore.msbRead w n]
  simp [path,IntegerStore.msb,Function.comp_def,Bool.toNat]

theorem pathUnique (w n m : Nat) (hn : n < 2^w) (hm : m < 2^w) :
    path w n = path w m ↔ n = m := by
  constructor
  · intro eq
    have a := pathRead w n
    rw [eq,pathRead,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hn] at a
    exact a.symm
  · rintro rfl;rfl

def change (a : Nat) (k : List Bool) (del : Bool) (v : α) (t : Trie α) :=
  if del then write none k t
  else if allow a (lookup k t).isSome then write (some v) k t else t

theorem putGood (a : Nat) (k : List Bool) (del : Bool) (v : α) (t : Trie α) (h : good t) :
    good (change a k del v t) := by
  unfold change;split
  · exact preserved _ _ h
  · split
    · exact preserved _ _ h
    · exact h

theorem putRead (a : Nat) (k j : List Bool) (del : Bool) (v : α) (t : Trie α) :
    lookup j (change a k del v t) =
      if j ≠ k then lookup j t
      else if del then none
      else if allow a (lookup k t).isSome then some v else lookup k t := by
  by_cases eq : j = k <;> unfold change <;> split <;> try simp [eq,readWrite]
  all_goals split <;> simp_all [readWrite]

theorem putUndo (a : Nat) (k : List Bool) (del : Bool) (v : α) (t : Trie α) (h : good t) :
    write (lookup k t) k (change a k del v t) = t := by
  unfold change
  split
  · rw [overwrite _ h,restore _ h]
  · split
    · rw [overwrite _ h,restore _ h]
    · exact restore _ h _

def first (n : Nat) : Trie Nat :=
  if n > 0 then write (some 1) (path 8 42) .empty else .empty

def initial (n : Nat) : Trie Nat :=
  if n > 1 then write (some 2) (path 8 170) (first n) else first n

theorem initialGood (n : Nat) : good (initial n) := by
  have h : good (first n) := by
    unfold first;split
    · exact preserved _ _ (by trivial)
    · trivial
  unfold initial;split
  · exact preserved _ _ h
  · exact h

theorem initialRead (n x : Nat) (h : x < 256) :
    lookup (path 8 x) (initial n) =
      if x = 170 ∧ n > 1 then some 2 else if x = 42 ∧ n > 0 then some 1 else none := by
  have a := pathUnique 8 x 170 h (by decide)
  have b := pathUnique 8 x 42 h (by decide)
  unfold initial first
  split <;> split <;> simp [readWrite,emptyRead,a,b] <;> grind

theorem initialHas (n x : Nat) (h : x < 256) :
    (lookup (path 8 x) (initial n)).isSome = has n x := by
  rw [initialRead n x h]
  simp [has]
  split <;> grind

def updated (n x a : Nat) (del : Bool) :=
  change a (path 8 x) del 3 (initial n)

theorem membership (n x y a : Nat) (del : Bool) (hx : x < 256) (hy : y < 256) :
    (lookup (path 8 y) (updated n x a del)).isSome =
    contains n x y (!del && allow a (has n x)) del := by
  rw [updated,putRead,initialHas _ _ hx]
  have eq := pathUnique 8 y x hy hx
  by_cases key : y = x
  · subst y
    cases del <;> cases h : allow a (has n x) <;> simp [contains,initialHas _ _ hx]
  · simp [eq,key,contains,initialHas _ _ hy]

def bitmap (t : Trie Nat) :=
  (lookup (path 8 42) t).isSome.toNat + 2 * (lookup (path 8 170) t).isSome.toNat

theorem rootMask (n x a : Nat) (del : Bool) (hx : x < 256) :
    bitmap (updated n x a del) = mask n x (!del && allow a (has n x)) del := by
  rw [bitmap,membership _ _ _ _ _ hx (by decide),membership _ _ _ _ _ hx (by decide)]
  rfl

theorem outputRoot (k i n x : Nat) (del : Bool) (h : x < 256) :
    (layout k i n x del).head? = some (bitmap (updated n x (k%6) del)) := by
  rw [rootMask _ _ _ _ h]
  rfl

end Machine.DictWrite

namespace Machine.DictRead
open Machine.DictWrite

theorem leaf (n v : Nat) (h : present n v) :
    lookup (path 8 (key v)) (initial n) = some v := by
  simp [present] at h
  have alt : v = 1 ∨ v = 2 := by omega
  rcases alt with rfl | rfl
  · rw [initialRead _ _ (by decide)]
    simp [key,show n > 0 by omega]
  · rw [initialRead _ _ (by decide)]
    simp [key,show n > 1 by omega]

theorem chosen (k i n x : Nat) (hit : pick k i n x ≠ 0) :
    lookup (path 8 (key (pick k i n x))) (initial n) = some (pick k i n x) :=
  leaf n _ (found _ _ _ _ hit).1

theorem options (k i n x v : Nat) :
    v ∈ candidates k i n x ↔ present n v ∧ eligible k i x v := by
  simp only [candidates,List.mem_filter,Bool.and_eq_true]
  constructor
  · exact And.right
  · intro h
    have a := h.1
    simp [present] at a
    refine ⟨?_,h⟩
    repeat' first | split | (simp; omega)

theorem noResult (k i n x : Nat) :
    pick k i n x = 0 ↔ ∀ v, present n v → eligible k i x v = false := by
  constructor
  · intro miss v hv
    apply Classical.byContradiction;intro he
    have mem := (options k i n x v).mpr ⟨hv,by simpa using he⟩
    unfold pick at miss
    cases h : candidates k i n x with
    | nil => simp [h] at mem
    | cons a as =>
      have z := ((options k i n x a).mp (by simp [h])).1
      simp [h] at miss
      simp [present,miss] at z
  · intro h
    apply Classical.byContradiction;intro nonzero
    obtain ⟨hp,he⟩ := found _ _ _ _ nonzero
    have := h _ hp
    simp_all

theorem direct (k i n x : Nat) (kind : k < 4 ∨ k ≥ 9) (hx : x < 256) :
    lookup (path 8 x) (initial n) =
      if pick k i n x = 0 then none else some (pick k i n x) := by
  split
  next miss =>
    have noneMatch := (noResult ..).mp miss
    have a := noneMatch 1
    have b := noneMatch 2
    simp [eligible,show ¬(5 ≤ k ∧ k ≤ 8) by omega,show k ≠ 4 by omega,key,present] at a b
    rw [initialRead _ _ hx]
    split <;> first | omega | split <;> first | rfl | omega
  next hit =>
    simpa only [Machine.DictRead.exact _ _ _ _ kind hit] using chosen _ _ _ _ hit

theorem initialMask (n : Nat) (h : n ≤ 2) :
    bitmap (initial n) = 2^n-1 := by
  rw [bitmap,initialHas _ _ (by decide),initialHas _ _ (by decide)]
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with rfl|rfl|rfl <;> decide

theorem erasedMask (n v : Nat) (h : n ≤ 2) (hit : present n v) :
    bitmap (write none (path 8 (key v)) (initial n)) = (2^n-1)-v := by
  simp [present] at hit
  have : (n = 1 ∧ v = 1) ∨ (n = 2 ∧ v = 1) ∨ (n = 2 ∧ v = 2) := by omega
  rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

def surviving (k i n x : Nat) :=
  let v := pick k i n x
  if removes k ∧ v ≠ 0 then write none (path 8 (key v)) (initial n) else initial n

theorem deleteMask (k i n x : Nat) (del : removes k) (h : n ≤ 2) :
    bitmap (surviving k i n x) = root k n (pick k i n x) := by
  by_cases miss : pick k i n x = 0
  · simp [surviving,root,miss,del,initialMask n h]
  · simp [surviving,root,miss,del,erasedMask _ _ h (found _ _ _ _ miss).1]

theorem deleteRead (k i n x : Nat) (del : removes k) (hit : pick k i n x ≠ 0) :
    lookup (path 8 (key (pick k i n x))) (surviving k i n x) = none := by
  simp [surviving,del,hit,same]

theorem survivors (k i n x y : Nat) (hy : y < 256) (other : y ≠ key (pick k i n x)) :
    lookup (path 8 y) (surviving k i n x) = lookup (path 8 y) (initial n) := by
  have keyOk : key (pick k i n x) < 256 := by unfold key;split <;> decide
  simp only [surviving]
  split <;> simp [readWrite,pathUnique 8 _ _ hy keyOk,other]

theorem undoDelete (k i n x : Nat) (del : removes k) (hit : pick k i n x ≠ 0) :
    write (some (pick k i n x)) (path 8 (key (pick k i n x))) (surviving k i n x) =
      initial n := by
  simp [surviving,del,hit,overwrite _ (initialGood n)]
  simpa only [chosen k i n x hit] using DictWrite.restore _ (initialGood n) (path 8 (key (pick k i n x)))

end Machine.DictRead

namespace Machine.DictPrefix

open DictWrite
variable {α : Type}

def descend : List Bool → Trie α → Trie α
  | [], t => t
  | b::bs, t => descend bs (child b t)

theorem descendGood (p : List Bool) {t : Trie α} (ok : good t) : good (descend p t) := by
  induction p generalizing t with
  | nil => exact ok
  | cons b bs ih => exact ih (childGood b ok)

theorem concat (p q : List Bool) (t : Trie α) :
    descend (p++q) t = descend q (descend p t) := by
  induction p generalizing t with
  | nil => rfl
  | cons b bs ih => exact ih _

theorem cut (p q : List Bool) (t : Trie α) :
    DictWrite.lookup q (descend p t) = DictWrite.lookup (p++q) t := by
  induction p generalizing t with
  | nil => rfl
  | cons b bs ih => exact ih _

theorem editBelow (p q : List Bool) (t : Trie α) (v : Option α) :
    descend p (write v (p++q) t) = write v q (descend p t) := by
  induction p generalizing t with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [descend,write,childJoin,ih]

theorem unrelated (p q : List Bool) (t : Trie α) (ok : good t) (v : Option α)
    (h : ∀ s, p++s ≠ q) : descend p (write v q t) = descend p t := by
  apply equal _ _ (descendGood _ (preserved _ _ ok)) (descendGood _ ok)
  intro s; rw [cut,cut,different _ _ _ _ (h s)]

def retain : List Bool → Trie α → Trie α
  | [], t => t
  | false::ps, t => join none (retain ps t) .empty
  | true::ps, t => join none .empty (retain ps t)

theorem retainGood (p : List Bool) {t : Trie α} (ok : good t) :
    good (retain p t) := by
  induction p with
  | nil => exact ok
  | cons b bs ih =>
    cases b
    · exact joinGood _ ih (by trivial)
    · exact joinGood _ (by trivial) ih

theorem retainCut (p : List Bool) (t : Trie α) : descend p (retain p t) = t := by
  induction p with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [descend,retain,childJoin,ih]

theorem retainRead (p q : List Bool) (t : Trie α) :
    DictWrite.lookup (p++q) (retain p (descend p t)) = DictWrite.lookup (p++q) t := by
  rw [← cut,retainCut,cut]

theorem outside (p q : List Bool) (t : Trie α) (h : ∀ s, p++s ≠ q) :
    DictWrite.lookup q (retain p t) = none := by
  induction p generalizing q with
  | nil => exact False.elim (h q (by simp))
  | cons b ps ih =>
    cases q with
    | nil => cases b <;> simp [retain,DictWrite.lookup,payloadJoin]
    | cons c qs =>
      cases b <;> cases c <;> simp_all [retain,DictWrite.lookup,childJoin,emptyRead]

def bin (xs : List Nat) := xs.map (· == 1)

theorem inverse (xs : List Nat) (ok : Numbers.binary xs) :
    (bin xs).map Bool.toNat = xs := by
  unfold bin
  rw [List.map_map]
  refine Eq.trans (List.map_congr_left ?_) (List.map_id xs)
  intro i hi
  have h := ok i hi
  have alt : i = 0 ∨ i = 1 := by omega
  rcases alt with rfl|rfl <;> rfl

theorem binInjective (xs ys : List Nat) (a : Numbers.binary xs) (b : Numbers.binary ys) :
    bin xs = bin ys ↔ xs = ys := by
  constructor
  · intro eq;rw [← inverse _ a,← inverse _ b,eq]
  · rintro rfl;rfl

def short (n : Nat) : Trie Nat :=
  let t := if n ≥ 1 then write (some 1) (bin [0,1,0]) .empty else .empty
  if n ≥ 2 then write (some 2) (bin [1,1,0]) t else t

theorem prefixRead (n : Nat) (s : List Nat) (ok : Numbers.binary s) :
    (DictWrite.lookup (bin (s.take 3)) (short n)).getD 0 = lookup n s := by
  have h : Numbers.binary (s.take 3) := fun a ha => ok a (List.mem_of_mem_take ha)
  have one := binInjective _ [0,1,0] h (by simp [Numbers.binary])
  have two := binInjective _ [1,1,0] h (by simp [Numbers.binary])
  simp only [short,lookup]
  split <;> split <;> simp [readWrite,emptyRead,one,two] <;> grind

theorem splitMatch (n : Nat) (s : List Nat) (ok : Numbers.binary s) (hit : lookup n s ≠ 0) :
    ∃ p q, s = p++q ∧ p.length = 3 ∧ q = s.drop 3 ∧
      payload (descend (bin p) (short n)) = some (lookup n s) := by
  obtain ⟨size,splitEq⟩ := consumed n s hit
  refine ⟨s.take 3,s.drop 3,splitEq.symm,by simp [size],rfl,?_⟩
  have a := prefixRead n s ok
  have b := cut (bin (s.take 3)) [] (short n)
  simp [DictWrite.lookup] at b
  rw [b]
  cases h : DictWrite.lookup (bin (s.take 3)) (short n) <;> simp [h] at a ⊢ <;> omega

end Machine.DictPrefix

namespace Machine.DictPrefix

open DictWrite
variable {α : Type}

-- Collapse maximal chains of unary nodes with no value. Labels are
-- bit lists, independent of any cell header or edge-length encoding.
inductive Packed (α : Type) where
  | empty
  | edge (label : List Bool) (value : Option α) (zero one : Packed α)
  deriving DecidableEq

def prepend (b : Bool) : Packed α → Packed α
  | .empty => .empty
  | .edge p v l r => .edge (b::p) v l r

def branch : Option α → Packed α → Packed α → Packed α
  | none, .empty, r => prepend true r
  | none, l, .empty => prepend false l
  | v, l, r => .edge [] v l r

def compact : Trie α → Packed α
  | .empty => .empty
  | .node v l r => branch v (compact l) (compact r)

def expand : Packed α → Trie α
  | .empty => .empty
  | .edge p v l r => retain p (join v (expand l) (expand r))

def minimal : Packed α → Prop
  | .empty => True
  | .edge _ v l r => minimal l ∧ minimal r ∧ (v ≠ none ∨ l ≠ .empty ∧ r ≠ .empty)

theorem prependExpands (b : Bool) (t : Packed α) :
    expand (prepend b t) = retain [b] (expand t) := by
  cases t <;> cases b <;> rfl

theorem branchExpands (v : Option α) (l r : Packed α) :
    expand (branch v l r) = join v (expand l) (expand r) := by
  unfold branch
  split
  · rw [prependExpands];rfl
  · rw [prependExpands];rfl
  · rfl

theorem expandGood (t : Packed α) : good (expand t) := by
  induction t with
  | empty => trivial
  | edge p v l r hl hr => exact retainGood _ (joinGood _ hl hr)

theorem compactExpand (t : Trie α) (ok : good t) : expand (compact t) = t := by
  induction t with
  | empty => rfl
  | node v l r hl hr =>
    rw [compact,branchExpands,hl ok.1,hr ok.2.1]
    exact rebuild ok

theorem prependMinimal (b : Bool) {t : Packed α} (h : minimal t) :
    minimal (prepend b t) := by cases t <;> exact h

theorem compactMinimal (t : Trie α) : minimal (compact t) := by
  induction t with
  | empty => trivial
  | node v l r hl hr =>
    rw [compact]
    unfold branch
    split
    · exact prependMinimal _ hr
    · exact prependMinimal _ hl
    · rw [minimal];grind

theorem compactJoin (v : Option α) (l r : Trie α) :
    compact (join v l r) = branch v (compact l) (compact r) := by
  unfold join;split <;> rfl

theorem prependTree (b : Bool) (t : Trie α) :
    compact (retain [b] t) = prepend b (compact t) := by
  cases b
  · rw [retain,compactJoin]
    simp only [retain,compact]
    cases compact t <;> rfl
  · rw [retain,compactJoin];rfl

theorem chain (p : List Bool) (t : Trie α) :
    compact (retain p t) = p.foldr prepend (compact t) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    rw [List.foldr_cons,← ih,← prependTree]
    cases b <;> rfl

theorem prefixLabel (p q : List Bool) (v : Option α) (l r : Packed α) :
    p.foldr prepend (.edge q v l r) = .edge (p++q) v l r := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [ih,prepend]

theorem expandCompact (t : Packed α) (h : minimal t) : compact (expand t) = t := by
  induction t with
  | empty => rfl
  | edge p v l r hl hr =>
    rw [minimal] at h
    rw [expand,chain,compactJoin,hl h.1,hr h.2.1]
    have b : branch v l r = .edge [] v l r := by unfold branch;split <;> grind
    simp [b,prefixLabel]

theorem canonical (t u : Packed α) (a : minimal t) (b : minimal u)
    (h : ∀ k, DictWrite.lookup k (expand t) = DictWrite.lookup k (expand u)) : t = u := by
  rw [← expandCompact t a,← expandCompact u b,equal _ _ (expandGood _) (expandGood _) h]

def strip : List Bool → List Bool → Option (List Bool)
  | [], k => some k
  | _::_, [] => none
  | b::ps, c::ks => if b = c then strip ps ks else none

theorem stripped (p k s : List Bool) : strip p k = some s ↔ k = p ++ s := by
  induction p generalizing k with
  | nil => simp [strip]
  | cons b ps ih =>
    cases k with
    | nil => simp [strip]
    | cons c ks => by_cases h : b = c <;> simp [strip,h,ih,Ne.symm]

theorem skip (p k : List Bool) (t : Trie α) :
    DictWrite.lookup k (retain p t) = (strip p k).bind (fun q => DictWrite.lookup q t) := by
  cases h : strip p k with
  | none =>
    apply outside
    intro s eq
    have := (stripped p k s).mpr eq.symm
    simp [h] at this
  | some s => rw [(stripped p k s).mp h,← cut,retainCut];rfl

def seek : Packed α → List Bool → Option α
  | .empty, _ => none
  | .edge p v l r, k =>
    match strip p k with
    | none => none
    | some [] => v
    | some (false::ks) => seek l ks
    | some (true::ks) => seek r ks

theorem traversal (t : Packed α) (k : List Bool) :
    seek t k = DictWrite.lookup k (expand t) := by
  induction t generalizing k with
  | empty => simp [seek,expand,emptyRead]
  | edge p v l r hl hr =>
    rw [expand,skip,seek]
    cases h : strip p k with
    | none => rfl
    | some xs =>
      cases xs with
      | nil => exact (payloadJoin _ _ _).symm
      | cons b ks => cases b <;> simp [DictWrite.lookup,childJoin,hl,hr]

theorem compactRead (t : Trie α) (h : good t) (k : List Bool) :
    seek (compact t) k = DictWrite.lookup k t := by rw [traversal,compactExpand _ h]

def adjust (v : Option α) (k : List Bool) (t : Packed α) := compact (write v k (expand t))

theorem compressedWrite (v : Option α) (k j : List Bool) (t : Packed α) :
    seek (adjust v k t) j = if j = k then v else seek t j := by
  rw [adjust,compactRead _ (preserved _ _ (expandGood _)),readWrite,traversal]

theorem compressedUndo (v : Option α) (k : List Bool) (t : Packed α) (ok : minimal t) :
    adjust (seek t k) k (adjust v k t) = t := by
  apply canonical (adjust (seek t k) k (adjust v k t)) t (compactMinimal _) ok
  intro j
  simp only [← traversal,compressedWrite]
  by_cases h : j = k <;> simp [h]

end Machine.DictPrefix

namespace Machine.DictWrite
open DictPrefix

-- Compare the labeled trees at corresponding paths. An unchanged
-- subtree is shared, a surviving changed edge is allocated once.
def fresh (prior : Packed Nat) : Packed Nat → Nat
  | .empty => 0
  | .edge p v l r =>
    if prior = .edge p v l r then 0
    else match prior with
    | .empty => 1 + fresh .empty l + fresh .empty r
    | .edge _ _ a b => 1 + fresh a l + fresh b r

def visits : Packed Nat → List Bool → Nat
  | .empty, _ => 0
  | .edge p _ l r, k =>
    match strip p k with
    | some (false::ks) => 1 + visits l ks
    | some (true::ks) => 1 + visits r ks
    | _ => 1

theorem shared (t : Packed Nat) : fresh t t = 0 := by
  cases t <;> simp [fresh]

theorem singleton :
    compact (initial 1) = Packed.edge (path 8 42) (some 1) .empty .empty := by decide

theorem fork :
    compact (initial 2) = Packed.edge [] none
      (.edge (path 7 42) (some 1) .empty .empty)
      (.edge (path 7 42) (some 2) .empty .empty) := by decide

theorem cold (n x : Nat) (small : n ≤ 2) (key : x = 42 ∨ x = 170) :
    visits (compact (initial n)) (path 8 x) = n := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl|rfl|rfl <;> rcases key with rfl|rfl <;> decide

def candidate (n x : Nat) (put del : Bool) :=
  if del then write none (path 8 x) (initial n)
  else if put then write (some 3) (path 8 x) (initial n) else initial n

theorem nodeCount (n x : Nat) (put del : Bool) (small : n ≤ 2)
    (key : x = 42 ∨ x = 170) :
    fresh (compact (initial n)) (compact (candidate n x put del)) = nodes n (has n x) put del := by
  have alt : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases alt with rfl|rfl|rfl <;> rcases key with rfl|rfl <;>
    cases put <;> cases del <;> decide

theorem conditional (n x a : Nat) (del : Bool) (hx : x < 256) :
    updated n x a del = candidate n x (!del && allow a (has n x)) del := by
  unfold updated change candidate
  rw [initialHas _ _ hx]
  cases del <;> simp

theorem writeCharges (k n x : Nat) (del : Bool) (small : n ≤ 2)
    (key : x = 42 ∨ x = 170) :
    let prior := compact (initial n)
    let post := compact (updated n x (k%6) del)
    charges k n x del = List.replicate (visits prior (path 8 x)) 100 ++
      (if del ∧ n = 2 then [100] else []) ++ List.replicate (fresh prior post) 500 ++ [5] := by
  simp only [conditional _ _ _ _ (show x < 256 by omega),cold _ _ small key,
    nodeCount _ _ _ _ small key,charges]

theorem writeAmount (k n x : Nat) (del : Bool) (small : n ≤ 2)
    (key : x = 42 ∨ x = 170) :
    let prior := compact (initial n)
    let post := compact (updated n x (k%6) del)
    (charges k n x del).sum = visits prior (path 8 x) * 100 +
      (if del ∧ n = 2 then 100 else 0) + fresh prior post * 500 + 5 := by
  rw [writeCharges _ _ _ _ small key]
  split <;> simp [List.sum_replicate_nat,Nat.add_assoc]

end Machine.DictWrite

namespace Machine.Page

theorem builderSpend (g n : Nat) (cs : List Nat) :
    charge g n cs = Builder.spend g n cs := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih => simp [charge,Builder.spend,ih,gt_iff_lt]

theorem threshold (g : Nat) (cs : List Nat) :
    g < charge g 0 cs ↔ g < cs.sum := by
  rw [builderSpend,← Nat.not_le,Builder.reached]
  simp

theorem firstUnpaid (g : Nat) (cs : List Nat) (h : g < cs.sum) :
    ∃ a c b, cs = a++c::b ∧ a.sum ≤ g ∧ g < a.sum+c ∧ charge g 0 cs = a.sum+c := by
  have over := (threshold g cs).mpr h
  rw [builderSpend] at over ⊢
  simpa using Builder.firstWitness _ _ _ (Nat.zero_le _) over

theorem status (g e : Nat) (cs out : List Nat) :
    let used := charge g 0 cs
    (if g < used then (14,used,[used]) else if e ≠ 0 then (e,used,[0]) else (0,used,out)).1 = 0
      ↔ e = 0 ∧ cs.sum ≤ g := by
  simp only [threshold]
  split <;> first | omega | split <;> simp_all
  all_goals simp_all

end Machine.Page

namespace Machine.DictRead

theorem success (k i n x t g : Nat) :
    let v := pick k i n x
    (run k i n x t g).1 = 0 ↔
      t = 0 ∧ 26 + (reads k i n x v).sum + (continuation k i v).sum ≤ g := by
  simp only [run,Page.status]
  by_cases h : t = 0
  · simp [h,Nat.add_assoc]
  · by_cases a : t = 1 <;> by_cases b : t = 4 <;> simp [h,a,b]

end Machine.DictRead

namespace Machine.DictWrite

theorem success (k i n x t g : Nat) :
    (run k i n x t g).1 = 0 ↔
      fault t = 0 ∧ (setup k t).sum + 26 + (charges k n x (t == 5)).sum ≤ g := by
  simp only [run,Page.status]
  by_cases h : fault t = 0 <;> simp [h,Nat.add_assoc]

theorem structuralCost (k i n x t g : Nat) (small : n ≤ 2) (key : x = 42 ∨ x = 170) :
    let prior := DictPrefix.compact (initial n)
    let post := DictPrefix.compact (updated n x (k%6) (t == 5))
    (run k i n x t g).1 = 0 ↔ fault t = 0 ∧
      (setup k t).sum + 26 + visits prior (path 8 x)*100 +
        (if t = 5 ∧ n = 2 then 100 else 0) + fresh prior post * 500 + 5 ≤ g := by
  simp only [success,writeAmount _ _ _ _ small key,beq_iff_eq,Nat.add_assoc]

end Machine.DictWrite

namespace Machine.DictPrefix

theorem success (k n x t g : Nat) :
    let e := error k t (lookup n (bits x))
    (run k n x t g).1 = 0 ↔ e = 0 ∧ base k + (cost k n x t e).sum + 5 ≤ g := by
  simp only [run,Page.status]
  by_cases h : error k t (lookup n (bits x)) = 0 <;> simp [h,Nat.add_assoc]

end Machine.DictPrefix

#print axioms Machine.DictWrite.payloadJoin
#print axioms Machine.DictWrite.childJoin
#print axioms Machine.DictWrite.childGood
#print axioms Machine.DictWrite.joinGood
#print axioms Machine.DictWrite.rebuild
#print axioms Machine.DictWrite.preserved
#print axioms Machine.DictWrite.emptyRead
#print axioms Machine.DictWrite.same
#print axioms Machine.DictWrite.different
#print axioms Machine.DictWrite.readWrite
#print axioms Machine.DictWrite.nullTrie
#print axioms Machine.DictWrite.equal
#print axioms Machine.DictWrite.restore
#print axioms Machine.DictWrite.overwrite
#print axioms Machine.DictWrite.commute
#print axioms Machine.DictWrite.pathLength
#print axioms Machine.DictWrite.pathRead
#print axioms Machine.DictWrite.pathUnique
#print axioms Machine.DictWrite.putGood
#print axioms Machine.DictWrite.putRead
#print axioms Machine.DictWrite.putUndo
#print axioms Machine.DictWrite.initialGood
#print axioms Machine.DictWrite.initialRead
#print axioms Machine.DictWrite.initialHas
#print axioms Machine.DictWrite.membership
#print axioms Machine.DictWrite.rootMask
#print axioms Machine.DictWrite.outputRoot
#print axioms Machine.DictWrite.shared
#print axioms Machine.DictWrite.singleton
#print axioms Machine.DictWrite.fork
#print axioms Machine.DictWrite.cold
#print axioms Machine.DictWrite.nodeCount
#print axioms Machine.DictWrite.conditional
#print axioms Machine.DictWrite.writeCharges
#print axioms Machine.DictWrite.writeAmount
#print axioms Machine.DictWrite.success
#print axioms Machine.DictWrite.structuralCost
#print axioms Machine.DictRead.leaf
#print axioms Machine.DictRead.chosen
#print axioms Machine.DictRead.options
#print axioms Machine.DictRead.noResult
#print axioms Machine.DictRead.direct
#print axioms Machine.DictRead.initialMask
#print axioms Machine.DictRead.erasedMask
#print axioms Machine.DictRead.deleteMask
#print axioms Machine.DictRead.deleteRead
#print axioms Machine.DictRead.survivors
#print axioms Machine.DictRead.undoDelete
#print axioms Machine.DictRead.success
#print axioms Machine.DictPrefix.descendGood
#print axioms Machine.DictPrefix.concat
#print axioms Machine.DictPrefix.cut
#print axioms Machine.DictPrefix.editBelow
#print axioms Machine.DictPrefix.unrelated
#print axioms Machine.DictPrefix.retainGood
#print axioms Machine.DictPrefix.retainCut
#print axioms Machine.DictPrefix.retainRead
#print axioms Machine.DictPrefix.outside
#print axioms Machine.DictPrefix.inverse
#print axioms Machine.DictPrefix.binInjective
#print axioms Machine.DictPrefix.prefixRead
#print axioms Machine.DictPrefix.splitMatch
#print axioms Machine.DictPrefix.prependExpands
#print axioms Machine.DictPrefix.branchExpands
#print axioms Machine.DictPrefix.expandGood
#print axioms Machine.DictPrefix.compactExpand
#print axioms Machine.DictPrefix.prependMinimal
#print axioms Machine.DictPrefix.compactMinimal
#print axioms Machine.DictPrefix.compactJoin
#print axioms Machine.DictPrefix.prependTree
#print axioms Machine.DictPrefix.chain
#print axioms Machine.DictPrefix.prefixLabel
#print axioms Machine.DictPrefix.expandCompact
#print axioms Machine.DictPrefix.canonical
#print axioms Machine.DictPrefix.stripped
#print axioms Machine.DictPrefix.skip
#print axioms Machine.DictPrefix.traversal
#print axioms Machine.DictPrefix.compactRead
#print axioms Machine.DictPrefix.compressedWrite
#print axioms Machine.DictPrefix.compressedUndo
#print axioms Machine.DictPrefix.success
#print axioms Machine.Page.builderSpend
#print axioms Machine.Page.threshold
#print axioms Machine.Page.firstUnpaid
#print axioms Machine.Page.status

namespace Machine.DataSize

-- The input supplies stable identifiers for representations. A slice
-- places only its references in the initial work list.
structure Graph where
  edges : Nat → List Nat
  width : Nat → Nat

inductive Reach (G : Graph) (roots : List Nat) : Nat → Prop where
  | root (v : Nat) (inside : v ∈ roots) : Reach G roots v
  | child {u v : Nat} (prior : Reach G roots u) (edge : v ∈ G.edges u) : Reach G roots v

def scan (G : Graph) : Nat → List Nat → List Nat → List Nat
  | 0, seen, _ => seen
  | _+1, seen, [] => seen
  | k+1, seen, x::xs =>
    if x ∈ seen then scan G k seen xs
    else scan G k (x::seen) (G.edges x ++ xs)

def marked (seen todo : List Nat) (v : Nat) := v ∈ seen ∨ v ∈ todo

structure Inv (G : Graph) (roots seen todo : List Nat) : Prop where
  nodup : seen.Nodup
  sound : ∀ v, marked seen todo v → Reach G roots v
  start : ∀ v ∈ roots, marked seen todo v
  links : ∀ v ∈ seen, ∀ u ∈ G.edges v, marked seen todo u

variable {G : Graph} {roots seen todo : List Nat} {x : Nat}

theorem beginScan (G : Graph) (roots : List Nat) : Inv G roots [] roots where
  nodup := by simp
  sound v h := .root v (by simpa [marked] using h)
  start _ h := Or.inr h
  links := by simp

theorem skipSeen (h : Inv G roots seen (x::todo)) (old : x ∈ seen) :
    Inv G roots seen todo := by
  have same (v : Nat) : marked seen (x::todo) v ↔ marked seen todo v := by
    simp [marked]
    grind
  exact ⟨h.nodup,fun v hv => h.sound v ((same v).mpr hv),
    fun v hv => (same v).mp (h.start v hv),fun v hv u hu => (same u).mp (h.links v hv u hu)⟩

theorem visit (h : Inv G roots seen (x::todo)) (new : x ∉ seen) :
    Inv G roots (x::seen) (G.edges x ++ todo) := by
  have hx := h.sound x (Or.inr (by simp))
  have step (v : Nat) : marked (x::seen) (G.edges x ++ todo) v ↔
      marked seen (x::todo) v ∨ v ∈ G.edges x := by simp [marked];grind
  refine ⟨List.nodup_cons.mpr ⟨new,h.nodup⟩,?_,?_,?_⟩
  · intro v hv
    exact ((step v).mp hv).elim (h.sound v) (fun edge => .child hx edge)
  · intro v hv
    exact (step v).mpr (Or.inl (h.start v hv))
  · intro v hv u hu
    rw [step]
    rcases List.mem_cons.mp hv with rfl|old
    · exact Or.inr hu
    · exact Or.inl (h.links v old u hu)

theorem done (h : Inv G roots seen []) (v : Nat) :
    v ∈ seen ↔ Reach G roots v := by
  refine ⟨fun hv => h.sound v (Or.inl hv),?_⟩
  intro reach
  induction reach with
  | root v hv => simpa [marked] using h.start v hv
  | child prior edge ih => simpa [marked] using h.links _ ih _ edge

structure FiniteGraph (G : Graph) (roots all : List Nat) : Prop where
  covers : ∀ v, Reach G roots v → v ∈ all
  bounded : ∀ v, Reach G roots v → (G.edges v).length ≤ 4

variable {all : List Nat}

theorem progress (f : FiniteGraph G roots all) (h : Inv G roots seen (x::todo))
    (new : x ∉ seen) : seen.length < all.length := by
  have a := visit h new
  have sub : x::seen ⊆ all := fun _ hv => f.covers _ (a.sound _ (Or.inl hv))
  have b := List.Nodup.length_le_of_subset a.nodup sub
  simp at b;omega

theorem completeScan (f : FiniteGraph G roots all) (h : Inv G roots seen todo) (k : Nat)
    (fuel : todo.length + 4*(all.length-seen.length) ≤ k) :
    Inv G roots (scan G k seen todo) [] := by
  induction k generalizing seen todo with
  | zero =>
    have eq : todo = [] := List.length_eq_zero_iff.mp (by omega)
    subst todo;exact h
  | succ k ih =>
    cases todo with
    | nil => exact h
    | cons x xs =>
      simp only [List.length_cons] at fuel
      rw [scan]
      split
      next old => exact ih (skipSeen h old) (by omega)
      next new =>
        have limit := f.bounded x (h.sound x (Or.inr (by simp)))
        have room := progress f h new
        apply ih (visit h new)
        rw [List.length_append,List.length_cons]
        omega

def measure (G : Graph) (roots all : List Nat) :=
  scan G (roots.length + 4*all.length) [] roots

theorem finishes (f : FiniteGraph G roots all) : Inv G roots (measure G roots all) [] :=
  completeScan f (beginScan _ _) _ (by simp)

theorem once (f : FiniteGraph G roots all) : (measure G roots all).Nodup := (finishes f).nodup

theorem reached (f : FiniteGraph G roots all) (v : Nat) :
    v ∈ measure G roots all ↔ Reach G roots v := done (finishes f) _

theorem exactNodes (f : FiniteGraph G roots all) (ids : List Nat) (nd : ids.Nodup)
    (valid : ∀ v, v ∈ ids ↔ Reach G roots v) : (measure G roots all).Perm ids :=
  List.perm_ext_iff_of_nodup (once f) nd |>.mpr (fun v => (reached f v).trans (valid v).symm)

def totals (G : Graph) (ids : List Nat) :=
  (ids.length,(ids.map G.width).sum,(ids.map (fun v => (G.edges v).length)).sum)

theorem reorder (G : Graph) {xs ys : List Nat} (p : xs.Perm ys) :
    totals G xs = totals G ys := by
  unfold totals
  rw [p.length_eq,(p.map G.width).sum_nat,(p.map (fun v => (G.edges v).length)).sum_nat]

theorem changeRoots {other keys : List Nat} (f : FiniteGraph G roots all)
    (f' : FiniteGraph G other keys) (same : ∀ i, i ∈ roots ↔ i ∈ other) :
    totals G (measure G roots all) = totals G (measure G other keys) := by
  apply reorder
  apply exactNodes f _ (once f')
  intro i
  rw [reached f']
  constructor
  · intro h
    induction h with
    | root x hx => exact .root _ ((same x).mpr hx)
    | child _ edge ih => exact .child ih edge
  · intro h
    induction h with
    | root x hx => exact .root _ ((same x).mp hx)
    | child _ edge ih => exact .child ih edge

-- Witness identifiers. Every one-bit branch points to the same tail.
def witness (d : Nat) : Graph :=
  ⟨fun i => if i < d then if i+1 < d then [i+1] else [] else [0],
    fun i => if i < d then 0 else 1⟩

def indices (s d : Nat) := List.range d ++ (branches s d).eraseDups

def shape (s d : Nat) := (s = 0 ↔ d = 0) ∧ (s = 5 → 4 ≤ d)

theorem index (s d i : Nat) : i ∈ indices s d ↔ i < d ∨ i ∈ branches s d := by
  simp [indices]

theorem high (s d i : Nat) (h : i ∈ branches s d) : i = d ∨ i = d+1 := by
  unfold branches at h
  repeat' first | split at h | (simp at h <;> omega)

theorem splitDistinct (s d : Nat) : (branches s d).eraseDups.Nodup := by
  unfold branches
  split
  · simp [List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]
  · split
    · simp [List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]
    · split <;> simp [List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop,show (d+1 == d) = false by simp,show (d == d+1) = false by simp]

theorem uniqueIndices (s d : Nat) : (indices s d).Nodup := by
  rw [indices,List.nodup_append]
  refine ⟨List.nodup_range,splitDistinct _ _,?_⟩
  intro a ha b hb
  have := high _ _ _ (List.mem_eraseDups.mp hb)
  rw [List.mem_range] at ha
  omega

theorem rootIndex (s d i : Nat) (ok : shape s d) (h : i ∈ rootRefs s d) :
    i ∈ indices s d := by
  rw [index]
  unfold shape at ok
  unfold rootRefs at h
  split at h
  · simp [List.mem_replicate] at h
    omega
  · split at h
    · simp at h;omega
    · exact Or.inr h

theorem childIndex (s d i j : Nat) (ok : shape s d) (h : i ∈ indices s d)
    (edge : j ∈ (witness d).edges i) : j ∈ indices s d := by
  rw [index] at h ⊢
  left
  simp only [witness] at edge
  split at edge
  · split at edge <;> simp at edge <;> omega
  · simp at edge
    by_cases hs : s = 0
    · simp [hs,branches] at h;omega
    · unfold shape at ok;omega

theorem finite (s d : Nat) (ok : shape s d) :
    FiniteGraph (witness d) (rootRefs s d) (indices s d) where
  covers i h := by
    induction h with
    | root i hi => exact rootIndex _ _ _ ok hi
    | child _ edge ih => exact childIndex _ _ _ _ ok ih edge
  bounded v _ := by simp [witness];split <;> first | decide | split <;> simp

theorem firstTail (s d : Nat) (ok : shape s d) (pos : 0 < d) :
    Reach (witness d) (rootRefs s d) 0 := by
  by_cases small : s < 6
  · apply Reach.root
    have n : s ≠ 0 := fun h => Nat.ne_of_gt pos (ok.1.mp h)
    by_cases few : s < 5
    · simp [rootRefs,few,n]
    · simp [rootRefs,show s = 5 by omega]
  · have hb : d ∈ rootRefs s d := by
      simp only [rootRefs,branches]
      split <;> first | omega | split
      all_goals repeat' first | split | omega | simp
    exact .child (.root _ hb) (by simp [witness])

theorem inTail (s d i : Nat) (ok : shape s d) (h : i < d) :
    Reach (witness d) (rootRefs s d) i := by
  induction i with
  | zero => exact firstTail _ _ ok h
  | succ i ih => exact .child (ih (by omega)) (by simp [witness,h,show i < d by omega])

theorem accessible (s d i : Nat) (ok : shape s d) (h : i ∈ indices s d) :
    Reach (witness d) (rootRefs s d) i := by
  rw [index] at h
  cases h with
  | inl h => exact inTail _ _ _ ok h
  | inr h =>
    apply Reach.root
    have hs : ¬s < 6 := by intro lo;simp [branches,lo] at h
    simp [rootRefs,show ¬s < 5 by omega,show s ≠ 5 by omega,h]

theorem traversed (s d : Nat) (ok : shape s d) :
    (measure (witness d) (rootRefs s d) (indices s d)).Perm (indices s d) :=
  exactNodes (finite _ _ ok) _ (uniqueIndices _ _)
    (fun i => ⟨accessible _ _ _ ok,(finite _ _ ok).covers i⟩)

theorem constantSum (f : Nat → Nat) (xs : List Nat) (c : Nat)
    (h : ∀ x ∈ xs, f x = c) : (xs.map f).sum = xs.length * c := by
  rw [List.map_eq_replicate_iff.mpr h,List.sum_replicate_nat]

def degree (d i : Nat) := ((witness d).edges i).length

theorem tailEdges (d : Nat) :
    ((List.range d).map (degree d)).sum = d-1 := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [List.range_succ,List.map_append,List.sum_append]
    have h (i : Nat) (inside : i ∈ List.range d) : degree (d+1) i = 1 := by
      have hi := List.mem_range.mp inside
      simp [degree,witness,hi,show i < d+1 by omega]
    rw [constantSum _ _ _ h]
    simp [degree,witness]

theorem witnessTotals (s d : Nat) :
    totals (witness d) (indices s d) =
      (d+distinct s d,distinct s d,d-1+distinct s d) := by
  have a (i : Nat) (hi : i ∈ List.range d) : (witness d).width i = 0 := by
    simp [witness,List.mem_range.mp hi]
  have b (i : Nat) (hi : i ∈ (branches s d).eraseDups) : (witness d).width i = 1 := by
    have := high _ _ _ (List.mem_eraseDups.mp hi)
    simp [witness,show ¬i < d by omega]
  have c (i : Nat) (hi : i ∈ (branches s d).eraseDups) : degree d i = 1 := by
    have := high _ _ _ (List.mem_eraseDups.mp hi)
    simp [degree,witness,show ¬i < d by omega]
  simp only [totals,indices,List.length_append,List.length_range,List.map_append,List.sum_append]
  have e : (fun v => ((witness d).edges v).length) = degree d := rfl
  rw [e]
  rw [constantSum _ _ _ a,constantSum _ _ _ b,tailEdges,constantSum _ _ _ c]
  simp [distinct]

def seenIds (s d : Nat) := measure (witness d) (rootRefs s d) (indices s d)

theorem rootFresh (s d : Nat) (ok : shape s d) : d+2 ∉ seenIds s d := by
  rw [seenIds,(traversed s d ok).mem_iff,index]
  intro h
  cases h with
  | inl bad => omega
  | inr branch => have := high _ _ _ branch;omega

def observation (t s w d : Nat) :=
  if t = 1 then (0,0,0)
  else
    let (n,b,r) := totals (witness d) (seenIds s d)
    (n + (if t = 3 then 1 else 0),w+b,(rootRefs s d).length+r)

theorem agrees (t s w d : Nat) (ok : shape s d) :
    observation t s w d = (cells t s d,bits t s w d,refs t s d) := by
  simp only [observation,seenIds,reorder _ (traversed s d ok),witnessTotals,cells,bits,refs]
  split <;> first | rfl | simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem workBound (s d : Nat) :
    (rootRefs s d).length + 4*(indices s d).length ≤ 4+4*(d+2) := by
  have r : (rootRefs s d).length ≤ 4 := by
    unfold rootRefs branches
    repeat' first | split | (simp <;> omega)
  have k : distinct s d ≤ 2 := by
    by_cases lo : s < 6
    · rw [ordinary _ _ lo];decide
    by_cases a : s = 8
    · rw [a,equalChildren];decide
    by_cases b : s = 7
    · rw [b,repeatedChildren];decide
    have eq : branches s d = branches 6 d := by simp [branches,lo,a,b]
    unfold distinct;rw [eq];exact Nat.le_of_eq (differentChildren d)
  simp only [indices,List.length_append,List.length_range]
  unfold distinct at k
  omega

-- The limit consumes a token only on first sight of a representation.
-- On a miss with no tokens left, stop before adding the unpaid node.
def limited (G : Graph) (cap : Nat) : Nat → List Nat → List Nat → Bool × List Nat
  | 0, seen, _ => (true,seen)
  | _+1, seen, [] => (true,seen)
  | k+1, seen, x::xs =>
    if x ∈ seen then limited G cap k seen xs
    else if seen.length = cap then (false,seen)
    else limited G cap k (x::seen) (G.edges x ++ xs)

theorem extension (G : Graph) (k : Nat) (seen todo : List Nat) :
    ∃ added, scan G k seen todo = added ++ seen := by
  induction k generalizing seen todo with
  | zero => exact ⟨[],rfl⟩
  | succ k ih =>
    cases todo with
    | nil => exact ⟨[],rfl⟩
    | cons x xs =>
      rw [scan]
      split
      · exact ih _ _
      · obtain ⟨a,h⟩ := ih (x::seen) (G.edges x ++ xs)
        exact ⟨a++[x],by simp [h]⟩

theorem stop (G : Graph) (k cap : Nat) (seen todo : List Nat) (ok : seen.length ≤ cap) :
    let full := scan G k seen todo
    let out := limited G cap k seen todo
    out = (decide (full.length ≤ cap),full.drop (full.length-cap)) := by
  induction k generalizing seen todo with
  | zero => simp [scan,limited,ok,Nat.sub_eq_zero_of_le ok]
  | succ k ih =>
    cases todo with
    | nil => simp [scan,limited,ok,Nat.sub_eq_zero_of_le ok]
    | cons x xs =>
      simp only [scan,limited]
      split
      · exact ih _ _ ok
      · split
        next eq =>
          obtain ⟨a,h⟩ := extension G k (x::seen) (G.edges x ++ xs)
          rw [h]
          have s : (a ++ x::seen).length - cap = a.length+1 := by simp;omega
          have gt : ¬(a ++ x::seen).length ≤ cap := by omega
          rw [s,decide_eq_false gt,List.drop_append]
          simp [List.drop_eq_nil_of_le]
        next diff => exact ih _ _ (by simp;omega)

def boundedScan (G : Graph) (roots all : List Nat) (cap : Nat) :=
  limited G cap (roots.length + 4*all.length) [] roots

theorem limitedResult (G : Graph) (roots all : List Nat) (cap : Nat) :
    let full := measure G roots all
    boundedScan G roots all cap = (decide (full.length ≤ cap),full.drop (full.length-cap)) :=
  stop G _ cap [] roots (by simp)

theorem conservedFuel (f : FiniteGraph G roots all) (cap : Nat) :
    let out := boundedScan G roots all cap
    out.2.Nodup ∧ (∀ i ∈ out.2, Reach G roots i) ∧
      out.2.length = min cap (measure G roots all).length := by
  rw [limitedResult]
  refine ⟨(once f).drop,fun i hi => (reached f i).mp (List.mem_of_mem_drop hi),?_⟩
  simp only [List.length_drop];omega

def budget (n x : Nat) := if x = 40 then n else x

-- The root of a cell consumes one token. The slice itself consumes none.
def charged (t s d x : Nat) :=
  let cap := budget (cells t s d) x
  let own := if t = 3 then 1 else 0
  let res := boundedScan (witness d) (rootRefs s d) (indices s d) (cap-own)
  if t = 1 then (true,0) else (decide (own ≤ cap) && res.1,min cap own + res.2.length)

theorem charges (t s d x : Nat) (ok : shape s d) :
    let n := cells t s d
    charged t s d x = (decide (visits n x = n),visits n x) := by
  have l : (measure (witness d) (rootRefs s d) (indices s d)).length = d + distinct s d :=
    (traversed s d ok).length_eq.trans (by simp [indices,distinct])
  simp only [charged,limitedResult,List.length_drop,l,cells,visits,budget]
  by_cases a : t = 1 <;> by_cases b : t = 3 <;> by_cases c : x = 40 <;> simp [a,b,c] <;> try omega
  constructor
  · apply Bool.eq_iff_iff.mpr;simp;omega
  · omega

def countScan (op t s w d x : Nat) :=
  let (ok,k) := charged t s d x
  let (n,b,r) := observation t s w d
  let fault := entry op t x
  let pre := if x = 44 then [26,26] else [26]
  let loads := pre ++ List.replicate k 100
  if fault ≠ 0 then (fault,pre++[50],[0])
  else if ok then (0,loads++[5],[n,b,r] ++ if op%2 = 0 then [1] else [])
  else if op%2 = 0 then (0,loads++[5],[0]) else (8,loads++[50],[0])

theorem correspondence (op t s w d x : Nat) (valid : shape s d) :
    countScan op t s w d x = execute op t s w d x := by
  have h := bounded (cells t s d) x
  simp only [countScan,charges t s d x valid,agrees t s w d valid,execute]
  by_cases ok : visits (cells t s d) x = cells t s d
  · simp [ok]
  · simp [ok,show visits (cells t s d) x < cells t s d by omega]

theorem modelBill (op t s w d x : Nat) (accepted : entry op t x = 0) :
    (execute op t s w d x).2.1.sum =
      26 + 100*visits (cells t s d) x +
      (if visits (cells t s d) x < cells t s d ∧ op%2 ≠ 0 then 50 else 5) := by
  have h : x ≠ 44 := by
    intro eq;subst x
    unfold entry at accepted
    repeat' first | omega | split at accepted
  simp [execute,h,accepted]
  repeat' first | omega | split | simp [List.sum_replicate_nat,Nat.mul_comm]

theorem affordable (op t s w d x g : Nat) :
    (run op t s w d x g).1 = 0 ↔
      (execute op t s w d x).1 = 0 ∧ (execute op t s w d x).2.1.sum ≤ g := by
  simp only [run,gt_iff_lt,Page.threshold]
  split <;> simp_all

theorem overBudget (op t s w d x g : Nat)
    (low : g < (execute op t s w d x).2.1.sum) :
    ∃ a c b, (execute op t s w d x).2.1 = a++c::b ∧ a.sum ≤ g ∧
      g < a.sum+c ∧ run op t s w d x g = (14,a.sum+c,[a.sum+c]) := by
  obtain ⟨a,c,b,seq,ok,over,eq⟩ := Page.firstUnpaid _ _ low
  exact ⟨a,c,b,seq,ok,over,by simp [run,eq,over]⟩

theorem validResult (op t s w d x g : Nat) (valid : shape s d)
    (ready : entry op t x = 0) (enough : (charged t s d x).1 = true)
    (funded : 31 + 100*(charged t s d x).2 ≤ g) :
    let (n,b,r) := observation t s w d
    run op t s w d x g =
      (0,31+100*n,[n,b,r] ++ if op%2 = 0 then [1] else []) := by
  rw [charges t s d x valid] at enough funded
  simp only [decide_eq_true_eq] at enough
  rw [agrees _ _ _ _ valid]
  simp only [enough] at funded
  have bill := modelBill op t s w d x ready
  simp [enough] at bill
  have paid := Builder.spendCovered g 0 (execute op t s w d x).2.1 (by omega)
  simp only [bill,Nat.zero_add] at paid
  unfold run
  simp only [Page.builderSpend,paid]
  simp [execute,ready,enough]
  split <;> simp <;> omega

theorem monotoneCap (G : Graph) (roots all : List Nat) (a b : Nat) (order : a ≤ b) :
    let left := (boundedScan G roots all a).2
    let right := (boundedScan G roots all b).2
    left = right.drop (right.length-left.length) := by
  simp only [limitedResult,List.length_drop,List.drop_drop]
  congr 1;omega

theorem exactLimit (f : FiniteGraph G roots all) (ids : List Nat) (nd : ids.Nodup)
    (valid : ∀ v, v ∈ ids ↔ Reach G roots v) (cap : Nat) :
    (boundedScan G roots all cap).1 = true ↔ ids.length ≤ cap := by
  simp [limitedResult,(exactNodes f _ nd valid).length_eq]

theorem completeTotals (f : FiniteGraph G roots all) (ids : List Nat) (nd : ids.Nodup)
    (valid : ∀ v, v ∈ ids ↔ Reach G roots v) (cap : Nat) (ok : ids.length ≤ cap) :
    totals G (boundedScan G roots all cap).2 = totals G ids := by
  have p := exactNodes f _ nd valid
  simp [limitedResult,p.length_eq,Nat.sub_eq_zero_of_le ok,reorder G p]

theorem firstMiss (G : Graph) (roots all : List Nat) (cap : Nat)
    (hit : (boundedScan G roots all cap).1 = false) :
    ∃ i, i ∉ (boundedScan G roots all cap).2 ∧
      (boundedScan G roots all (cap+1)).2 = i :: (boundedScan G roots all cap).2 := by
  have unique (k : Nat) (xs ys : List Nat) (nd : xs.Nodup) : (scan G k xs ys).Nodup := by
    induction k generalizing xs ys with
    | zero => exact nd
    | succ k ih =>
      cases ys with
      | nil => exact nd
      | cons v vs =>
        rw [scan];split
        · exact ih _ _ nd
        next h => exact ih _ _ (List.nodup_cons.mpr ⟨h,nd⟩)
  have nd : (measure G roots all).Nodup := unique _ [] _ (by simp)
  rw [limitedResult] at hit ⊢
  simp only [decide_eq_false_iff_not] at hit
  rw [limitedResult]
  have step := monotoneCap G roots all cap (cap+1) (by omega)
  simp only [limitedResult,List.length_drop] at step
  generalize measure G roots all = xs at *
  have nonempty : (xs.drop (xs.length-(cap+1))).length = cap+1 := by
    rw [List.length_drop];omega
  have one : xs.length-(xs.length-(cap+1))-(xs.length-(xs.length-cap)) = 1 := by omega
  rw [one] at step
  have nd' : (xs.drop (xs.length-(cap+1))).Nodup := nd.drop
  cases e : xs.drop (xs.length-(cap+1)) with
  | nil => rw [e,List.length_nil] at nonempty;omega
  | cons x ys =>
    rw [e] at step nd'
    exact ⟨x,by rw [step];exact (List.nodup_cons.mp nd').1,by rw [step];rfl⟩

end Machine.DataSize

namespace Machine.Metadata

open DataSize

theorem maxIff (ds : List Nat) (n : Nat) :
    sliceDepth ds ≤ n ↔ ∀ d ∈ ds, d < n :=
  ⟨fun h d hd => Nat.lt_of_lt_of_le (dominates ds d hd) h,depthBound ds n⟩

theorem sameChildren (xs ys : List Nat) (same : ∀ x, x ∈ xs ↔ x ∈ ys) :
    sliceDepth xs = sliceDepth ys := by
  apply Nat.le_antisymm
  · exact depthBound _ _ (fun d h => dominates ys d ((same d).mp h))
  · exact depthBound _ _ (fun d h => dominates xs d ((same d).mpr h))

theorem atMaximum (ds : List Nat) (pos : 0 < sliceDepth ds) :
    ∃ d ∈ ds, sliceDepth ds = d+1 := by
  induction ds with
  | nil => contradiction
  | cons x xs ih =>
    rw [sliceDepth] at pos ⊢
    by_cases small : sliceDepth xs ≤ x+1
    · exact ⟨x,by simp,by omega⟩
    · obtain ⟨v,hv,eq⟩ := ih (by omega)
      exact ⟨v,List.mem_cons_of_mem _ hv,by omega⟩

def Height (G : Graph) (h : Nat → Nat) :=
  ∀ v, h v = sliceDepth ((G.edges v).map h)

inductive Path (G : Graph) : Nat → Nat → Prop where
  | here (v : Nat) : Path G v 0
  | move {v u n : Nat} (link : u ∈ G.edges v) (tail : Path G u n) : Path G v (n+1)

variable {G : Graph} {h : Nat → Nat} {u v n : Nat}

theorem drops (ok : Height G h) (link : u ∈ G.edges v) : h u < h v := by
  rw [ok v]
  exact dominates _ _ (List.mem_map_of_mem link)

theorem boundedPath (ok : Height G h) (path : Path G v n) : n ≤ h v := by
  induction path with
  | here => exact Nat.zero_le _
  | move link _ ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (drops ok link))

theorem longest (ok : Height G h) (v : Nat) : Path G v (h v) := by
  generalize eq : h v = k
  induction k generalizing v with
  | zero => exact .here _
  | succ k ih =>
    have size := (ok v).symm.trans eq
    obtain ⟨d,hd,a⟩ := atMaximum _ (show 0 < sliceDepth ((G.edges v).map h) by omega)
    obtain ⟨u,link,b⟩ := List.mem_map.mp hd
    exact .move link (ih u (by omega))

theorem uniqueHeight {f : Nat → Nat} (a : Height G h) (b : Height G f) :
    h = f := by
  funext v
  exact Nat.le_antisymm (boundedPath b (longest a v)) (boundedPath a (longest b v))

theorem childDepth (ok : Height G h) (v m : Nat) (xs : List Nat) :
    step 0x64 2 0 m ((G.edges v).map h) xs = (0,[h v]) := by rw [ok v];rfl

theorem chainHeight (d : Nat) (pos : 0 < d) :
    Height (witness d) (fun i => if i < d then d-i-1 else d) := by
  intro v
  simp only [witness]
  by_cases hv : v < d
  · by_cases tail : v+1 < d <;> simp [hv,tail,sliceDepth] <;> omega
  · simp [hv,pos,sliceDepth];omega

theorem exactDepth (s d : Nat) (ok : shape s d) :
    sliceDepth ((rootRefs s d).map (fun i => if i < d then d-i-1 else d)) =
      d + if 6 ≤ s then 1 else 0 := by
  by_cases small : s < 6
  · by_cases fixed : s = 5
    · have low := ok.2 fixed
      simp [rootRefs,fixed,sliceDepth,show 0 < d by omega,show 1 < d by omega,
        show 2 < d by omega,show 3 < d by omega]
      omega
    · have a : s < 5 := by omega
      by_cases z : s = 0
      · simp [rootRefs,z,ok.1.mp z,sliceDepth]
      · have h : 0 < d := by have := ok.1;omega
        have eq := sameChildren ((rootRefs s d).map (fun i => if i < d then d-i-1 else d))
          [d-1] (by intro i;simp [rootRefs,a,z,h])
        rw [eq]
        simp [sliceDepth,show ¬6 ≤ s by omega]
        omega
  · have b := Nat.le_of_not_lt small
    have eq := sameChildren ((rootRefs s d).map (fun i => if i < d then d-i-1 else d)) [d]
      (by
        intro i
        simp [rootRefs,branches,show ¬s < 5 by omega,show s ≠ 5 by omega,small]
        split <;> first | (simp; omega) | (split <;> simp [show ¬d+1 < d by omega] <;> omega))
    rw [eq];simp [sliceDepth,b]

-- A slot carries one depth token and exactly 32 supplied digest tokens.
structure Slot where
  depth : Nat
  bytes : List Nat
  size : bytes.length = 32

def table : List Slot → List Nat
  | [] => []
  | a::as => a.depth :: a.bytes ++ table as

theorem tableLength (xs : List Slot) : (table xs).length = 33*xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [table,a.size,ih];omega

theorem slotOffset (xs : List Slot) (i : Nat) :
    (table xs).drop (33*i) = table (xs.drop i) := by
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    cases xs with
    | nil => simp [table]
    | cons a as =>
      rw [table,List.drop_append]
      have l : (a.depth::a.bytes).length = 33 := by simp [a.size]
      rw [l,List.drop_eq_nil_of_le (by omega),List.nil_append,show 33*(i+1)-33 = 33*i by omega,ih]
      rfl

theorem slotRead (xs : List Slot) (i : Nat) (ok : i < xs.length) :
    let suffix := (table xs).drop (33*i)
    suffix.take 1 = [xs[i].depth] ∧ (suffix.drop 1).take 32 = xs[i].bytes := by
  rw [slotOffset,List.drop_eq_getElem_cons ok,table]
  simp [List.take_append_of_le_length,(xs[i]).size]

theorem inside (m i : Nat) (hi : i ≤ 3) (xs : List Slot) (len : xs.length = rank m 3+1) :
    rank m i < xs.length := by have := rankMonotone m i 3 hi;omega

theorem dynamicDepth (m i : Nat) (hi : i ≤ 3) (xs : List Slot) (len : xs.length = rank m 3+1)
    (ds : List Nat) : step 0x71 3 (i+3) m ds (table xs) =
      (0,[(xs[rank m i]'(inside m i hi xs len)).depth]) := by
  have h := (slotRead xs _ (inside m i hi xs len)).1
  simp [step,Capacity.arg,show ¬i+3 < 3 by omega,show ¬i+3 > 3+3 by omega,h]

theorem dynamicHash (m i : Nat) (hi : i ≤ 3) (xs : List Slot) (len : xs.length = rank m 3+1)
    (ds : List Nat) : step 0x70 3 (i+3) m ds (table xs) =
      (0,(xs[rank m i]'(inside m i hi xs len)).bytes) := by
  have h := (slotRead xs _ (inside m i hi xs len)).2
  rw [List.drop_drop] at h
  simp [step,Capacity.arg,show ¬i+3 < 3 by omega,show ¬i+3 > 3+3 by omega,h]

theorem immediateDepth (m i : Nat) (hi : i ≤ 3) (xs : List Slot) (len : xs.length = rank m 3+1)
    (ds : List Nat) : step (0x6c+i) 3 0 m ds (table xs) =
      (0,[(xs[rank m i]'(inside m i hi xs len)).depth]) := by
  rw [← depthIndex _ _ _ _ (by omega),dynamicDepth m i hi xs len]

theorem immediateHash (m i : Nat) (hi : i ≤ 3) (xs : List Slot) (len : xs.length = rank m 3+1)
    (ds : List Nat) : step (0x68+i) 3 0 m ds (table xs) =
      (0,(xs[rank m i]'(inside m i hi xs len)).bytes) := by
  rw [← hashIndex _ _ _ _ (by omega),dynamicHash m i hi xs len]

theorem lastDepth (m : Nat) (xs : List Slot) (len : xs.length = rank m 3+1)
    (ds : List Nat) : step 0x65 3 0 m ds (table xs) =
      (0,[(xs[rank m 3]'(inside m 3 (by decide) xs len)).depth]) :=
  dynamicDepth m 3 (by decide) xs len ds

theorem gapIff (m : Nat) (hm : m < 8) :
    level m ≠ rank m 3 ↔ m = 2 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by
  have a : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem sameSlot (m i j : Nat) (lo : i ≤ j) :
    rank m i = rank m j ↔ ∀ k, i ≤ k → k < j → m.testBit k = false := by
  induction lo with
  | refl => simp;omega
  | @step j lo ih =>
    rw [rankStep]
    have mono := rankMonotone m _ _ lo
    cases b : m.testBit j <;> simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero] <;> grind

end Machine.Metadata

namespace Machine.OpenCell

-- Supplied child values model identity only. Opening one reference
-- leaves the remaining list in order and preserves the bit cursor.
def remove (bits : Nat) (refs : List α) :=
  match refs with
  | [] => none
  | first::rest => some (bits,rest,first)

theorem removeIff (b out : Nat) (rs tail : List α) (x : α) :
    remove b rs = some (out,tail,x) ↔ b = out ∧ rs = x::tail := by
  cases rs <;> simp [remove] <;> grind

theorem countRef (b out : Nat) (rs tail : List α) (x : α) (ok : remove b rs = some (out,tail,x)) :
    step 0xd5 2 b rs.length false = (true,0,[2,Int.ofNat out,Int.ofNat (tail.length+1),1,3]) := by
  obtain ⟨rfl,rfl⟩ := (removeIff ..).mp ok
  rfl

theorem emptyRef (b : Nat) (rs : List α) :
    step 0xd5 2 b rs.length false = (false,9,[]) ↔ remove b rs = none := by
  cases rs <;> simp [remove,noChild,childOrder]

theorem finished (b : Nat) (rs : List α) :
    step 0xd1 2 b rs.length false = (false,0,[]) ↔ b = 0 ∧ rs = [] := by
  simp [ends]

theorem needsLoad (k tag b r : Nat) (e : Bool) :
    (step k tag b r e).1 =
      (if k = 0xd1 then false
       else if k = 0xd5 then decide (tag = 2 ∧ 0 < r) else decide (tag = 3)) := by
  unfold step
  repeat' first | rfl | split | (simp_all <;> omega)

def loaded (base : Nat) (load : Bool) := if load then base+100 else base

theorem afterBase (base g f : Nat) (load : Bool) (xs : List Int) (paid : base ≤ g) :
    run base g (load,f,xs) =
      let cost := loaded base load
      let total := cost + if f = 0 then 5 else 50
      if g < cost then (14,cost,[Int.ofNat cost])
      else if g < total then (14,total,[Int.ofNat total])
      else if f = 0 then (0,total,xs) else (f,total,if f = 14 then [Int.ofNat total] else [0]) := by
  cases load <;> by_cases h : f = 0 <;> simp [run,loaded,Literal.run,Nat.not_lt.mpr paid,h]
  all_goals repeat' first | rfl | split | omega

theorem success (base g f : Nat) (load : Bool) (xs : List Int) :
    (run base g (load,f,xs)).1 = 0 ↔ f = 0 ∧ loaded base load + 5 ≤ g := by
  by_cases low : g < base
  · rw [baseShort _ _ _ low]
    unfold loaded
    split <;> simp <;> omega
  rw [afterBase _ _ _ _ _ (by omega)]
  dsimp only
  repeat' first | omega | split | simp_all

theorem completion (base g : Nat) (load : Bool) (xs : List Int)
    (ok : loaded base load + 5 ≤ g) :
    run base g (load,0,xs) = (0,loaded base load+5,xs) := by
  have paid : base ≤ loaded base load := by unfold loaded;split <;> omega
  rw [afterBase _ _ _ _ _ (by omega)]
  simp [show ¬g < loaded base load by omega,Nat.not_lt.mpr ok]

theorem late (base g f : Nat) (load : Bool) (xs : List Int)
    (ok : loaded base load ≤ g) (bad : g < loaded base load + if f = 0 then 5 else 50) :
    let total := loaded base load + if f = 0 then 5 else 50
    run base g (load,f,xs) = (14,total,[Int.ofNat total]) := by
  have paid : base ≤ loaded base load := by unfold loaded;split <;> omega
  rw [afterBase _ _ _ _ _ (by omega)]
  simp [Nat.not_lt.mpr ok,bad]

theorem noLoadType (k t b r : Nat) (e : Bool) (h : t ≠ 0)
    (bad : if k = 0xd1 ∨ k = 0xd5 then t ≠ 2 else t ≠ 3) :
    step k t b r e = (false,7,[]) := by
  split at bad <;> simp_all [step]

theorem exoticReturn (base g b r : Nat) (ok : base+105 ≤ g) :
    run base g (step 0x39 3 b r true) = (0,base+105,[2,Int.ofNat b,Int.ofNat r,0,-1]) := by
  rw [specialSlice,completion _ _ _ _ ok]
  rfl

theorem quietRefusal (base g b r : Nat) (ok : base+105 ≤ g) :
    run base g (step 0x3b 3 b r true) = (0,base+105,[0]) :=
  quietGas base g ok

theorem strictRefusal (base g b r : Nat) (ok : base+150 ≤ g) :
    run base g (step 0x3a 3 b r true) = (9,base+150,[0]) :=
  strictGas base g ok

end Machine.OpenCell

#print axioms Machine.DataSize.beginScan
#print axioms Machine.DataSize.skipSeen
#print axioms Machine.DataSize.visit
#print axioms Machine.DataSize.done
#print axioms Machine.DataSize.progress
#print axioms Machine.DataSize.completeScan
#print axioms Machine.DataSize.finishes
#print axioms Machine.DataSize.once
#print axioms Machine.DataSize.reached
#print axioms Machine.DataSize.exactNodes
#print axioms Machine.DataSize.reorder
#print axioms Machine.DataSize.changeRoots
#print axioms Machine.DataSize.index
#print axioms Machine.DataSize.high
#print axioms Machine.DataSize.splitDistinct
#print axioms Machine.DataSize.uniqueIndices
#print axioms Machine.DataSize.rootIndex
#print axioms Machine.DataSize.childIndex
#print axioms Machine.DataSize.finite
#print axioms Machine.DataSize.firstTail
#print axioms Machine.DataSize.inTail
#print axioms Machine.DataSize.accessible
#print axioms Machine.DataSize.traversed
#print axioms Machine.DataSize.constantSum
#print axioms Machine.DataSize.tailEdges
#print axioms Machine.DataSize.witnessTotals
#print axioms Machine.DataSize.rootFresh
#print axioms Machine.DataSize.agrees
#print axioms Machine.DataSize.workBound
#print axioms Machine.DataSize.extension
#print axioms Machine.DataSize.stop
#print axioms Machine.DataSize.limitedResult
#print axioms Machine.DataSize.conservedFuel
#print axioms Machine.DataSize.charges
#print axioms Machine.DataSize.correspondence
#print axioms Machine.DataSize.modelBill
#print axioms Machine.DataSize.affordable
#print axioms Machine.DataSize.overBudget
#print axioms Machine.DataSize.validResult
#print axioms Machine.DataSize.monotoneCap
#print axioms Machine.DataSize.exactLimit
#print axioms Machine.DataSize.completeTotals
#print axioms Machine.DataSize.firstMiss
#print axioms Machine.Metadata.maxIff
#print axioms Machine.Metadata.sameChildren
#print axioms Machine.Metadata.atMaximum
#print axioms Machine.Metadata.drops
#print axioms Machine.Metadata.boundedPath
#print axioms Machine.Metadata.longest
#print axioms Machine.Metadata.uniqueHeight
#print axioms Machine.Metadata.childDepth
#print axioms Machine.Metadata.chainHeight
#print axioms Machine.Metadata.exactDepth
#print axioms Machine.Metadata.tableLength
#print axioms Machine.Metadata.slotOffset
#print axioms Machine.Metadata.slotRead
#print axioms Machine.Metadata.inside
#print axioms Machine.Metadata.dynamicDepth
#print axioms Machine.Metadata.dynamicHash
#print axioms Machine.Metadata.immediateDepth
#print axioms Machine.Metadata.immediateHash
#print axioms Machine.Metadata.lastDepth
#print axioms Machine.Metadata.gapIff
#print axioms Machine.Metadata.sameSlot
#print axioms Machine.OpenCell.removeIff
#print axioms Machine.OpenCell.countRef
#print axioms Machine.OpenCell.emptyRef
#print axioms Machine.OpenCell.finished
#print axioms Machine.OpenCell.needsLoad
#print axioms Machine.OpenCell.afterBase
#print axioms Machine.OpenCell.success
#print axioms Machine.OpenCell.completion
#print axioms Machine.OpenCell.late
#print axioms Machine.OpenCell.noLoadType
#print axioms Machine.OpenCell.exoticReturn
#print axioms Machine.OpenCell.quietRefusal
#print axioms Machine.OpenCell.strictRefusal

namespace Machine.Action

-- The bit fields of an individual action. Payload identities are
-- supplied. Neither this list nor action ordering needs a digest.
abbrev Field := Nat × Nat

def pack (fs : List Field) := fs.flatMap (fun f => IntegerStore.msb f.1 f.2)

def unpack : List Nat → List Nat → Option (List Nat × List Nat)
  | [], bits => some ([],bits)
  | w::ws, bits =>
    if w ≤ bits.length then do
      let (values,tail) ← unpack ws (bits.drop w)
      return (Numbers.big (bits.take w) :: values,tail)
    else none

def fits (fs : List Field) := ∀ f ∈ fs, f.2 < 2^f.1

theorem bitCount (fs : List Field) : (pack fs).length = (fs.map Prod.fst).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [show pack (f::fs) = IntegerStore.msb f.1 f.2 ++ pack fs by rfl,List.length_append,ih]
    simp [IntegerStore.msb]

theorem encoding (fs : List Field) : Numbers.binary (pack fs) := by
  intro i hi
  simp only [pack,List.mem_flatMap,IntegerStore.msb,List.mem_map] at hi
  obtain ⟨f,_,j,_,rfl⟩ := hi
  split <;> decide

theorem round (fs : List Field) (tail : List Nat) (ok : fits fs) :
    unpack (fs.map Prod.fst) (pack fs ++ tail) = some (fs.map Prod.snd,tail) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have fit := ok f (by simp)
    have more : fits fs := fun e h => ok e (List.mem_cons_of_mem _ h)
    have l : (IntegerStore.msb f.1 f.2).length = f.1 := by simp [IntegerStore.msb]
    rw [show pack (f::fs) = IntegerStore.msb f.1 f.2 ++ pack fs by rfl,List.append_assoc]
    rw [List.map_cons,unpack,ite_eq_left (by simp [l])]
    rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by omega)]
    have left := List.take_length (l := IntegerStore.msb f.1 f.2)
    have right := List.drop_length (l := IntegerStore.msb f.1 f.2)
    rw [l] at left right
    simp [left,right,IntegerStore.msbRead,Nat.mod_eq_of_lt fit,ih more]

theorem truncated (widths bits : List Nat) (short : bits.length < widths.sum) :
    unpack widths bits = none := by
  induction widths generalizing bits with
  | nil => simp at short
  | cons w ws ih =>
    rw [unpack]
    split
    · rw [ih _ (by simp at short ⊢;omega)];rfl
    · rfl

theorem reserveWidth (k x : Nat) (op : k = 1 ∨ k = 2) (hx : x ≤ 4) :
    reserveSize k x < 16 ∧ amount x < 2^(8*reserveSize k x) ∧
    ∀ n < reserveSize k x, 2^(8*n) ≤ amount x := by
  have small : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
  have eq : reserveSize k x = reserveSize 1 x := by simp [reserveSize,op]
  rw [eq]
  rcases small with rfl|rfl|rfl|rfl|rfl <;> decide

def libraryValue (x : Nat) := if x = 0 then 0 else if x = 1 then 1 else 2^256-1

def extra (k x t : Nat) : List Field :=
  if k = 1 ∨ k = 2 then
    [(4,reserveSize k x),(8*reserveSize k x,amount x),(1,if t = 4 then 1 else 0)]
  else if k = 5 then [(256,libraryValue x)] else []

def fields (k m x t : Nat) : List Field :=
  (32,tag k) :: (if k = 3 then [] else [(8,mode k m)]) ++ extra k x t

def attached (k t : Nat) := decide (k = 0 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ t = 4)

def refs (prior child k t : Nat) := prior :: if attached k t then [child] else []

def fixture (k x t : Nat) :=
  k < 7 ∧ (t = 4 → k = 2) ∧ (k = 1 ∨ k = 2 → x ≤ 6) ∧ (k = 5 → x ≤ 3)

theorem amountOk (k m x t : Nat) (op : k = 1 ∨ k = 2) (ok : fixture k x t)
    (ready : fault k m x t = 0) : x ≤ 4 := by
  have bound := ok.2.2.1 op
  apply Classical.byContradiction;intro h
  have alt : x = 5 ∨ x = 6 := by omega
  rcases alt with rfl|rfl <;> simp [fault,op,amount] at ready <;> split at ready <;> grind

theorem libraryBound (x : Nat) : libraryValue x < 2^256 := by
  unfold libraryValue;split <;> first | decide | split <;> decide

theorem legal (k m x t : Nat) (ok : fixture k x t) (ready : fault k m x t = 0) :
    fits (fields k m x t) := by
  have a : tag k < 2^32 := by unfold tag;repeat' first | decide | split
  have b := byte k m
  have c : fits (extra k x t) := by
    unfold extra
    split
    next op =>
      have w := reserveWidth _ _ op (amountOk _ _ _ _ op ok ready)
      simp [fits,w.1,w.2.1]
      split <;> decide
    next =>
      split <;> simp [fits]
      exact libraryBound x
  unfold fields
  unfold fits at *
  split <;> simp_all

theorem bodyLimit (k m x t : Nat) (ok : fixture k x t) (ready : fault k m x t = 0) :
    (pack (fields k m x t)).length ≤ 296 := by
  rw [bitCount]
  by_cases r : k = 1 ∨ k = 2
  · have h := (reserveWidth k x r (amountOk _ _ _ _ r ok ready)).1
    simp [fields,extra,r,show k ≠ 3 by omega]
    omega
  · simp [fields,extra,r]
    repeat' first | split | (simp <;> decide)

theorem payloadRoundTrip (k m x t : Nat) (ok : fixture k x t) (ready : fault k m x t = 0)
    (suffix : List Nat) :
    let fs := fields k m x t
    unpack (fs.map Prod.fst) (pack fs ++ suffix) = some (fs.map Prod.snd,suffix) :=
  round _ _ (legal _ _ _ _ ok ready)

theorem bodyRef (p c k t : Nat) :
    (refs p c k t).length = 1+(attached k t).toNat ∧
    (refs p c k t)[0]? = some p ∧
    (refs p c k t)[1]? = (if attached k t then some c else none) := by
  cases h : attached k t <;> simp [refs,h]

theorem reserveRef (p c k t : Nat) (op : k = 1 ∨ k = 2) :
    refs p c k t = if t = 4 then [p,c] else [p] := by
  rcases op with rfl|rfl <;> simp [refs,attached] <;> split <;> rfl

theorem codeCell (p c m x : Nat) :
    fields 3 m x 0 = [(32,0xad4de08e)] ∧ refs p c 3 0 = [p,c] := by
  constructor <;> rfl

theorem libMode (k m : Nat) (kind : k = 4 ∨ k = 5) (ok : valid k m) :
    mode k m / 2 = m ∧ mode k m % 2 = if k = 4 then 1 else 0 := by
  have h := (library _ _ kind).mp ok
  rcases kind with rfl|rfl <;> simp [mode] <;> omega

theorem message (m x : Nat) :
    fields 0 m x 0 = fields 6 m x 0 ∧ fields 6 (m+1024) x 0 = fields 6 m x 0 := by
  simp [fields,mode,extra,tag,show (m+1024)%256 = m%256 by omega]

theorem success (k m x t g : Nat) :
    (run k m x t g).1 = 0 ↔ fault k m x t = 0 ∧ 26 + (costs k m x).sum ≤ g := by
  simp only [run,Page.status]
  by_cases h : fault k m x t = 0 <;> simp [h]

theorem rejection (k m x t g : Nat) (err : fault k m x t ≠ 0) (paid : 76 ≤ g) :
    run k m x t g = (fault k m x t,76,[0]) := by
  simp [run,Page.charge,show ¬g<26 by omega,show ¬g<76 by omega,err]

theorem exhaustedHandler (k m x t g : Nat) (err : fault k m x t ≠ 0)
    (ok : 26 ≤ g) (low : g < 76) : run k m x t g = (14,76,[76]) := by
  simp [run,Page.charge,show ¬g<26 by omega,low,err]

theorem extraFee (m x : Nat) (ok : m < 256) :
    costs 6 m x = (if x = 2 then [100,25,100] else [100,25]) ++ [500,5] ∧
      (costs 6 m x).sum = (costs 6 (1024+m) x).sum + 500 := by
  simp [costs,(send _ ok).2,show append 6 (1024+m) = false by simp [append]]

theorem estimateEquivalence (m x g : Nat) (ok : m < 256) :
    (run 6 m x 0 (g+500)).1 = 0 ↔ (run 6 (1024+m) x 0 g).1 = 0 := by
  simp [success,fault,(send _ ok).1,(estimate _ ok).1,(extraFee _ _ ok).2]
  omega

theorem publish (k m x t g : Nat) (done : (run k m x t g).1 = 0) :
    run k m x t g = (0,26+(costs k m x).sum,layout k m x) := by
  obtain ⟨ok,h⟩ := (success ..).mp done
  have paid := Builder.spendCovered g 0 (26::costs k m x) (by simpa using h)
  simp [run,ok,Page.builderSpend,paid,Nat.not_lt.mpr h]

-- A supplied action contributes a bit list and zero or one child.
-- The prior c5 chain is implicit at the head of the references.
structure Out where
  bits : List Nat
  child : Option Nat

structure Command where
  k : Nat
  mode : Nat
  arg : Nat
  shape : Nat
  child : Nat

def emit (a : Command) : Out :=
  ⟨pack (fields a.k a.mode a.arg a.shape),if attached a.k a.shape then some a.child else none⟩

def error (a : Command) := fault a.k a.mode a.arg a.shape

inductive Event where
  | charge (n : Nat)
  | record (action : Out)
  | commit

def price : Event → Nat
  | .charge n => n
  | .record _ => 500
  | .commit => 26

def body (a : Command) : List Event :=
  let reads := if a.k ≠ 6 then [] else if a.arg = 2 then [100,25,100] else [100,25]
  (26::reads).map Event.charge ++ if append a.k a.mode then [.record (emit a)] else []

def entry (a : Command) :=
  if error a = 0 then body a ++ [.charge 5] else [.charge 26,.charge 50]

theorem schedule (a : Command) :
    (entry a).map price = 26 :: if error a = 0 then costs a.k a.mode a.arg else [50] := by
  simp [entry,body,costs]
  repeat' first | rfl | split | simp_all [price]

abbrev Chain := List Out
abbrev State := Chain × Option Chain
abbrev Result := Nat × Nat × Option Chain

def act (s : State) : Event → State
  | .charge _ => s
  | .record out => (out::s.1,s.2)
  | .commit => (s.1,some s.1)

def close (code used : Nat) (s : State) : Result :=
  (code,used,if code ≤ 1 then some s.1 else s.2)

def execute (g code n : Nat) (s : State) : List Event → Result
  | [] => close code n s
  | e::es =>
    if g < n + price e then close 14 (n + price e) s
    else execute g code (n + price e) (act s e) es

def bill (events : List Event) := (events.map price).sum

theorem compose (g code n : Nat) (s : State) (a b : List Event) (ok : n + bill a ≤ g) :
    execute g code n s (a++b) = execute g code (n + bill a) (a.foldl act s) b := by
  induction a generalizing n s with
  | nil => simp [bill]
  | cons e es ih =>
    have eq : bill (e::es) = price e + bill es := by simp [bill]
    rw [eq] at ok
    rw [List.cons_append,execute,ite_eq_right (by omega),List.foldl_cons,eq,← Nat.add_assoc]
    exact ih _ _ (by omega)

theorem funded (g code n : Nat) (s : State) (events : List Event) (ok : n + bill events ≤ g) :
    execute g code n s events = close code (n + bill events) (events.foldl act s) :=
  by simpa [execute] using compose g code n s events [] ok

theorem firstShort (g code n : Nat) (s : State) (a b : List Event) (e : Event)
    (ok : n + bill a ≤ g) (low : g < n + bill a + price e) :
    execute g code n s (a++e::b) = (14,n + bill a + price e,(a.foldl act s).2) := by
  rw [compose g code n s a _ ok,execute,ite_eq_left low]
  rfl

theorem snapshot (g code n : Nat) (s : State) (a b : List Event)
    (ok : n + bill a + 26 ≤ g) :
    execute g code n s (a++.commit::b) =
      let live := (a.foldl act s).1
      execute g code (n + bill a + 26) (live,some live) b := by
  rw [compose g code n s a _ (by omega),execute,price,ite_eq_right (by omega)]
  rfl

theorem saved (events : List Event) (s : State) (none : Event.commit ∉ events) :
    (events.foldl act s).2 = s.2 := by
  induction events generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [List.mem_cons,not_or] at none
    rw [List.foldl_cons,ih _ none.2]
    cases e <;> first | rfl | exact False.elim (none.1 rfl)

theorem rollback (g code n : Nat) (s : State) (events : List Event)
    (err : 1 < code) (none : Event.commit ∉ events) :
    (execute g code n s events).2.2 = s.2 := by
  induction events generalizing n s with
  | nil => simp [execute,close,Nat.not_le.mpr err]
  | cons e es ih =>
    simp only [List.mem_cons,not_or] at none
    rw [execute]
    split
    · rfl
    · rw [ih _ _ none.2]
      cases e <;> first | rfl | exact False.elim (none.1 rfl)

theorem latestSnapshot (g code n : Nat) (s : State) (a b : List Event)
    (ok : n + bill a + 26 ≤ g) (err : 1 < code) (none : Event.commit ∉ b) :
    (execute g code n s (a++.commit::b)).2.2 = some (a.foldl act s).1 := by
  rw [snapshot _ _ _ _ _ _ ok]
  exact rollback _ _ _ _ _ err none

def outputs (events : List Event) :=
  events.filterMap fun e => match e with | .record a => some a | _ => none

theorem ordered (events : List Event) (s : State) :
    (events.foldl act s).1 = (outputs events).reverse ++ s.1 := by
  induction events generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ih]
    cases e <;> simp [act,outputs]

theorem publishAll (events : List Event) (s : State) (g : Nat) (ok : bill events ≤ g) :
    execute g 0 0 s events = (0,bill events,some ((outputs events).reverse ++ s.1)) := by
  rw [funded _ _ _ _ _ (by omega)]
  simp [close,ordered]

theorem entryNoCommit (a : Command) : Event.commit ∉ entry a := by
  unfold entry body
  repeat' first | split | simp

theorem newAction (a : Command) :
    outputs (entry a) = if error a = 0 ∧ append a.k a.mode then [emit a] else [] := by
  unfold entry body
  repeat' first | split | (simp_all [outputs];done)

theorem samePrice (a : Command) (g : Nat) (s : State) :
    (execute g (error a) 0 s (entry a)).2.1 =
      (run a.k a.mode a.arg a.shape g).2.1 := by
  have h (n : Nat) (es : List Event) (z : State) :
      (execute g (error a) n z es).2.1 = Page.charge g n (es.map price) := by
    induction es generalizing n z with
    | nil => rfl
    | cons e es ih =>
      rw [execute,List.map_cons,Page.charge]
      split
      · rfl
      · exact ih _ _
  rw [h,schedule,error,run]
  dsimp only
  repeat' first | rfl | split

theorem sameExit (a : Command) (g : Nat) (s : State) :
    (execute g (error a) 0 s (entry a)).1 =
      (run a.k a.mode a.arg a.shape g).1 := by
  have h (n : Nat) (es : List Event) (z : State) :
      (execute g (error a) n z es).1 =
        (if g < Page.charge g n (es.map price) then 14 else error a) ∨ g < n := by
    induction es generalizing n z with
    | nil => simp [execute,close,Page.charge];grind
    | cons e es ih =>
      rw [execute,List.map_cons,Page.charge]
      split
      next low => simp [close]
      next paid => exact Or.inl ((ih _ _).resolve_right paid)
  have q := (h 0 (entry a) s).resolve_right (by omega)
  rw [q,schedule,error,run]
  simp only
  repeat' first | rfl | split | omega

theorem acceptedCommand (a : Command) (g : Nat) (s : State)
    (ok : (run a.k a.mode a.arg a.shape g).1 = 0) :
    execute g (error a) 0 s (entry a) =
      (0,(run a.k a.mode a.arg a.shape g).2.1,
        some (if append a.k a.mode then emit a :: s.1 else s.1)) := by
  obtain ⟨eq,cost⟩ := (success ..).mp ok
  have ready : error a = 0 := eq
  have h : bill (entry a) ≤ g := by simp [bill,schedule,ready,cost]
  rw [ready,publishAll _ _ _ h,publish _ _ _ _ _ ok]
  simp [bill,schedule,ready,newAction]
  split <;> rfl

theorem rejectedCommand (a : Command) (g : Nat) (s : State)
    (err : (run a.k a.mode a.arg a.shape g).1 ≠ 0) :
    (execute g (error a) 0 s (entry a)).2.2 = s.2 := by
  have bad : error a = 0 ∨ 1 < error a := by
    unfold error fault
    repeat' first | omega | split
  cases bad with
  | inr failed => exact rollback _ _ _ _ _ failed (entryNoCommit a)
  | inl eq =>
    have low : g < (entry a |>.map price).sum := by
      rw [schedule,ite_eq_left eq,List.sum_cons]
      have := mt (success ..).mpr err
      unfold error at eq
      omega
    obtain ⟨xs,c,ys,m,ok,short,_⟩ := Page.firstUnpaid g _ low
    obtain ⟨l,r,cat,hl,hr⟩ := List.map_eq_append_iff.mp m
    cases r with
    | nil => contradiction
    | cons e tail =>
      have he := (List.cons.inj hr).1
      have none := entryNoCommit a
      rw [cat] at none ⊢
      rw [firstShort _ _ _ _ _ _ _ (by simp [bill,hl,ok]) (by simp [bill,hl,he,short])]
      exact saved l s (fun mem => none (List.mem_append_left _ mem))

-- Sequences use supplied operands and cold reads per command. The
-- implicit return occurs once after all bodies. Transaction processing
-- and action-phase validation are outside this interpreter.
def published (a : Command) := if append a.k a.mode then some (emit a) else none

def batch (commands : List Command) := commands.flatMap body

def timeline (commands : List Command) := batch commands ++ [.charge 5]

theorem bodyCost (a : Command) :
    bill (body a) + 5 = 26 + (costs a.k a.mode a.arg).sum := by
  simp [body,bill,costs]
  repeat' first | rfl | split | (simp [price];omega)

theorem noSnapshot (a : Command) : Event.commit ∉ body a := by
  unfold body
  repeat' first | split | simp

theorem snapshots (commands : List Command) : Event.commit ∉ timeline commands := by
  simp [timeline,batch,noSnapshot]

theorem writeBody (a : Command) : outputs (body a) = (published a).toList := by
  unfold body published
  repeat' first | rfl | split | (simp [outputs];done)

theorem writeSequence (commands : List Command) :
    outputs (batch commands) = commands.filterMap published := by
  induction commands with
  | nil => rfl
  | cons a as ih =>
    have appendLaw (l r : List Event) : outputs (l++r) = outputs l ++ outputs r := by
      simp [outputs]
    rw [show batch (a::as) = body a ++ batch as by rfl,appendLaw,writeBody,ih]
    cases h : published a <;> simp [h]

theorem aggregateBill (commands : List Command) :
    bill (batch commands) = (commands.map (fun a => bill (body a))).sum := by
  induction commands with
  | nil => rfl
  | cons a as ih =>
    rw [show batch (a::as) = body a ++ batch as by rfl]
    simp [bill] at ih ⊢
    exact ih

theorem implicitReturn (commands : List Command) :
    bill (timeline commands) = bill (batch commands) + 5 := by simp [timeline,bill,price]

theorem allActions (commands : List Command) (s : State) (g : Nat)
    (h : bill (batch commands) + 5 ≤ g) :
    execute g 0 0 s (timeline commands) =
      (0,bill (batch commands)+5,some ((commands.filterMap published).reverse ++ s.1)) := by
  have eq : outputs (timeline commands) = outputs (batch commands) := by simp [outputs,timeline]
  rw [publishAll _ _ _ (by rwa [implicitReturn]),implicitReturn,eq,writeSequence]

theorem rollbackReturn (commands : List Command) (s : State) (g : Nat)
    (ok : bill (batch commands) ≤ g) (bad : g < bill (batch commands)+5) :
    execute g 0 0 s (timeline commands) = (14,bill (batch commands)+5,s.2) := by
  have h : Event.commit ∉ batch commands := by simp [batch,noSnapshot]
  rw [timeline,firstShort _ _ _ _ _ _ _ (by omega) (by simp [price,bad]),saved _ _ h]
  simp [price]

theorem committedPrefix (a b : List Command) (s : State) (g code : Nat)
    (paid : bill (batch a) + 26 ≤ g) (err : 1 < code) :
    (execute g code 0 s (batch a ++ .commit :: timeline b)).2.2 =
      some ((a.filterMap published).reverse ++ s.1) := by
  rw [latestSnapshot _ _ _ _ _ _ (by omega) err (snapshots b),ordered,writeSequence]

def prepare : List Command → Nat × List Event
  | [] => (0,[.charge 5])
  | a::as =>
    if error a = 0 then
      let (code,es) := prepare as
      (code,body a ++ es)
    else (error a,[.charge 26,.charge 50])

theorem singleEntry (a : Command) : prepare [a] = (error a,entry a) := by
  by_cases h : error a = 0 <;> simp [prepare,entry,h]

theorem validPrefix (a b : List Command) (ok : ∀ e ∈ a, error e = 0) :
    prepare (a++b) = ((prepare b).1,batch a ++ (prepare b).2) := by
  induction a with
  | nil => simp [batch]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at ok
    simp [prepare,ok.1,ih ok.2,batch]

theorem firstInvalid (a b : List Command) (e : Command)
    (ok : ∀ x ∈ a, error x = 0) (bad : error e ≠ 0) :
    prepare (a++e::b) = (error e,batch a ++ [.charge 26,.charge 50]) := by
  rw [validPrefix _ _ ok]
  simp [prepare,bad]

theorem allValid (es : List Command) (ok : ∀ e ∈ es, error e = 0) :
    prepare es = (0,timeline es) := by
  simpa [prepare,timeline] using validPrefix es [] ok

def program (g : Nat) (s : State) (es : List Command) :=
  execute g (prepare es).1 0 s (prepare es).2

theorem programPaid (es : List Command) (s : State) (g : Nat) (ok : ∀ e ∈ es, error e = 0)
    (paid : bill (batch es)+5 ≤ g) :
    program g s es = (0,bill (batch es)+5,some ((es.filterMap published).reverse ++ s.1)) := by
  rw [program,allValid _ ok]
  exact allActions _ _ _ paid

theorem programRejected (a b : List Command) (e : Command) (s : State) (g : Nat)
    (ok : ∀ x ∈ a, error x = 0) (bad : error e ≠ 0) :
    (program g s (a++e::b)).2.2 = s.2 := by
  have splitCost : error e = 0 ∨ 1 < error e := by
    unfold error fault
    repeat' first | omega | split
  have high := splitCost.resolve_left bad
  rw [program,firstInvalid _ _ _ ok bad]
  exact rollback _ _ _ _ _ high (by simp [batch,noSnapshot])

theorem programFault (a b : List Command) (e : Command) (s : State) (g : Nat)
    (ok : ∀ x ∈ a, error x = 0) (bad : error e ≠ 0)
    (paid : bill (batch a)+76 ≤ g) :
    program g s (a++e::b) = (error e,bill (batch a)+76,s.2) := by
  have last := programRejected a b e s g ok bad
  rw [program,firstInvalid _ _ _ ok bad] at last ⊢
  have amt : bill (batch a ++ [.charge 26,.charge 50]) = bill (batch a)+76 := by
    simp [bill,price]
  dsimp only at last ⊢
  rw [funded _ _ _ _ _ (by omega)] at last ⊢
  simp only [amt,Nat.zero_add] at last ⊢
  exact congrArg (fun y => (error e,bill (batch a)+76,y)) last

-- Commit admissibility with c4 supplied separately. A proper tail
-- always contributes one reference. Child depth and level are inputs.
structure Info where
  depth : Nat
  level : Nat

abbrev Env := Nat → Info

def childHeight (env : Env) (a : Out) := (a.child.map (fun i => (env i).depth)).getD 0

def plain (env : Env) (a : Out) := ∀ i, a.child = some i → (env i).level = 0

def height (env : Env) : Chain → Nat
  | [] => 0
  | a::as => 1 + max (height env as) (childHeight env a)

def live (env : Env) (limit : Nat) (xs : Chain) :=
  height env xs ≤ limit ∧ ∀ a ∈ xs, plain env a

def permits (env : Env) (limit : Nat) (c4 : Option Info) (xs : Chain) :=
  (∃ root, c4 = some root ∧ root.depth ≤ limit ∧ root.level = 0) ∧ live env limit xs

theorem localHeight (env : Env) (a : Out) (as : Chain) :
    height env (a::as) = Metadata.sliceDepth (height env as ::
      (a.child.toList.map (fun i => (env i).depth))) := by
  cases h : a.child <;> simp [height,childHeight,h,Metadata.sliceDepth] <;> omega

theorem longer (env : Env) (xs ys : Chain) :
    xs.length + height env ys ≤ height env (xs++ys) := by
  induction xs with
  | nil => simp
  | cons a as ih => rw [List.length_cons,List.cons_append,height];omega

theorem exactHeight (env : Env) (xs : Chain) (limit : Nat) :
    height env xs ≤ limit ↔ xs.length ≤ limit ∧
      ∀ i, ∀ h : i < xs.length, i+1+childHeight env xs[i] ≤ limit := by
  induction xs generalizing limit with
  | nil => simp [height]
  | cons a as ih =>
    simp only [List.length_cons,height]
    constructor
    · intro bound
      have tail := (ih (limit-1)).mp (by omega)
      refine ⟨by omega,?_⟩
      intro i hi
      cases i with
      | zero => simp;omega
      | succ j =>
        have := tail.2 j (by omega)
        rw [List.getElem_cons_succ]
        omega
    · rintro ⟨size,fields⟩
      have a0 := fields 0 (by omega)
      rw [List.getElem_cons_zero] at a0
      have next : height env as ≤ limit-1 := by
        apply (ih _).mpr
        refine ⟨by omega,?_⟩
        intro i hi
        have one := fields (i+1) (by omega)
        rw [List.getElem_cons_succ] at one
        omega
      omega

theorem heightBound (env : Env) (xs : Chain) (n : Nat)
    (ok : ∀ a ∈ xs, childHeight env a ≤ n) : height env xs ≤ xs.length+n := by
  rw [exactHeight]
  refine ⟨by omega,?_⟩
  intro i hi
  have := ok _ (List.getElem_mem hi)
  omega

theorem checkOne (env : Env) (limit : Nat) (a : Out) (as : Chain) :
    live env limit (a::as) ↔
      0 < limit ∧ live env (limit-1) as ∧ childHeight env a < limit ∧ plain env a := by
  simp only [live,height,List.forall_mem_cons]
  grind

theorem priorFits (env : Env) (limit : Nat) (root : Option Info) (xs ys : Chain)
    (ok : permits env limit root (xs++ys)) : permits env limit root ys := by
  have h := longer env xs ys
  exact ⟨ok.1,Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans h ok.2.1),
    fun a ha => ok.2.2 a (List.mem_append_right _ ha)⟩

theorem tooMany (env : Env) (limit : Nat) (root : Option Info) (xs : Chain)
    (over : limit < xs.length) : ¬ permits env limit root xs :=
  fun h => Nat.not_le_of_lt over ((exactHeight ..).mp h.2.1).1

theorem badChild (env : Env) (limit : Nat) (root : Option Info) (xs : Chain)
    (a : Out) (i : Nat) (member : a ∈ xs) (attached : a.child = some i) (bad : (env i).level ≠ 0) :
    ¬ permits env limit root xs := fun h => bad (h.2.2 a member i attached)

theorem tooDeep (env : Env) (limit : Nat) (root : Option Info) (xs : Chain)
    (i : Nat) (h : i < xs.length) (bad : limit < i+1+childHeight env xs[i]) :
    ¬ permits env limit root xs := fun ok =>
  Nat.not_le_of_lt bad (((exactHeight ..).mp ok.2.1).2 i h)

theorem absentRoot (env : Env) (limit : Nat) (xs : Chain) :
    ¬ permits env limit none xs := by simp [permits]

theorem checkDepth (env : Env) (limit : Nat) (root : Info) (xs : Chain) :
    permits env limit (some root) xs ↔ root.depth ≤ limit ∧ root.level = 0 ∧
      xs.length ≤ limit ∧ (∀ i, ∀ h : i < xs.length, i+1+childHeight env xs[i] ≤ limit) ∧
      ∀ a ∈ xs, plain env a := by
  simp [permits,live,exactHeight,and_assoc]

theorem safePrefix (env : Env) (limit : Nat) (root : Option Info) (s : State) (a b : List Event)
    (ok : permits env limit root ((a++b).foldl act s).1) :
    permits env limit root (a.foldl act s).1 := by
  rw [List.foldl_append,ordered] at ok
  exact priorFits _ _ _ _ _ ok

theorem checkpointBound (env : Env) (limit : Nat) (root : Option Info) (s : State)
    (a b : List Event) (ok : permits env limit root ((a++.commit::b).foldl act s).1) :
    permits env limit root ((outputs a).reverse ++ s.1) := by
  rw [← ordered]
  exact safePrefix _ _ _ _ _ _ ok

theorem successfulFixture (env : Env) (limit : Nat) (root : Info) (cmd : Command)
    (heightOk : root.depth ≤ limit) (levelOk : root.level = 0) (room : 2 ≤ limit)
    (shallow : (env cmd.child).depth ≤ 1) (ordinary : (env cmd.child).level = 0) :
    permits env limit (some root) (outputs (entry cmd)) := by
  rw [newAction]
  split
  · simp [permits,live,height,heightOk,levelOk,plain,emit,childHeight]
    split <;> simp [ordinary] <;> omega
  · simp [permits,live,height,heightOk,levelOk]

-- The guard returns none at a refused commit. It makes no assumption
-- about how a VM would handle a refused checkpoint afterwards.
def eligible (env : Env) (limit : Nat) (c4 : Option Info) (xs : Chain) :=
  (match c4 with
   | none => false
   | some r => decide (r.depth ≤ limit ∧ r.level = 0)) &&
  decide (height env xs ≤ limit) &&
  xs.all (fun a => match a.child with
    | none => true
    | some i => (env i).level == 0)

theorem guardIff (env : Env) (limit : Nat) (root : Option Info) (xs : Chain) :
    eligible env limit root xs = true ↔ permits env limit root xs := by
  have field (a : Out) :
      (match a.child with
       | none => true
       | some i => (env i).level == 0) = true ↔ plain env a := by
    unfold plain
    cases a.child <;> simp
  cases root <;> simp [eligible,permits,live,List.all_eq_true,field,and_assoc]

def isCommit : Event → Bool
  | .commit => true
  | _ => false

def guarded (env : Env) (limit : Nat) (root : Option Info) (g code n : Nat) (s : State) :
    List Event → Option Result
  | [] => if code ≤ 1 ∧ !eligible env limit root s.1 then none else some (close code n s)
  | e::es =>
    if g < n + price e then some (close 14 (n+price e) s)
    else if !eligible env limit root s.1 && isCommit e then none
    else guarded env limit root g code (n+price e) (act s e) es

theorem validated (env : Env) (limit : Nat) (root : Option Info) (g code n : Nat) (s : State)
    (es : List Event) (h : permits env limit root (es.foldl act s).1) :
    guarded env limit root g code n s es = some (execute g code n s es) := by
  induction es generalizing n s with
  | nil =>
    have valid := (guardIff env limit root s.1).mpr h
    simp [guarded,execute,valid]
  | cons e es ih =>
    have valid := (guardIff env limit root s.1).mpr
      (safePrefix env limit root s [] (e::es) h)
    rw [guarded,execute]
    by_cases low : g < n + price e
    · simp [low]
    · have next := ih (n+price e) (act s e) h
      simp [low,valid,next]

theorem refused (env : Env) (limit : Nat) (root : Option Info) (g code n : Nat) (s : State)
    (es : List Event) (paid : n+26 ≤ g) (bad : ¬ permits env limit root s.1) :
    guarded env limit root g code n s (.commit::es) = none := by
  have no := mt (guardIff env limit root s.1).mp bad
  simp [guarded,price,isCommit,no,Nat.not_lt.mpr paid]

theorem eligibleEnd (env : Env) (limit : Nat) (root : Option Info) (g n : Nat) (s : State) :
    (guarded env limit root g 0 n s []).isSome ↔ permits env limit root s.1 := by
  rw [← guardIff]
  cases h : eligible env limit root s.1 <;> simp [guarded,h]

theorem gateOrdering (env : Env) (limit : Nat) (root : Option Info) (g code n : Nat) (s : State)
    (es : List Event) (low : g < n+26) :
    guarded env limit root g code n s (.commit::es) = some (14,n+26,s.2) := by
  simp [guarded,price,low,close]

end Machine.Action

#print axioms Machine.Action.bitCount
#print axioms Machine.Action.encoding
#print axioms Machine.Action.round
#print axioms Machine.Action.truncated
#print axioms Machine.Action.reserveWidth
#print axioms Machine.Action.amountOk
#print axioms Machine.Action.libraryBound
#print axioms Machine.Action.legal
#print axioms Machine.Action.bodyLimit
#print axioms Machine.Action.payloadRoundTrip
#print axioms Machine.Action.bodyRef
#print axioms Machine.Action.reserveRef
#print axioms Machine.Action.codeCell
#print axioms Machine.Action.libMode
#print axioms Machine.Action.message
#print axioms Machine.Action.success
#print axioms Machine.Action.rejection
#print axioms Machine.Action.exhaustedHandler
#print axioms Machine.Action.extraFee
#print axioms Machine.Action.estimateEquivalence
#print axioms Machine.Action.publish
#print axioms Machine.Action.schedule
#print axioms Machine.Action.compose
#print axioms Machine.Action.funded
#print axioms Machine.Action.firstShort
#print axioms Machine.Action.snapshot
#print axioms Machine.Action.saved
#print axioms Machine.Action.rollback
#print axioms Machine.Action.latestSnapshot
#print axioms Machine.Action.ordered
#print axioms Machine.Action.publishAll
#print axioms Machine.Action.entryNoCommit
#print axioms Machine.Action.newAction
#print axioms Machine.Action.samePrice
#print axioms Machine.Action.sameExit
#print axioms Machine.Action.acceptedCommand
#print axioms Machine.Action.rejectedCommand
#print axioms Machine.Action.bodyCost
#print axioms Machine.Action.noSnapshot
#print axioms Machine.Action.snapshots
#print axioms Machine.Action.writeBody
#print axioms Machine.Action.writeSequence
#print axioms Machine.Action.aggregateBill
#print axioms Machine.Action.implicitReturn
#print axioms Machine.Action.allActions
#print axioms Machine.Action.rollbackReturn
#print axioms Machine.Action.committedPrefix
#print axioms Machine.Action.singleEntry
#print axioms Machine.Action.validPrefix
#print axioms Machine.Action.firstInvalid
#print axioms Machine.Action.allValid
#print axioms Machine.Action.programPaid
#print axioms Machine.Action.programRejected
#print axioms Machine.Action.programFault
#print axioms Machine.Action.localHeight
#print axioms Machine.Action.longer
#print axioms Machine.Action.exactHeight
#print axioms Machine.Action.heightBound
#print axioms Machine.Action.checkOne
#print axioms Machine.Action.priorFits
#print axioms Machine.Action.tooMany
#print axioms Machine.Action.badChild
#print axioms Machine.Action.tooDeep
#print axioms Machine.Action.absentRoot
#print axioms Machine.Action.checkDepth
#print axioms Machine.Action.safePrefix
#print axioms Machine.Action.checkpointBound
#print axioms Machine.Action.successfulFixture
#print axioms Machine.Action.guardIff
#print axioms Machine.Action.validated
#print axioms Machine.Action.refused
#print axioms Machine.Action.eligibleEnd
#print axioms Machine.Action.gateOrdering

namespace Machine.Child

-- Stacks grow to the right. Cells denote identities, not encodings.
inductive Slot where
  | integer (x : Int)
  | cell (id : Nat)
  | null
  deriving DecidableEq, Repr

abbrev Snapshot := Option (Nat × Nat)

structure Frame where
  status : Int
  gas : Nat
  stack : List Slot
  saved : Snapshot

def data : Snapshot → Slot
  | none => .null
  | some p => .cell p.1

def actions : Snapshot → Slot
  | none => .null
  | some p => .cell p.2

def suffix (m : Nat) (f : Frame) :=
  (if m/4%2 = 1 then [data f.saved] else []) ++
  (if m/32%2 = 1 then [actions f.saved] else []) ++
  (if m/8%2 = 1 then [Slot.integer f.gas] else [])

def accepted (code : Int) := decide (code = 0 ∨ code = 1)

def pick (m r : Nat) (f : Frame) : Int × List Slot :=
  if !accepted f.status then (f.status,f.stack.drop (f.stack.length-1))
  else if m < 256 then (f.status,f.stack)
  else if f.stack.length < r then (-3,[.integer 0])
  else (f.status,f.stack.drop (f.stack.length-r))

def publish (m r : Nat) (p : List Slot) (f : Frame) :=
  p ++ (pick m r f).2 ++ [.integer (pick m r f).1] ++ suffix m f

theorem optionalDepth (m : Nat) (f : Frame) :
    (suffix m f).length = m/4%2 + m/32%2 + m/8%2 := by
  unfold suffix
  split <;> split <;> split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega

theorem noCommit (m : Nat) (f : Frame) (h : f.saved = none) :
    suffix m f = (if m/4%2 = 1 then [Slot.null] else []) ++
    (if m/32%2 = 1 then [Slot.null] else []) ++
    (if m/8%2 = 1 then [Slot.integer f.gas] else []) := by
  simp [suffix,h,data,actions]

theorem allReturns (m : Nat) (f : Frame)
    (a : m/4%2 = 1) (b : m/32%2 = 1) (c : m/8%2 = 1) :
    suffix m f = [data f.saved,actions f.saved,.integer f.gas] := by
  simp [suffix,a,b,c]

theorem picked (m r : Nat) (f : Frame) (ok : accepted f.status)
    (fixed : 256 ≤ m) (room : r ≤ f.stack.length) :
    pick m r f = (f.status,f.stack.drop (f.stack.length-r)) := by
  simp [pick,ok,Nat.not_lt.mpr fixed,Nat.not_lt.mpr room]

theorem returnCount (m r : Nat) (f : Frame) (ok : accepted f.status)
    (fixed : 256 ≤ m) (room : r ≤ f.stack.length) :
    (pick m r f).2.length = r := by
  rw [picked _ _ _ ok fixed room]; simp; omega

theorem takeAll (m r : Nat) (f : Frame) (ok : accepted f.status)
    (free : m < 256) : pick m r f = (f.status,f.stack) := by
  simp [pick,ok,free]

theorem deficient (m r : Nat) (p : List Slot) (f : Frame) (ok : accepted f.status)
    (fixed : 256 ≤ m) (short : f.stack.length < r) :
    publish m r p f = p ++ [.integer 0,.integer (-3)] ++ suffix m f := by
  simp [publish,pick,ok,Nat.not_lt.mpr fixed,short]

theorem exceptional (m r : Nat) (f : Frame) (bad : accepted f.status = false) :
    pick m r f = (f.status,f.stack.drop (f.stack.length-1)) := by simp [pick,bad]

theorem topOnly (m r : Nat) (p xs : List Slot) (top : Slot) (f : Frame)
    (bad : accepted f.status = false) (h : f.stack = xs ++ [top]) :
    publish m r p f = p ++ [top,.integer f.status] ++ suffix m f := by
  simp [publish,exceptional _ _ _ bad,h]

theorem noPayload (m r : Nat) (p : List Slot) (f : Frame)
    (bad : accepted f.status = false) (h : f.stack = []) :
    publish m r p f = p ++ [.integer f.status] ++ suffix m f := by
  simp [publish,exceptional _ _ _ bad,h]

theorem stackPrefix (m r : Nat) (p : List Slot) (f : Frame) :
    (publish m r p f).take p.length = p := by simp [publish]

theorem stackTail (m r : Nat) (p : List Slot) (f : Frame) :
    (publish m r p f).drop (p.length + (pick m r f).2.length) =
    [.integer (pick m r f).1] ++ suffix m f := by
  rw [publish,← List.length_append,List.append_assoc,List.drop_left]

theorem width (m r : Nat) (p : List Slot) (f : Frame) :
    (publish m r p f).length ≤ p.length + (pick m r f).2.length + 4 := by
  simp only [publish,List.length_append,List.length_cons,List.length_nil,optionalDepth]
  omega

-- The projected leaf uses the two short child programs in runvm_cases.
-- The gas returned on the stack is the child's attempted use.
def ints (xs : List Nat) := xs.map fun (x : Nat) => Slot.integer x
def reported (x : Nat) : Int := if x = 3 ∨ x = 14 then -(x : Int) else x

def charges (t : Nat) := if t = 6 then [26,50] else [18,5]

def leaf (m t lim : Nat) (reg : Nat × Nat) : Frame :=
  let n := Page.charge lim 0 (charges t)
  if lim < n then ⟨-14,n,[.integer n],none⟩
  else if t = 6 then ⟨13,n,[.integer 0],none⟩
  else ⟨0,n,ints (values m),some reg⟩

theorem leafGas (lim t : Nat) : Page.charge lim 0 (charges t) = spent lim t := by
  unfold charges spent
  split <;> simp [Page.charge]

theorem attempted (m t lim : Nat) (reg : Nat × Nat) :
    (leaf m t lim reg).gas = spent lim t := by
  simp only [leaf,leafGas]
  split <;> first | rfl | split <;> rfl

theorem childCutoff (lim t : Nat) :
    spent lim t ≤ lim ↔ (if t = 6 then 76 else 23) ≤ lim := by
  unfold spent; split <;> split <;> omega

theorem committedLeaf (m t lim : Nat) (reg : Nat × Nat) :
    (leaf m t lim reg).saved = some reg ↔ 23 ≤ lim ∧ t ≠ 6 := by
  simp only [leaf,leafGas]
  have h := childCutoff lim t
  split
  · simp; split at h <;> omega
  · split <;> simp_all

theorem leafWidth (m : Nat) : (values m).length ≤ 4 := by unfold values; split <;> decide

theorem fixtureWidth (m t lim : Nat) (reg : Nat × Nat) : (leaf m t lim reg).stack.length ≤ 4 := by
  unfold leaf; dsimp
  split
  · simp
  · split
    · simp
    · simpa [ints] using leafWidth m

theorem sameValues (m r t lim : Nat) (reg : Nat × Nat) :
    pick m r (leaf m t lim reg) =
    (reported (result m r t lim (spent lim t)).1,ints (result m r t lim (spent lim t)).2) := by
  simp only [leaf,leafGas,result]
  split
  · simp [pick,reported,ints,accepted]
  · split
    · simp [pick,reported,ints,accepted]
    · simp [pick,reported,ints,accepted]
      split
      · rfl
      · split <;> simp [List.map_drop]

theorem savedUnderflow (m r t lim : Nat) (reg : Nat × Nat)
    (short : (values m).length < r) (fixed : 256 ≤ m) (ok : 23 ≤ lim) (normal : t ≠ 6) :
    (pick m r (leaf m t lim reg)).1 = -3 ∧ (leaf m t lim reg).saved = some reg := by
  refine ⟨?_,(committedLeaf ..).mpr ⟨ok,normal⟩⟩
  have paid := (childCutoff lim t).mpr (by simp [normal,ok])
  rw [sameValues]
  simp [result,Nat.not_lt.mpr paid,normal,Nat.not_lt.mpr fixed,short,reported]

theorem dropLink (m r t lim : Nat) (p : List Slot) (reg : Nat × Nat) :
    publish m r p (leaf m t lim reg) =
    p ++ ints (result m r t lim (spent lim t)).2 ++
    [.integer (reported (result m r t lim (spent lim t)).1)] ++ suffix m (leaf m t lim reg) := by
  rw [publish,sameValues]

-- The one-slot underflow marker and optional outputs do not incur a copy fee.
def copyCost (m r : Nat) (f : Frame) := (pick m r f).2.length - 32

theorem boundedCopy (m r : Nat) (f : Frame) (small : f.stack.length ≤ 32) :
    copyCost m r f = 0 := by
  unfold copyCost pick
  split
  · simp; omega
  · split
    · simp; omega
    · split <;> simp <;> omega

theorem freeLeaf (m r t lim : Nat) (reg : Nat × Nat) :
    copyCost m r (leaf m t lim reg) = 0 :=
  boundedCopy _ _ _ (Nat.le_trans (fixtureWidth ..) (by decide))

theorem copyAll (m r : Nat) (f : Frame) (ok : accepted f.status)
    (free : m < 256) : copyCost m r f = f.stack.length-32 := by
  simp [copyCost,takeAll _ _ _ ok free]

theorem copyRequested (m r : Nat) (f : Frame) (ok : accepted f.status)
    (fixed : 256 ≤ m) (room : r ≤ f.stack.length) : copyCost m r f = r-32 := by
  simp [copyCost,returnCount _ _ _ ok fixed room]

theorem freeFault (m r : Nat) (f : Frame) (bad : accepted f.status = false) :
    copyCost m r f = 0 := by
  simp [copyCost,exceptional _ _ _ bad]
  omega

theorem freeUnderflow (m r : Nat) (f : Frame) (ok : accepted f.status)
    (fixed : 256 ≤ m) (short : f.stack.length < r) : copyCost m r f = 0 := by
  simp [copyCost,pick,ok,Nat.not_lt.mpr fixed,short]

def fees (m r lim : Nat) (f : Frame) := [debit lim f.gas,copyCost m r f,5]

structure Parent where
  mode : Nat
  requested : Nat
  prior : List Slot
  roots : Nat × Nat
  snapshot : Snapshot

def failed (g : Nat) (saved : Snapshot) : Frame := ⟨-14,g,[.integer g],saved⟩
def restore (p : Parent) (g n lim : Nat) (f : Frame) : Frame :=
  let used := Page.charge g n (fees p.mode p.requested lim f)
  if g < used then failed used p.snapshot
  else ⟨0,used,publish p.mode p.requested p.prior f,some p.roots⟩

theorem restoreCost (p : Parent) (g n lim : Nat) (f : Frame) :
    (restore p g n lim f).gas = Page.charge g n (fees p.mode p.requested lim f) := by
  unfold restore; dsimp; repeat' first | split | rfl

theorem debitedFirst (p : Parent) (g n lim : Nat) (f : Frame)
    (short : g < n + debit lim f.gas) :
    restore p g n lim f = failed (n+debit lim f.gas) p.snapshot := by
  simp [restore,fees,Page.charge,short]

theorem copyOverrun (p : Parent) (g n lim : Nat) (f : Frame)
    (paid : n + debit lim f.gas ≤ g)
    (short : g < n + debit lim f.gas + copyCost p.mode p.requested f) :
    restore p g n lim f = failed (n + debit lim f.gas + copyCost p.mode p.requested f) p.snapshot := by
  simp [restore,fees,Page.charge,short,Nat.not_lt.mpr paid]

theorem returnOverrun (p : Parent) (g n lim : Nat) (f : Frame)
    (paid : n + debit lim f.gas + copyCost p.mode p.requested f ≤ g)
    (short : g < n + debit lim f.gas + copyCost p.mode p.requested f + 5) :
    restore p g n lim f = failed (n + debit lim f.gas + copyCost p.mode p.requested f + 5) p.snapshot := by
  have h : n + debit lim f.gas ≤ g := by omega
  simp [restore,fees,Page.charge,short,Nat.not_lt.mpr paid,Nat.not_lt.mpr h]

theorem restorePaid (p : Parent) (g n lim : Nat) (f : Frame)
    (paid : n + debit lim f.gas + copyCost p.mode p.requested f + 5 ≤ g) :
    restore p g n lim f = ⟨0,n + debit lim f.gas + copyCost p.mode p.requested f + 5,
      publish p.mode p.requested p.prior f,some p.roots⟩ := by
  have h : n + debit lim f.gas ≤ g := by omega
  have h' : n + debit lim f.gas + copyCost p.mode p.requested f ≤ g := by omega
  simp [restore,fees,Page.charge,Nat.not_lt.mpr paid,Nat.not_lt.mpr h,Nat.not_lt.mpr h']

theorem paidIff (p : Parent) (g n lim : Nat) (f : Frame) :
    (restore p g n lim f).status = 0 ↔ n + debit lim f.gas + copyCost p.mode p.requested f + 5 ≤ g := by
  simp only [restore,fees,Page.charge,failed]
  repeat' first | split | solve | simp <;> omega

theorem restoresPrior (p : Parent) (g n lim : Nat) (f : Frame)
    (low : g < n + debit lim f.gas + copyCost p.mode p.requested f + 5) :
    (restore p g n lim f).saved = p.snapshot := by
  have bad := mt (paidIff p g n lim f).mp (Nat.not_le.mpr low)
  unfold restore at *
  dsimp at *
  split at * <;> simp_all [failed]

theorem sameGas (p : Parent) (g n l t : Nat) (reg : Nat × Nat) :
    let lim := limit p.mode l (g-n)
    (restore p g n lim (leaf p.mode t lim reg)).gas =
      (resume p.mode p.requested l t g n).2.1 := by
  dsimp only
  rw [restoreCost]
  simp only [fees,freeLeaf,attempted,resume,Page.charge,Nat.add_zero]
  repeat' first | split | rfl

-- A spine is ordered from caller to callee. Each visible parent
-- tail consists of a RUNVM or RUNVMX followed by implicit return.
-- Operands are supplied and valid, no frame changes its gas limit.
structure Call where
  parent : Parent
  form : Nat
  cap : Nat
  argc : Nat

def enter (c : Call) := [base c.form,40,c.argc-32]

def start (c : Call) := base c.form + 40 + (c.argc-32)

def budget (c : Call) (g : Nat) := limit c.parent.mode c.cap (g-start c)

def invoke (c : Call) (next : Nat → Frame) (g : Nat) :=
  let n := Page.charge g 0 (enter c)
  if g < n then failed n c.parent.snapshot
  else restore c.parent g n (budget c g) (next (budget c g))

def nest : List Call → (Nat → Frame) → Nat → Frame
  | [], next => next
  | c::cs, next => invoke c (nest cs next)

theorem lower (c : Call) : 66 ≤ start c := by unfold start base; split <;> omega

theorem entryShort (c : Call) (next : Nat → Frame) (g : Nat) (short : g < base c.form) :
    invoke c next g = failed (base c.form) c.parent.snapshot := by
  simp [invoke,enter,Page.charge,short]

theorem dispatchShort (c : Call) (next : Nat → Frame) (g : Nat)
    (ok : base c.form ≤ g) (short : g < base c.form + 40) :
    invoke c next g = failed (base c.form + 40) c.parent.snapshot := by
  simp [invoke,enter,Page.charge,short,Nat.not_lt.mpr ok]

theorem argsShort (c : Call) (next : Nat → Frame) (g : Nat)
    (ok : base c.form + 40 ≤ g) (short : g < start c) :
    invoke c next g = failed (start c) c.parent.snapshot := by
  have h : base c.form ≤ g := by omega
  unfold start at *
  simp [invoke,enter,Page.charge,short,Nat.not_lt.mpr ok,Nat.not_lt.mpr h]

theorem starts (c : Call) (next : Nat → Frame) (g : Nat) (ok : start c ≤ g) :
    invoke c next g = restore c.parent g (start c) (budget c g) (next (budget c g)) := by
  have h : base c.form ≤ g := by unfold start at ok; omega
  have h' : base c.form + 40 ≤ g := by unfold start at ok; omega
  unfold start at *
  simp [invoke,enter,Page.charge,Nat.not_lt.mpr ok,Nat.not_lt.mpr h,Nat.not_lt.mpr h']

theorem entersIff (c : Call) (g : Nat) :
    Page.charge g 0 (enter c) ≤ g ↔ start c ≤ g := by
  simp only [enter,Page.charge,Nat.zero_add,start]
  repeat' first | split | omega

theorem fullDebit (c : Call) (next : Nat → Frame) (g : Nat)
    (ok : start c ≤ g) (uncapped : budget c g = g-start c)
    (overrun : budget c g < (next (budget c g)).gas) :
    invoke c next g = failed (g+1) c.parent.snapshot := by
  rw [starts _ _ _ ok,debitedFirst]
  · rw [over _ _ overrun]
    congr 1; omega
  · rw [over _ _ overrun]; omega

theorem isolate (c : Call) (next : Nat → Frame) (g : Nat) (ok : start c ≤ g)
    (overrun : budget c g < (next (budget c g)).gas)
    (fault : accepted (next (budget c g)).status = false) :
    (invoke c next g).status = 0 ↔ start c + budget c g + 6 ≤ g := by
  rw [starts _ _ _ ok,paidIff,over _ _ overrun,freeFault _ _ _ fault]
  omega

theorem preserveOnFailure (c : Call) (next : Nat → Frame) (g : Nat)
    (err : (invoke c next g).status ≠ 0) : (invoke c next g).saved = c.parent.snapshot := by
  unfold invoke restore at *
  dsimp at *
  split
  · rfl
  · split <;> simp_all [failed]

theorem cohere (c : Call) (next : Nat → Frame) (g : Nat) :
    (invoke c next g).status = 0 ↔ (invoke c next g).gas ≤ g := by
  unfold invoke restore
  dsimp
  split
  · simp [failed]; omega
  · split <;> simp [failed] <;> omega

theorem nestedAppend (xs ys : List Call) (next : Nat → Frame) :
    nest (xs++ys) next = nest xs (nest ys next) := by
  induction xs with
  | nil => rfl
  | cons c cs ih => simp [nest,ih]

def walk : List Call → Nat → Option Nat
  | [], g => some g
  | c::cs,g => if start c ≤ g then walk cs (budget c g) else none

theorem walkAppend (xs ys : List Call) (g : Nat) :
    walk (xs++ys) g = (walk xs g).bind (walk ys) := by
  induction xs generalizing g with
  | nil => rfl
  | cons c cs ih => simp only [List.cons_append,walk]; split <;> simp [ih]

theorem reachCap (xs : List Call) (g k : Nat) (h : walk xs g = some k) :
    66 * xs.length + k ≤ g := by
  induction xs generalizing g with
  | nil => simp [walk] at h; simp [h]
  | cons c cs ih =>
    rw [walk] at h
    split at h
    · have z := ih _ h
      have y : budget c g ≤ g - start c := bound ..
      have x := lower c
      rw [List.length_cons]
      omega
    · contradiction

theorem noAccess (xs : List Call) (a b : Nat → Frame) (g : Nat) (h : walk xs g = none) :
    nest xs a g = nest xs b g := by
  induction xs generalizing g with
  | nil => contradiction
  | cons c cs ih =>
    rw [walk] at h
    rw [nest,nest]
    split at h
    · rename_i ok
      rw [starts _ _ _ ok, starts _ _ _ ok, ih _ h]
    · rename_i low
      have over := Nat.lt_of_not_ge (mt (entersIff c g).mp low)
      simp [invoke,over]

theorem recursionBound (xs : List Call) (a b : Nat → Frame) (g : Nat) (short : g < 66 * xs.length) :
    nest xs a g = nest xs b g := by
  apply noAccess
  cases h : walk xs g with
  | none => rfl
  | some k => have over := reachCap _ _ _ h; omega

-- The original model packs three optional slots into a small mask.
def observed (mask gas : Nat) (saved : Snapshot) :=
  (if mask%2 = 1 then [data saved] else []) ++
  (if mask/2%2 = 1 then [actions saved] else []) ++
  (if mask/4%2 = 1 then [Slot.integer gas] else [])

theorem unpackMask (m : Nat) :
    slots m%2 = m/4%2 ∧ slots m/2%2 = m/32%2 ∧ slots m/4%2 = m/8%2 := by
  unfold slots
  have bin (x : Nat) : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases bin (m/4) with a|a <;> rcases bin (m/32) with b|b <;> rcases bin (m/8) with c|c <;> simp [a,b,c]

theorem unpackReturns (m : Nat) (f : Frame) :
    observed (slots m) f.gas f.saved = suffix m f := by
  obtain ⟨a,b,c⟩ := unpackMask m
  simp [observed,suffix,a,b,c]

theorem childSave (m r t lim : Nat) (reg : Nat × Nat) :
    (leaf m t lim reg).saved =
      if (result m r t lim (spent lim t)).1 = 0 ∨ (result m r t lim (spent lim t)).1 = 3
      then some reg else none := by
  simp only [leaf,leafGas,result]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

def decode (p : Parent) (reg : Nat × Nat) : Nat × Nat × List Nat → Option Frame
  | (14,n,_) => some (failed n p.snapshot)
  | (0,n,code::gas::mask::xs) =>
    let saved := if code = 0 ∨ code = 3 then some reg else none
    some ⟨0,n,p.prior ++ ints xs ++ [.integer (reported code)] ++ observed mask gas saved,some p.roots⟩
  | _ => none

theorem samePublication (p : Parent) (g n l t : Nat) (reg : Nat × Nat) :
    let lim := limit p.mode l (g-n)
    decode p reg (resume p.mode p.requested l t g n) =
      some (restore p g n lim (leaf p.mode t lim reg)) := by
  let lim := limit p.mode l (g-n)
  let f := leaf p.mode t lim reg
  have bill : Page.charge g n (fees p.mode p.requested lim f) =
      Page.charge g n [debit lim (spent lim t),5] := by
    simp only [fees,f,freeLeaf,attempted,Page.charge,Nat.add_zero]
    repeat' first | rfl | split
  dsimp only [resume,restore]
  rw [bill]
  split
  · rfl
  · rw [decode,dropLink,← unpackReturns,attempted,childSave _ p.requested]

def calls (p : Parent) (form l : Nat) : Call := ⟨p,form,l,2⟩

theorem oneFrame (p : Parent) (g k l t : Nat) (reg : Nat × Nat)
    (ok : base k + 40 ≤ g) (valid : p.mode < 512) (child : t = 0 ∨ t = 6) :
    decode p reg (run k p.mode p.requested l t g) =
      some (invoke (calls p k l) (fun cap => leaf p.mode t cap reg) g) := by
  have paid : start (calls p k l) ≤ g := by simpa [start,calls] using ok
  have funded : base k ≤ g := by omega
  rw [starts _ _ _ paid]
  have ready : run k p.mode p.requested l t g =
      resume p.mode p.requested l t g (base k+40) := by
    rcases child with h|h <;>
      simp [h,run,reject,Nat.not_le.mpr valid,Page.charge,Nat.not_lt.mpr funded,Nat.not_lt.mpr ok]
  rw [ready,samePublication]
  rfl

theorem allBudgets (p : Parent) (g k l t : Nat) (reg : Nat × Nat)
    (valid : p.mode < 512) (child : t = 0 ∨ t = 6) :
    decode p reg (run k p.mode p.requested l t g) =
      some (invoke (calls p k l) (fun cap => leaf p.mode t cap reg) g) := by
  by_cases ok : base k + 40 ≤ g
  · exact oneFrame _ _ _ _ _ _ ok valid child
  have low := Nat.lt_of_not_ge ok
  by_cases first : g < base k
  · rw [entryShort _ _ _ (by exact first)]
    rcases child with h|h <;> simp [h,calls,run,reject,Nat.not_le.mpr valid,Page.charge,first,decode]
  · rw [dispatchShort _ _ _ (by exact Nat.le_of_not_gt first) (by exact low)]
    rcases child with h|h <;>
      simp [h,calls,run,reject,Nat.not_le.mpr valid,Page.charge,first,low,decode]

theorem entryRejected (m r t k g l : Nat) (bad : reject m t ≠ 0) :
    run k m r l t g =
    if g < base k then (14,base k,[base k]) else
    if g < base k + 50 then (14,base k+50,[base k+50]) else (reject m t,base k+50,[0]) := by
  simp [run,bad,Page.charge]
  repeat' first | split | rfl | contradiction

theorem operandRejected (m r t k g l : Nat) (mode : m < 512) (args : t = 1 ∨ t = 2 ∨ t = 3) :
    run k m r l t g =
    if g < base k then (14,base k,[base k]) else
    if g < base k+40 then (14,base k+40,[base k+40]) else
    if g < base k+90 then (14,base k+90,[base k+90]) else
    (if t = 1 then 2 else if t = 2 then 7 else 5,base k+90,[0]) := by
  rcases args with h|h|h <;>
    simp [h,run,reject,Nat.not_le.mpr mode,Page.charge,Nat.add_assoc]
  repeat' first | split | rfl | contradiction

-- Invert the downward budget transfer without executing a child.
def floorBudget : List Call → Nat → Option Nat
  | [], k => some k
  | c::cs, k => (floorBudget cs k).bind fun n =>
    if c.parent.mode/8%2 = 1 ∧ c.cap < n then none else some (start c + n)

def enoughFor (k : Nat) (x : Option Nat) := ∃ n, x = some n ∧ k ≤ n

theorem budgetIff (c : Call) (g k : Nat) :
    start c ≤ g ∧ k ≤ budget c g ↔
      start c + k ≤ g ∧ (c.parent.mode/8%2 = 1 → k ≤ c.cap) := by
  unfold budget limit
  split <;> omega

theorem descend (xs : List Call) (k g : Nat) :
    enoughFor k (walk xs g) ↔ ∃ n, floorBudget xs k = some n ∧ n ≤ g := by
  induction xs generalizing g with
  | nil => simp [walk,enoughFor,floorBudget]
  | cons c cs ih =>
    have step : enoughFor k (walk (c::cs) g) ↔
        start c ≤ g ∧ enoughFor k (walk cs (budget c g)) := by
      rw [walk]; split
      · simp_all
      · rename_i low; simp [low,enoughFor]
    rw [step,ih,floorBudget]
    cases h : floorBudget cs k with
    | none => simp
    | some n =>
      simp only [Option.some.injEq,exists_eq_left',Option.bind_some]
      rw [budgetIff]
      split
      · simp; omega
      · simp; omega

theorem monotone (xs : List Call) (g h k : Nat) (ok : enoughFor k (walk xs g)) (grow : g ≤ h) :
    enoughFor k (walk xs h) := by
  obtain ⟨n,a,b⟩ := (descend ..).mp ok
  exact (descend ..).mpr ⟨n,a,Nat.le_trans b grow⟩

theorem unreachable (xs : List Call) (g k : Nat) (blocked : floorBudget xs k = none) :
    ¬ enoughFor k (walk xs g) := by simp [descend,blocked]

theorem exactMinimum (xs : List Call) (n k : Nat) (h : floorBudget xs k = some n) :
    enoughFor k (walk xs n) ∧ ∀ g, g < n → ¬ enoughFor k (walk xs g) := by
  simp only [descend,h]
  simp

theorem minimumSum (xs : List Call) (n k : Nat) (h : floorBudget xs k = some n) :
    n = (xs.map start).sum + k := by
  induction xs generalizing n with
  | nil => simpa [floorBudget] using h.symm
  | cons c cs ih =>
    rw [floorBudget] at h
    cases e : floorBudget cs k with
    | none => simp [e] at h
    | some p =>
      have eq := ih p e
      simp only [e,Option.bind_some] at h
      split at h
      · contradiction
      · simp only [Option.some.injEq] at h
        simp only [List.map_cons,List.sum_cons]
        omega

theorem blockedTail (xs : List Call) (g : Nat) (a b : Nat → Frame)
    (blocked : floorBudget xs 0 = none) : nest xs a g = nest xs b g := by
  apply noAccess
  have cut := unreachable xs g 0 blocked
  cases h : walk xs g with
  | none => rfl
  | some n => exact False.elim (cut ⟨n,h,Nat.zero_le _⟩)

theorem appendLimit (xs ys : List Call) (k : Nat) :
    floorBudget (xs++ys) k = (floorBudget ys k).bind (floorBudget xs) := by
  induction xs with
  | nil => rw [List.nil_append]; cases floorBudget ys k <;> rfl
  | cons c cs ih =>
    simp only [List.cons_append,floorBudget,ih]
    cases floorBudget ys k <;> rfl

-- Split the available parent stack after removing the optional arguments,
-- code and count. This takes exactly the top argc slots without reversing.
def transfer (xs : List Slot) (argc : Nat) :=
  if argc ≤ xs.length then some (xs.take (xs.length-argc),xs.drop (xs.length-argc))
  else none

theorem transferIff (xs : List Slot) (argc : Nat) :
    transfer xs argc = none ↔ xs.length < argc := by
  unfold transfer; split <;> simp <;> omega

theorem transferExact (xs ys : List Slot) :
    transfer (xs++ys) ys.length = some (xs,ys) := by
  simp [transfer]

theorem transferWidth (xs : List Slot) (argc : Nat) (p ys : List Slot)
    (ok : transfer xs argc = some (p,ys)) : p++ys = xs ∧ ys.length = argc := by
  unfold transfer at ok
  split at ok
  · cases ok
    simp; omega
  · contradiction

def childStack (m : Nat) (xs : List Slot) :=
  if m%4 = 3 then xs ++ [.integer 0] else xs

theorem modeZero (m : Nat) (xs : List Slot) :
    (childStack m xs).take xs.length = xs := by
  unfold childStack; split <;> simp

theorem fixtureTransfer (m : Nat) (xs : List Slot) :
    transfer (xs ++ ints [10,11]) 2 = some (xs,ints [10,11]) ∧
      childStack m (ints [10,11]) ++ [.integer 7] = ints (values m) := by
  refine ⟨transferExact _ (ints [10,11]),?_⟩
  unfold childStack values; split <;> rfl

-- Compute a successful unwind without using the outer gas budget. All
-- child charges here are fully funded. No off-by-one debit can occur.
def assemble (c : Call) (f : Frame) : Frame :=
  ⟨0,start c + f.gas + copyCost c.parent.mode c.parent.requested f + 5,
   publish c.parent.mode c.parent.requested c.parent.prior f,some c.parent.roots⟩

def total (cs : List Call) (f : Frame) := cs.foldr assemble f

def allows (c : Call) (n : Nat) := c.parent.mode/8%2 = 1 → n ≤ c.cap

def limitsOK : List Call → Frame → Prop
  | [], _ => True
  | c::cs,f => allows c (total cs f).gas ∧ limitsOK cs f

def allFunded : List Call → Frame → Nat → Prop
  | [],f,g => f.gas ≤ g
  | c::cs,f,g => start c ≤ g ∧ allFunded cs f (budget c g) ∧
      (total (c::cs) f).gas ≤ g

theorem assembleOne (c : Call) (f : Frame) (next : Nat → Frame) (g : Nat)
    (ok : allows c f.gas) (fee : (assemble c f).gas ≤ g)
    (spec : f.gas ≤ budget c g → next (budget c g) = f) :
    invoke c next g = assemble c f := by
  simp only [assemble] at fee
  have enough := (budgetIff c g f.gas).mpr ⟨by omega,ok⟩
  rw [starts _ _ _ enough.1,spec enough.2,restorePaid]
  · rw [paid _ _ enough.2]; rfl
  · rw [paid _ _ enough.2]; exact fee

theorem plannedIff (cs : List Call) (f : Frame) (g : Nat) :
    allFunded cs f g ↔ limitsOK cs f ∧ (total cs f).gas ≤ g := by
  induction cs generalizing g with
  | nil => simp [allFunded,limitsOK,total]
  | cons c cs ih =>
    rw [allFunded,limitsOK,ih]
    constructor
    · rintro ⟨a,⟨b,d⟩,e⟩
      exact ⟨⟨((budgetIff ..).mp ⟨a,d⟩).2,b⟩,e⟩
    · rintro ⟨⟨a,b⟩,e⟩
      have q : start c + (total cs f).gas ≤ g := by
        change (assemble c (total cs f)).gas ≤ g at e
        simp only [assemble] at e
        omega
      have h := (budgetIff ..).mpr ⟨q,a⟩
      exact ⟨h.1,⟨b,h.2⟩,e⟩

theorem plannedRun (cs : List Call) (f : Frame) (next : Nat → Frame) (g : Nat)
    (legal : limitsOK cs f) (funded : (total cs f).gas ≤ g)
    (spec : ∀ k, f.gas ≤ k → next k = f) :
    nest cs next g = total cs f := by
  induction cs generalizing g with
  | nil => exact spec _ funded
  | cons c cs ih =>
    rw [nest]
    rw [limitsOK] at legal
    exact assembleOne _ _ _ _ legal.1 funded (fun h => ih _ legal.2 h)

theorem sumFloor (cs : List Call) (f : Frame) :
    (cs.map start).sum + 5*cs.length + f.gas ≤ (total cs f).gas := by
  induction cs with
  | nil => simp [total]
  | cons c cs ih =>
    change _ ≤ (assemble c (total cs f)).gas
    simp only [assemble,List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem pathCap (cs : List Call) (f : Frame) (g : Nat) (paid : allFunded cs f g) :
    71*cs.length + f.gas ≤ g := by
  have h : 66*cs.length ≤ (cs.map start).sum := by
    clear paid
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have lo := lower c
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have bill := sumFloor cs f
  have enough := ((plannedIff ..).mp paid).2
  omega

theorem fullBudget (xs ys : List Call) (f : Frame) :
    total (xs++ys) f = total xs (total ys f) := by simp [total]

theorem capSplit (xs ys : List Call) (f : Frame) :
    limitsOK (xs++ys) f ↔ limitsOK xs (total ys f) ∧ limitsOK ys f := by
  induction xs with
  | nil => simp [limitsOK]
  | cons c cs ih => simp only [List.cons_append,limitsOK,fullBudget,ih,and_assoc]

theorem fundedLeaf (m t : Nat) (reg : Nat × Nat) (g : Nat)
    (paid : (if t = 6 then 76 else 23) ≤ g) :
    leaf m t g reg = leaf m t 76 reg := by
  simp only [leaf,leafGas,spent]
  split at paid <;> rename_i h <;> simp [h] at *
  all_goals repeat' first | split | rfl | omega

theorem concrete (cs : List Call) (m t g : Nat) (reg : Nat × Nat)
    (ok : limitsOK cs (leaf m t 76 reg)) (fee : (total cs (leaf m t 76 reg)).gas ≤ g) :
    nest cs (fun k => leaf m t k reg) g = total cs (leaf m t 76 reg) := by
  apply plannedRun _ _ _ _ ok fee
  intro k h
  rw [attempted] at h
  exact fundedLeaf m t reg k (by simpa [spent] using h)

theorem splice (xs ys : List Call) (f : Frame) (n g : Nat) (next : Nat → Frame)
    (reach : walk xs g = some n)
    (ok : limitsOK ys f) (paid : (total ys f).gas ≤ n)
    (spec : ∀ k, f.gas ≤ k → next k = f) :
    nest (xs++ys) next g = nest xs (fun _ => total ys f) g := by
  rw [nestedAppend]
  induction xs generalizing g with
  | nil =>
    simp [walk] at reach
    subst g
    exact plannedRun ys f next n ok paid spec
  | cons c cs ih =>
    rw [walk] at reach
    split at reach
    · rename_i h
      rw [nest,nest,starts _ _ _ h,starts _ _ _ h,ih _ reach]
    · contradiction

theorem outerSuccess (c : Call) (cs : List Call) (f : Frame) (g : Nat)
    (next : Nat → Frame) (ok : allFunded (c::cs) f g)
    (spec : ∀ k, f.gas ≤ k → next k = f) :
    (nest (c::cs) next g).status = 0 ∧
    (nest (c::cs) next g).saved = some c.parent.roots ∧
    (nest (c::cs) next g).stack.take c.parent.prior.length = c.parent.prior := by
  obtain ⟨a,b⟩ := (plannedIff ..).mp ok
  rw [plannedRun _ _ _ _ a b spec]
  exact ⟨rfl,rfl,stackPrefix _ _ _ _⟩

end Machine.Child

#print axioms Machine.Child.optionalDepth
#print axioms Machine.Child.noCommit
#print axioms Machine.Child.allReturns
#print axioms Machine.Child.picked
#print axioms Machine.Child.returnCount
#print axioms Machine.Child.takeAll
#print axioms Machine.Child.deficient
#print axioms Machine.Child.exceptional
#print axioms Machine.Child.topOnly
#print axioms Machine.Child.noPayload
#print axioms Machine.Child.stackPrefix
#print axioms Machine.Child.stackTail
#print axioms Machine.Child.width
#print axioms Machine.Child.leafGas
#print axioms Machine.Child.attempted
#print axioms Machine.Child.childCutoff
#print axioms Machine.Child.committedLeaf
#print axioms Machine.Child.leafWidth
#print axioms Machine.Child.fixtureWidth
#print axioms Machine.Child.sameValues
#print axioms Machine.Child.savedUnderflow
#print axioms Machine.Child.dropLink
#print axioms Machine.Child.boundedCopy
#print axioms Machine.Child.freeLeaf
#print axioms Machine.Child.copyAll
#print axioms Machine.Child.copyRequested
#print axioms Machine.Child.freeFault
#print axioms Machine.Child.freeUnderflow
#print axioms Machine.Child.restoreCost
#print axioms Machine.Child.debitedFirst
#print axioms Machine.Child.copyOverrun
#print axioms Machine.Child.returnOverrun
#print axioms Machine.Child.restorePaid
#print axioms Machine.Child.paidIff
#print axioms Machine.Child.restoresPrior
#print axioms Machine.Child.sameGas
#print axioms Machine.Child.lower
#print axioms Machine.Child.entryShort
#print axioms Machine.Child.dispatchShort
#print axioms Machine.Child.argsShort
#print axioms Machine.Child.starts
#print axioms Machine.Child.entersIff
#print axioms Machine.Child.fullDebit
#print axioms Machine.Child.isolate
#print axioms Machine.Child.preserveOnFailure
#print axioms Machine.Child.cohere
#print axioms Machine.Child.nestedAppend
#print axioms Machine.Child.walkAppend
#print axioms Machine.Child.reachCap
#print axioms Machine.Child.noAccess
#print axioms Machine.Child.recursionBound
#print axioms Machine.Child.unpackMask
#print axioms Machine.Child.unpackReturns
#print axioms Machine.Child.childSave
#print axioms Machine.Child.samePublication
#print axioms Machine.Child.oneFrame
#print axioms Machine.Child.allBudgets
#print axioms Machine.Child.entryRejected
#print axioms Machine.Child.operandRejected
#print axioms Machine.Child.budgetIff
#print axioms Machine.Child.descend
#print axioms Machine.Child.monotone
#print axioms Machine.Child.unreachable
#print axioms Machine.Child.exactMinimum
#print axioms Machine.Child.minimumSum
#print axioms Machine.Child.blockedTail
#print axioms Machine.Child.appendLimit
#print axioms Machine.Child.transferIff
#print axioms Machine.Child.transferExact
#print axioms Machine.Child.transferWidth
#print axioms Machine.Child.modeZero
#print axioms Machine.Child.fixtureTransfer
#print axioms Machine.Child.assembleOne
#print axioms Machine.Child.plannedIff
#print axioms Machine.Child.plannedRun
#print axioms Machine.Child.sumFloor
#print axioms Machine.Child.pathCap
#print axioms Machine.Child.fullBudget
#print axioms Machine.Child.capSplit
#print axioms Machine.Child.fundedLeaf
#print axioms Machine.Child.concrete
#print axioms Machine.Child.splice
#print axioms Machine.Child.outerSuccess

namespace Machine.ArgFlow

-- Replay encodes a stack by its retained prefix, top suffix and markers.
-- Check that the compact form restores the same sequence as a frame split.
abbrev Stack := List Nat

def top (xs : Stack) (n : Nat) := xs.drop (xs.length-n)
def below (xs : Stack) (n : Nat) := xs.take (xs.length-n)
def expand (xs : Stack) : List Nat → Stack
  | a::b::flags => xs.take a ++ top xs b ++ flags
  | other => other

theorem disjoint (xs : Stack) (n : Nat) : below xs n ++ top xs n = xs := by
  simp [below,top]

theorem wholeTop (xs : Stack) (n : Nat) (ok : xs.length ≤ n) :
    top xs n = xs := by simp [top,Nat.sub_eq_zero_of_le ok]

theorem cutDepth (xs : Stack) (n : Nat) :
    (below xs n).length = xs.length - n ∧ (top xs n).length = min xs.length n := by
  simp [below,top]
  omega

theorem keepTop (xs : Stack) (n r : Nat) (ok : r ≤ n) :
    top (top xs n) r = top xs r := by
  unfold top
  simp only [List.length_drop,List.drop_drop]
  congr 1
  omega

theorem lastMarker (xs : Stack) (n mark : Nat) :
    top (xs ++ [mark]) (n+1) = top xs n ++ [mark] := by
  simp only [top,List.length_append,List.length_cons,List.length_nil]
  rw [Nat.add_sub_add_right,List.drop_append_of_le_length (Nat.sub_le ..)]

theorem renderedWidth (xs : Stack) (a b : Nat) (ms : Stack) (ok : a + b ≤ xs.length) :
    (expand xs (a::b::ms)).length = a + b + ms.length := by
  simp [expand,top]; omega

theorem renderedPrefix (xs : Stack) (a b : Nat) (ms : Stack) (ok : a + b ≤ xs.length) :
    (expand xs (a::b::ms)).take a = xs.take a := by
  rw [expand,List.append_assoc]
  have n : (xs.take a).length = a := by simp; omega
  exact (congrArg (fun i => ((xs.take a)++(top xs b ++ ms)).take i) n.symm).trans
    List.take_left

def available (k : Nat) (args : Stack) := if capture k then args else args ++ [7]

def resumeStack (xs : Stack) (k a t : Nat) :=
  below xs a ++ top (available k (top xs a)) t ++ [9]

def frameCode (n k a t : Nat) :=
  let markers := if capture k ∨ t = 0 then [9] else [7,9]
  let suffix := if capture k then t else t-1
  (n-a)::suffix::markers

theorem returnOrder (xs : Stack) (k a t : Nat) (ok : t ≤ if capture k then a else a+1) :
    resumeStack xs k a t = expand xs (frameCode xs.length k a t) := by
  cases h : capture k
  · cases t with
    | zero => simp [resumeStack,available,h,top,frameCode,expand,below]
    | succ t =>
      simp [h] at ok
      simp [resumeStack,available,h,lastMarker,keepTop _ _ _ ok,frameCode,expand,below]
  · simp [h] at ok
    simp [resumeStack,available,h,keepTop _ _ _ ok,frameCode,expand,below]

theorem noOverlap (xs : Stack) (k a t : Nat) (fit : a ≤ xs.length)
    (ok : t ≤ if capture k then a else a+1) :
    xs.length-a + (if capture k then t else t-1) ≤ xs.length := by
  split at ok <;> split <;> first | omega | contradiction

theorem availableCount (xs : Stack) (k a : Nat) (fit : a ≤ xs.length) :
    (available k (top xs a)).length = if capture k then a else a+1 := by
  unfold available
  split <;> simp [top] <;> omega

theorem decodeDepth (k p r c n : Nat) (ok : fault k p r c n = 0) :
    count p n ≤ n := by
  unfold fault at ok
  repeat' split at ok
  all_goals omega

theorem successfulCall (k p r c n : Nat) (ok : fault k p r c n = 0)
    (save : returns k = false) (call : jumps k = false) (target : c ≠ 2)
    (room : count r (if capture k then count p n else count p n + 1) ≤
      (if capture k then count p n else count p n + 1)) :
    (plan k p r c n).1 = 0 ∧ (plan k p r c n).2.2 =
      frameCode n k (count p n) (count r (if capture k then count p n else count p n + 1)) := by
  simp [plan,ok,save,call,target,Nat.not_lt.mpr room,frameCode]

theorem lateReject (k p r c n : Nat) (ok : fault k p r c n = 0)
    (save : returns k = false) (call : jumps k = false) (target : c ≠ 2)
    (short : count r (if capture k then count p n else count p n + 1) >
      (if capture k then count p n else count p n + 1)) :
    (plan k p r c n).1 = 2 ∧ (plan k p r c n).2.2 = [0] := by
  simp [plan,ok,save,call,target,short]

theorem directOrder (xs : Stack) (k p r c : Nat) (ok : fault k p r c xs.length = 0)
    (save : returns k = false) (call : jumps k = false) (target : c ≠ 2)
    (room : count r (available k (top xs (count p xs.length))).length ≤
      (available k (top xs (count p xs.length))).length) :
    expand xs (plan k p r c xs.length).2.2 =
      resumeStack xs k (count p xs.length) (count r (available k (top xs (count p xs.length))).length) := by
  rw [availableCount _ _ _ (decodeDepth _ _ _ _ _ ok)] at room ⊢
  rw [(successfulCall _ _ _ _ _ ok save call target room).2,returnOrder _ _ _ _ room]

theorem returnOnly (xs : Stack) (k p r c : Nat) (ok : fault k p r c xs.length = 0)
    (ret : returns k) :
    expand xs (plan k p r c xs.length).2.2 = top xs (count p xs.length) := by
  simp [plan,ok,ret,expand]

theorem jumpOnly (xs : Stack) (k p r c : Nat) (ok : fault k p r c xs.length = 0)
    (ret : returns k = false) (branch : jumps k ∨ c = 2) :
    expand xs (plan k p r c xs.length).2.2 = top xs (count p xs.length) ++ [7] := by
  rcases branch with h|h
  · simp [plan,ok,ret,h,expand]
  · subst c; cases j : jumps k <;> simp [plan,ok,ret,expand,j]

theorem earlyAbort (k p r c n : Nat) (bad : fault k p r c n ≠ 0) :
    plan k p r c n = (fault k p r c n,charges k p r c ++ [50],[0]) := by simp [plan,bad]

theorem exitCounts (k p r c n : Nat) (args : fault k p r c n = 0)
    (regular : returns k = false) (caller : jumps k = false) (target : c ≠ 2) :
    (plan k p r c n).1 = 0 ↔ count r (if capture k then count p n else count p n+1)
      ≤ (if capture k then count p n else count p n+1) := by
  cases h : capture k <;> simp [plan,args,regular,caller,target,h]
  all_goals split <;> simp <;> omega

theorem fundedResult (g k p r c n : Nat)
    (ok : (plan k p r c n).2.1.sum ≤ g) :
    run g k p r c n = ((plan k p r c n).1,(plan k p r c n).2.1.sum,(plan k p r c n).2.2) := by
  have price := Builder.spendCovered g 0 (plan k p r c n).2.1 (by simpa)
  simp [run,price,Nat.not_lt.mpr ok]

theorem spliceBill (xs ys : List Nat) (g n : Nat) (ok : n+xs.sum ≤ g) :
    Builder.spend g n (xs++ys) = Builder.spend g (n+xs.sum) ys := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons] at ok
    simp only [List.cons_append,List.sum_cons,Builder.spend]
    rw [ite_eq_right (by omega),ih _ (by omega),Nat.add_assoc]

theorem firstMissing (g k p r c n : Nat) (a b : List Nat) (e : Nat)
    (shape : (plan k p r c n).2.1 = a++e::b) (ok : a.sum ≤ g) (low : g < a.sum+e) :
    run g k p r c n = (14,a.sum+e,[a.sum+e]) := by
  simp [run,shape,spliceBill _ _ g 0 (by simpa),Builder.spend,low]

theorem covers (xs : List Nat) (g n : Nat) :
    Builder.spend g n xs ≤ g ↔ n + xs.sum ≤ g := by
  induction xs generalizing n with
  | nil => simp [Builder.spend]
  | cons x xs ih =>
    rw [Builder.spend,List.sum_cons]
    split
    · omega
    · rw [ih]; omega

theorem budgetExact (g k p r c n : Nat) :
    (run g k p r c n).2.1 ≤ g ↔ (plan k p r c n).2.1.sum ≤ g := by
  simp only [run]
  split <;> simp [covers]

theorem savedStack (xs : Stack) (k p r c g : Nat) (ok : fault k p r c xs.length = 0)
    (ret : returns k = false) (call : jumps k = false) (target : c ≠ 2)
    (funded : (plan k p r c xs.length).2.1.sum ≤ g)
    (success : (run g k p r c xs.length).1 = 0) :
    let a := count p xs.length
    let t := count r (available k (top xs a)).length
    expand xs (run g k p r c xs.length).2.2 = resumeStack xs k a t := by
  rw [fundedResult _ _ _ _ _ _ funded] at success ⊢
  apply directOrder _ _ _ _ _ ok ret call target
  rw [availableCount _ _ _ (decodeDepth _ _ _ _ _ ok)]
  exact (exitCounts _ _ _ _ _ ok ret call target).mp success

-- Fixed CALLXARGS. Each nested target is supplied inline and resumes
-- with PUSHINT 9. The innermost target executes PUSHINT 7.
structure Step where
  takeN : Nat
  returnN : Nat

abbrev Plan := Nat × List Nat × Stack

def startCost (a : Step) (n : Nat) := [18,26,entry 0 a.takeN n]

def finish (a : Step) (xs : Stack) (sub : Plan) : Plan :=
  let prior := below xs a.takeN
  let before := startCost a xs.length ++ sub.2.1
  if sub.1 ≠ 0 then (sub.1,before,sub.2.2)
  else if sub.2.2.length < a.returnN then (2,before++[50],[0])
  else (0,before++[restore prior.length sub.2.2.length a.returnN,18,5],
    prior ++ top sub.2.2 a.returnN ++ [9])

def lowerFrame (a : Step) (xs : Stack) (next : Stack → Plan) : Plan :=
  if xs.length < a.takeN then (2,[18,26,50],[0])
  else finish a xs (next (top xs a.takeN))

def chain : List Step → Stack → Plan
  | [], xs => (0,[18,5],xs++[7])
  | a::as, xs => lowerFrame a xs (chain as)

def measure (g : Nat) (result : Plan) : Nat × Nat × Stack :=
  let used := Page.charge g 0 result.2.1
  if g < used then (14,used,[used]) else (result.1,used,result.2.2)

theorem inRange (a : Step) (n : Nat) (p : a.takeN ≤ 15) (r : a.returnN ≤ 15) :
    fault 0 a.takeN a.returnN 1 n = if n < a.takeN then 2 else 0 := by
  simp [fault,bad,count,show a.takeN ≠ 259 by omega,show a.takeN ≠ 258 by omega,
    show a.takeN ≠ 257 by omega,show a.takeN ≠ 256 by omega,show a.takeN ≠ 255 by omega,
    show a.returnN ≠ 258 by omega,show a.returnN ≠ 257 by omega,show a.returnN ≠ 255 by omega]

theorem enterDepth (a : Step) (xs : Stack) (short : xs.length < a.takeN) (as : List Step) :
    chain (a::as) xs = (2,[18,26,50],[0]) := by simp [chain,lowerFrame,short]

theorem firstError (a : Step) (xs : Stack) (as : List Step) (ok : a.takeN ≤ xs.length)
    (bad : (chain as (top xs a.takeN)).1 ≠ 0) :
    chain (a::as) xs =
      let sub := chain as (top xs a.takeN)
      (sub.1,startCost a xs.length ++ sub.2.1,sub.2.2) := by
  simp [chain,lowerFrame,Nat.not_lt.mpr ok,finish,bad]

theorem resultWidth (a : Step) (xs : Stack) (as : List Step)
    (ok : (chain (a::as) xs).1 = 0) :
    (chain (a::as) xs).2.2.length = xs.length-a.takeN + a.returnN + 1 := by
  rw [chain,lowerFrame] at ok ⊢
  split
  · simp_all
  · simp only [finish] at ok ⊢
    split
    · simp_all
    · split
      · simp_all
      · simp only [List.length_append,List.length_cons,List.length_nil,(cutDepth _ _).1,(cutDepth _ _).2]; omega

theorem sameMeter (xs : List Nat) (g n : Nat) :
    Page.charge g n xs = Builder.spend g n xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp [Page.charge,Builder.spend,ih]

theorem rawAgreement (a : Step) (xs : Stack) (p : a.takeN ≤ 15) (r : a.returnN ≤ 15) :
    chain [a] xs =
      let out := plan 0 a.takeN a.returnN 1 xs.length
      (out.1,out.2.1,expand xs out.2.2) := by
  have ht : a.takeN ≠ 256 := by omega
  have hr : a.returnN ≠ 256 := by omega
  simp only [plan,inRange a _ p r,chain,lowerFrame]
  by_cases short : xs.length < a.takeN
  · simp [short,charges,expand]
  have size : (top xs a.takeN ++ [7]).length = a.takeN+1 := by
    simp [top]; omega
  have prefixLen : (below xs a.takeN).length = xs.length-a.takeN := (cutDepth ..).1
  by_cases late : a.takeN+1 < a.returnN
  · simp [short,finish,size,late,charges,expand,startCost,returns,jumps,capture,count,ht,hr]
  have rendered := returnOrder xs 0 a.takeN a.returnN (by simp [capture]; omega)
  simp only [resumeStack,frameCode,available,capture] at rendered
  simp [short,finish,size,late,charges,startCost,returns,jumps,capture,count,ht,hr,prefixLen] at *
  exact rendered

theorem measuredAgreement (a : Step) (xs : Stack) (p : a.takeN ≤ 15) (r : a.returnN ≤ 15)
    (g : Nat) :
    measure g (chain [a] xs) =
      let out := run g 0 a.takeN a.returnN 1 xs.length
      (out.1,out.2.1,expand xs out.2.2) := by
  rw [rawAgreement _ _ p r]
  simp only [measure,sameMeter,run]
  split <;> rfl

theorem childSucceeded (a : Step) (xs : Stack) (as : List Step)
    (ok : (chain (a::as) xs).1 = 0) :
    a.takeN ≤ xs.length ∧ (chain as (top xs a.takeN)).1 = 0 ∧
    a.returnN ≤ (chain as (top xs a.takeN)).2.2.length := by
  rw [chain,lowerFrame] at ok
  split at ok
  · contradiction
  · simp only [finish] at ok
    split at ok
    · contradiction
    · split at ok
      · contradiction
      · omega

theorem collapse (a : Step) (as : List Step) (xs : Stack)
    (ok : (chain (a::as) xs).1 = 0) :
    (chain (a::as) xs).2.2 = below xs a.takeN ++ top (chain as (top xs a.takeN)).2.2 a.returnN ++ [9] := by
  obtain ⟨x,h,y⟩ := childSucceeded _ _ _ ok
  simp [chain,lowerFrame,Nat.not_lt.mpr x,finish,h,Nat.not_lt.mpr y]

theorem upperPrefix (a : Step) (as : List Step) (xs : Stack)
    (ok : (chain (a::as) xs).1 = 0) :
    (chain (a::as) xs).2.2.take (xs.length-a.takeN) = below xs a.takeN := by
  rw [collapse _ _ _ ok,List.append_assoc]
  have h := (cutDepth xs a.takeN).1
  exact (congrArg (fun i => (below xs a.takeN ++
    (top (chain as (top xs a.takeN)).2.2 a.returnN ++ [9])).take i) h.symm).trans List.take_left

def law : List Step → Nat → Option Nat
  | [], n => some (n+1)
  | a::as,n => if n < a.takeN then none else
    (law as a.takeN).bind fun width =>
      if width < a.returnN then none else some (n-a.takeN + a.returnN + 1)

theorem sufficient (a : Step) (as : List Step) (xs : Stack)
    (take : a.takeN ≤ xs.length) (inner : (chain as (top xs a.takeN)).1 = 0)
    (room : a.returnN ≤ (chain as (top xs a.takeN)).2.2.length) :
    (chain (a::as) xs).1 = 0 := by
  simp [chain,lowerFrame,Nat.not_lt.mpr take,finish,inner,Nat.not_lt.mpr room]

theorem lengthLaw (as : List Step) (xs : Stack) (n : Nat) :
    law as xs.length = some n ↔ (chain as xs).1 = 0 ∧ (chain as xs).2.2.length = n := by
  induction as generalizing xs n with
  | nil => simp [law,chain]
  | cons a as ih =>
    rw [law]
    by_cases h : xs.length < a.takeN
    · simp [enterDepth _ _ h,h]
    rw [ite_eq_right h]
    have len : (top xs a.takeN).length = a.takeN := by simp [top]; omega
    have inductionStep := ih (top xs a.takeN)
    rw [len] at inductionStep
    constructor
    · cases e : law as a.takeN with
      | none => simp
      | some k =>
        obtain ⟨ok,hk⟩ := (inductionStep k).mp e
        simp only [Option.bind_some]
        split
        · simp
        · intro en
          have success := sufficient a as xs (by omega) ok (by omega)
          exact ⟨success,(resultWidth _ _ _ success).trans (Option.some.inj en)⟩
    · rintro ⟨ok,eq⟩
      obtain ⟨_,sub,room⟩ := childSucceeded _ _ _ ok
      rw [(inductionStep _).mpr ⟨sub,rfl⟩,Option.bind_some,ite_eq_right (by omega)]
      exact congrArg some ((resultWidth _ _ _ ok).symm.trans eq)

theorem successLaw (as : List Step) (xs : Stack) :
    (chain as xs).1 = 0 ↔ (law as xs.length).isSome := by
  rw [Option.isSome_iff_exists]
  simp [lengthLaw]

theorem errorForm (as : List Step) (xs : Stack) :
    (chain as xs).1 ≠ 0 → (chain as xs).1 = 2 ∧ (chain as xs).2.2 = [0] := by
  induction as generalizing xs with
  | nil => simp [chain]
  | cons a as ih =>
    by_cases h : xs.length < a.takeN
    · simp [enterDepth _ _ h]
    by_cases sub : (chain as (top xs a.takeN)).1 = 0
    · simp only [chain,lowerFrame,ite_eq_right h,finish,sub]
      simp
      split <;> simp
    · rw [firstError _ _ _ (by omega) sub]
      exact fun _ => ih _ sub

theorem measuredBudget (g : Nat) (result : Plan) :
    (measure g result).1 = 14 ↔
    result.2.1.sum > g ∨ result.1 = 14 := by
  have ok := covers result.2.1 g 0
  simp only [measure,sameMeter]
  split <;> simp <;> omega

theorem depleted (as : List Step) (xs : Stack) (g : Nat) :
    (measure g (chain as xs)).1 = 14 ↔ g < (chain as xs).2.1.sum := by
  rw [measuredBudget]
  have h := errorForm as xs
  omega

theorem earlyCharge (as : List Step) (xs : Stack) (g : Nat) (p q : List Nat) (cost : Nat)
    (splitAt : (chain as xs).2.1 = p ++ cost::q) (ok : p.sum ≤ g) (low : g < p.sum+cost) :
    measure g (chain as xs) = (14,p.sum+cost,[p.sum+cost]) := by
  simp [measure,sameMeter,splitAt,spliceBill p _ g 0 (by simpa),Builder.spend,low]

theorem successFee (a : Step) (as : List Step) (xs : Stack)
    (ok : (chain (a::as) xs).1 = 0) :
    let inner := chain as (top xs a.takeN)
    (chain (a::as) xs).2.1.sum = 67 + entry 0 a.takeN xs.length +
      inner.2.1.sum + restore (xs.length-a.takeN) inner.2.2.length a.returnN := by
  obtain ⟨x,h,y⟩ := childSucceeded _ _ _ ok
  simp [chain,lowerFrame,Nat.not_lt.mpr x,finish,h,Nat.not_lt.mpr y,
    (cutDepth xs a.takeN).1,startCost]
  omega

theorem minimumFee (as : List Step) (xs : Stack) (ok : (chain as xs).1 = 0) :
    67*as.length + 23 ≤ (chain as xs).2.1.sum := by
  induction as generalizing xs with
  | nil => simp [chain]
  | cons a as ih =>
    rw [successFee _ _ _ ok,List.length_cons]
    have prev := ih _ (childSucceeded _ _ _ ok).2.1
    omega

def tiny (a : Step) := a.takeN ≤ 15 ∧ a.returnN ≤ 15

theorem nestedFee (as : List Step) (xs : Stack) (ok : (chain as xs).1 = 0)
    (small : xs.length ≤ 15) (compact : ∀ a ∈ as, tiny a) :
    (chain as xs).2.1.sum = 67*as.length + 23 := by
  induction as generalizing xs with
  | nil => simp [chain]
  | cons a as ih =>
    obtain ⟨p,r⟩ := compact a (by simp)
    obtain ⟨x,h,_⟩ := childSucceeded _ _ _ ok
    have fee := ih _ h (by rw [(cutDepth ..).2]; omega) (fun e he => compact e (by simp [he]))
    have zero : restore (xs.length-a.takeN) (chain as (top xs a.takeN)).2.2.length a.returnN = 0 := by
      unfold restore; split <;> omega
    rw [successFee _ _ _ ok,List.length_cons,freeSplit _ _ _ (by omega),zero]
    omega

theorem totalFee (a : Step) (as : List Step) (xs : Stack)
    (ok : (chain (a::as) xs).1 = 0) (compact : ∀ e ∈ a::as, tiny e) :
    (chain (a::as) xs).2.1.sum =
      67*(as.length+1) + 23 + restore (xs.length-a.takeN)
        (chain as (top xs a.takeN)).2.2.length a.returnN := by
  have p := (compact a (by simp)).1
  have inner := nestedFee as (top xs a.takeN) (childSucceeded _ _ _ ok).2.1
    (by rw [(cutDepth ..).2]; omega) (fun e he => compact e (by simp [he]))
  rw [successFee _ _ _ ok,freeSplit _ _ _ (by omega),inner]
  omega

theorem chargedLaw (as : List Step) (xs : Stack) (n g : Nat) :
    (measure g (chain as xs)).1 = 0 ∧ (measure g (chain as xs)).2.2.length = n ↔
    law as xs.length = some n ∧ (chain as xs).2.1.sum ≤ g := by
  have h := covers (chain as xs).2.1 g 0
  rw [lengthLaw]
  simp only [measure,sameMeter]
  split <;> simp_all <;> omega

end Machine.ArgFlow

namespace Machine.ClosureFlow

-- Repeated SETCONTARGS, with the demand left open until the last
-- instruction. The prior captures remain first in the bound stack.
open ArgFlow (Stack top below Plan)

structure Binding where
  free : Stack
  saved : Stack

def extend (s : Binding) (n : Nat) : Binding :=
  ⟨below s.free n, s.saved ++ top s.free n⟩

def copyPrice (s : Binding) (n : Nat) :=
  if n = 0 then 0 else spill (s.saved.length+n)

def left (s : Binding) (ns : List Nat) := ns.foldl extend s

theorem noCapture (s : Binding) : extend s 0 = s := by
  simp [extend,below,top]

theorem savedDepth (s : Binding) (n : Nat) (ok : n ≤ s.free.length) :
    (extend s n).saved.length = s.saved.length+n := by simp [extend,top]; omega

theorem freeDepth (s : Binding) (ns : List Nat) :
    (left s ns).free.length = s.free.length - ns.sum := by
  induction ns generalizing s with
  | nil => simp [left]
  | cons n ns ih =>
    change (left (extend s n) ns).free.length = _
    rw [ih]
    simp [extend,below]
    omega

theorem conserved (s : Binding) (ns : List Nat) :
    (left s ns).saved.length + (left s ns).free.length = s.saved.length+s.free.length := by
  induction ns generalizing s with
  | nil => rfl
  | cons n ns ih =>
    change (left (extend s n) ns).saved.length + (left (extend s n) ns).free.length = _
    rw [ih]
    simp [extend,top,below]
    omega

theorem accumulated (s : Binding) (ns : List Nat) (ok : ns.sum ≤ s.free.length) :
    (left s ns).saved.length = s.saved.length + ns.sum := by
  have h := conserved s ns
  rw [freeDepth] at h
  omega

theorem leftAppend (s : Binding) (a b : List Nat) :
    left s (a++b) = left (left s a) b := by simp [left]

theorem freePrefix (s : Binding) (ns : List Nat) :
    (left s ns).free = below s.free ns.sum := by
  induction ns generalizing s with
  | nil => simp [left,below]
  | cons n ns ih =>
    change (left (extend s n) ns).free = _
    rw [ih]
    simp only [extend,below,List.length_take,List.take_take,List.sum_cons]
    congr 1
    omega

theorem retainPrior (s : Binding) (ns : List Nat) :
    (left s ns).saved.take s.saved.length = s.saved := by
  induction ns generalizing s with
  | nil => simp [left]
  | cons n ns ih =>
    change (left (extend s n) ns).saved.take s.saved.length = _
    have h := congrArg (List.take s.saved.length) (ih (extend s n))
    simpa [extend,List.take_take] using h

theorem appendGroup (s : Binding) (ns : List Nat) (n : Nat) :
    (left s (ns++[n])).saved =
      (left s ns).saved ++ top (below s.free ns.sum) n := by
  rw [leftAppend,← freePrefix s ns]
  rfl

theorem noLoss (s : Binding) (ns : List Nat) :
    ((left s ns).free ++ (left s ns).saved).Perm (s.free ++ s.saved) := by
  induction ns generalizing s with
  | nil => exact List.Perm.refl _
  | cons n ns ih =>
    apply (ih (extend s n)).trans
    simp only [extend]
    have moved := (List.perm_append_comm (l₁ := s.saved) (l₂ := top s.free n)).append_left (below s.free n)
    rw [← List.append_assoc _ (top s.free n) s.saved,ArgFlow.disjoint] at moved
    exact moved

def needMore (r : Nat) (s : Binding) := if r = 256 then s.free.length else r
def jumpFee (s : Binding) (x : Nat) :=
  if s.saved.isEmpty && x == s.free.length then 0 else spill (s.saved.length + x)

def terminal (r : Nat) (s : Binding) : Plan :=
  let extra := needMore r s
  if s.free.length < extra then (2,[18,50],[0])
  else (0,[18,jumpFee s extra,18,5],s.saved ++ top s.free extra ++ [7])

def prepend (charges : List Nat) (out : Plan) : Plan :=
  (out.1,charges++out.2.1,out.2.2)

def binds : List Nat → Nat → Binding → Plan
  | [],r,s => terminal r s
  | n::ns,r,s =>
    if s.free.length < n then (2,[26,50],[0])
    else prepend [26,copyPrice s n] (binds ns r (extend s n))

def program (ns : List Nat) (r : Nat) (xs : Stack) :=
  prepend [18] (binds ns r ⟨xs,[]⟩)

theorem movedPrice (s : Binding) (n : Nat) (ok : n ≤ s.free.length) (pos : n ≠ 0) :
    copyPrice s n = spill (extend s n).saved.length := by simp [copyPrice,pos,savedDepth _ _ ok]

theorem zeroPrice (s : Binding) : copyPrice s 0 = 0 := by simp [copyPrice]

theorem preservesBound (xs : Stack) (a b : Nat) :
    (extend ⟨xs,[]⟩ a).saved ++ top (extend ⟨xs,[]⟩ a).free b = bound xs a b := by
  simp [extend,bound,top,below]

theorem extraGuard (r : Nat) (s : Binding) :
    (terminal r s).1 = 0 ↔ r = 256 ∨ r ≤ s.free.length := by
  by_cases h : r = 256
  · simp [terminal,needMore,h]
  simp only [terminal,needMore,h,ite_false]
  repeat' first | split | solve | simp <;> omega

theorem admits (ns : List Nat) (r : Nat) (s : Binding) :
    (binds ns r s).1 = 0 ↔ ns.sum ≤ s.free.length ∧
      (r = 256 ∨ ns.sum+r ≤ s.free.length) := by
  induction ns generalizing s with
  | nil => simp [binds,extraGuard]
  | cons n ns ih =>
    rw [binds,List.sum_cons]
    split
    · simp; omega
    · simp only [prepend,ih,extend,below,List.length_take]
      omega

def bindingPrices : List Nat → Binding → List Nat
  | [], _ => []
  | a::as,s => 26 :: copyPrice s a :: bindingPrices as (extend s a)

theorem priced (ns : List Nat) (r : Nat) (s : Binding) (fits : ns.sum ≤ s.free.length) :
    binds ns r s = prepend (bindingPrices ns s) (terminal r (left s ns)) := by
  induction ns generalizing s with
  | nil => simp [binds,prepend,bindingPrices,left]
  | cons a as ih =>
    simp only [List.sum_cons] at fits
    have next : as.sum ≤ (extend s a).free.length := by
      simp [extend,below]; omega
    simp [binds,Nat.not_lt.mpr (show a ≤ s.free.length by omega),ih _ next,
      prepend,bindingPrices,left]

theorem glue (xs ys : List Nat) (s : Binding) :
    bindingPrices (xs++ys) s = bindingPrices xs s ++ bindingPrices ys (left s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih => simp [bindingPrices,ih,left]

theorem splitPrices (xs ys : List Nat) (r : Nat) (s : Binding)
    (fits : xs.sum ≤ s.free.length) :
    binds (xs++ys) r s = prepend (bindingPrices xs s) (binds ys r (left s xs)) := by
  induction xs generalizing s with
  | nil => simp [prepend,bindingPrices,left]
  | cons a as ih =>
    simp only [List.sum_cons] at fits
    have next : as.sum ≤ (extend s a).free.length := by
      simp [extend,below]; omega
    simp [binds,Nat.not_lt.mpr (show a ≤ s.free.length by omega),ih _ next,
      prepend,bindingPrices,left]

theorem firstShort (xs ys : List Nat) (r n : Nat) (s : Binding) (fits : xs.sum ≤ s.free.length)
    (over : s.free.length < xs.sum+n) :
    binds (xs++n::ys) r s = (2,bindingPrices xs s ++ [26,50],[0]) := by
  rw [splitPrices _ _ _ _ fits]
  have low : (left s xs).free.length < n := by rw [freeDepth]; omega
  simp [binds,low,prepend]

theorem lastShort (xs : List Nat) (r : Nat) (s : Binding) (fits : xs.sum ≤ s.free.length)
    (over : s.free.length < xs.sum+r) (exactCount : r ≠ 256) :
    binds xs r s = (2,bindingPrices xs s ++ [18,50],[0]) := by
  rw [priced _ _ _ fits]
  have low : (left s xs).free.length < r := by rw [freeDepth]; omega
  simp [terminal,prepend,needMore,exactCount,low]

theorem output (xs : List Nat) (r : Nat) (s : Binding) (ok : (binds xs r s).1 = 0) :
    (binds xs r s).2.2 = (left s xs).saved ++
      top (left s xs).free (needMore r (left s xs)) ++ [7] := by
  have fits := ((admits ..).mp ok).1
  rw [priced _ _ _ fits] at ok ⊢
  simp only [prepend,terminal] at ok ⊢
  split <;> simp_all

theorem whole (xs : List Nat) (s : Binding) (fits : xs.sum ≤ s.free.length) :
    (binds xs 256 s).2.2.Perm (s.free ++ s.saved ++ [7]) := by
  have ok := (admits xs 256 s).mpr ⟨fits,Or.inl rfl⟩
  rw [output _ _ _ ok]
  simp only [needMore,ite_true,ArgFlow.wholeTop _ _ (Nat.le_refl _)]
  exact (List.perm_append_comm.trans (noLoss s xs)).append_right _

theorem copyUnbound (xs : Stack) (p : Nat) : copyPrice ⟨xs,[]⟩ p = spill p := by
  unfold copyPrice
  split <;> simp_all [spill]

theorem freshJump (xs : Stack) (p x : Nat) (ok : p ≤ xs.length) :
    jumpFee (extend ⟨xs,[]⟩ p) x = if p = 0 ∧ x = xs.length then 0 else spill (p+x) := by
  have w := savedDepth ⟨xs,[]⟩ p ok
  have h : (extend ⟨xs,[]⟩ p).saved.isEmpty = true ↔ p = 0 := by
    rw [List.isEmpty_iff,← List.length_eq_zero_iff,w]
    simp
  have v := (ArgFlow.cutDepth xs p).1
  simp only [jumpFee,Bool.and_eq_true,h,beq_iff_eq,w,List.length_nil,Nat.zero_add]
  by_cases eq : p = 0 <;> simp [eq,extend,below]

theorem sameDemand (xs : Stack) (p r : Nat) :
    needMore r (extend ⟨xs,[]⟩ p) = need p r 0 xs.length := by
  simp [needMore,need,extend,below]

theorem freshEntry (n p r : Nat) (hp : p ≤ 255) (hr : r ≤ 256) :
    entry 0 p r 0 n = if n < p then 2 else 0 := by
  rw [entry, (operandOK r 256 (by decide)).mpr hr, (operandOK p 255 (by decide)).mpr hp]
  simp [show p ≠ 259 by omega]

theorem immediate (n p r : Nat) (hp : p ≤ 15) (hr : r ≤ 256) (hn : n ≤ 255) :
    program [p] r (CatchFlow.stack n) = execute 0 p r 0 n := by
  let xs := CatchFlow.stack n
  have len : xs.length = n := by simp [xs,CatchFlow.stack]
  change program [p] r xs = _
  rw [execute,freshEntry _ _ _ (by omega) hr]
  have pre : setup 0 p r 0 n = [18,26] := by
    change List.replicate (n-255) 34 ++ [18] ++ [] ++ [26] = _
    have eq (x : Nat) (zero : x = 0) : List.replicate x (34 : Nat) ++ [18] ++ [] ++ [26] = [18,26] := by subst x; rfl
    exact eq (n-255) (Nat.sub_eq_zero_of_le hn)
  rw [pre]
  by_cases low : n < p
  · simp [program,binds,len,low,prepend]
  have paid : p ≤ xs.length := by omega
  have extra := sameDemand xs p r
  rw [len] at extra
  have rem : (extend ⟨xs,[]⟩ p).free.length = n-p := by rw [← len]; exact (ArgFlow.cutDepth ..).1
  simp [program,binds,len,low,prepend,terminal,copyUnbound,rem,extra,returning,
    freshJump _ _ _ paid,preservesBound]
  split <;> rfl

theorem immediateRun (n p r g : Nat) (hp : p ≤ 15) (hr : r ≤ 256) (hn : n ≤ 255) :
    ArgFlow.measure g (program [p] r (CatchFlow.stack n)) = run 0 p r 0 n g := by
  rw [immediate _ _ _ hp hr hn]
  rfl

theorem monotonePrice (s : Binding) (ns : List Nat) (m : Nat) :
    copyPrice s m ≤ copyPrice (left s ns) m := by
  have h := freeDepth s ns
  have k := conserved s ns
  unfold copyPrice spill
  split <;> omega

theorem lastCopy (s : Binding) (ns : List Nat) (n : Nat) (ok : ns.sum ≤ s.free.length)
    (pos : n ≠ 0) :
    (bindingPrices (ns++[n]) s).sum =
      (bindingPrices ns s).sum + 26 + (s.saved.length+ns.sum+n-32) := by
  simp [glue,bindingPrices,copyPrice,pos,accumulated _ _ ok,spill]
  omega

theorem cheapBinds (s : Binding) (ns : List Nat) (small : s.saved.length + ns.sum ≤ 32) :
    (bindingPrices ns s).sum = 26 * ns.length := by
  induction ns generalizing s with
  | nil => rfl
  | cons n ns ih =>
    rw [List.sum_cons] at small
    have h : copyPrice s n = 0 := by unfold copyPrice spill; split <;> omega
    have b : (extend s n).saved.length + ns.sum ≤ 32 := by simp [extend,top]; omega
    simp [bindingPrices,h,ih _ b]; omega

theorem smallPrices (ns : List Nat) (xs : Stack) (r : Nat) (small : xs.length ≤ 32)
    (ok : (program ns r xs).1 = 0) :
    (program ns r xs).2.1.sum = 59 + 26 * ns.length := by
  let s : Binding := ⟨xs,[]⟩
  change (binds ns r s).1 = 0 at ok
  have facts := (admits ..).mp ok
  have width : s.saved.length + s.free.length ≤ 32 := by simpa [s]
  have ready : needMore r (left s ns) ≤ (left s ns).free.length := by
    unfold needMore;rw [freeDepth];split <;> omega
  have free : jumpFee (left s ns) (needMore r (left s ns)) = 0 := by
    have keep := conserved s ns
    unfold jumpFee spill; split <;> omega
  change (prepend [18] (binds ns r s)).2.1.sum = _
  simp [priced _ _ _ facts.1,prepend,terminal,Nat.not_lt.mpr ready,free,
    cheapBinds s ns (by omega)]
  omega

theorem noCopies (ns : List Nat) (s : Binding) (zero : ∀ x ∈ ns, x = 0) : left s ns = s := by
  induction ns generalizing s with
  | nil => rfl
  | cons n ns ih =>
    change left (extend s n) ns = _
    rw [zero n (by simp),noCapture]
    exact ih _ (fun e he => zero e (by simp [he]))

end Machine.ClosureFlow

#print axioms Machine.ArgFlow.disjoint
#print axioms Machine.ArgFlow.wholeTop
#print axioms Machine.ArgFlow.cutDepth
#print axioms Machine.ArgFlow.keepTop
#print axioms Machine.ArgFlow.lastMarker
#print axioms Machine.ArgFlow.renderedWidth
#print axioms Machine.ArgFlow.renderedPrefix
#print axioms Machine.ArgFlow.returnOrder
#print axioms Machine.ArgFlow.noOverlap
#print axioms Machine.ArgFlow.availableCount
#print axioms Machine.ArgFlow.decodeDepth
#print axioms Machine.ArgFlow.successfulCall
#print axioms Machine.ArgFlow.lateReject
#print axioms Machine.ArgFlow.directOrder
#print axioms Machine.ArgFlow.returnOnly
#print axioms Machine.ArgFlow.jumpOnly
#print axioms Machine.ArgFlow.earlyAbort
#print axioms Machine.ArgFlow.exitCounts
#print axioms Machine.ArgFlow.fundedResult
#print axioms Machine.ArgFlow.spliceBill
#print axioms Machine.ArgFlow.firstMissing
#print axioms Machine.ArgFlow.covers
#print axioms Machine.ArgFlow.budgetExact
#print axioms Machine.ArgFlow.savedStack
#print axioms Machine.ArgFlow.inRange
#print axioms Machine.ArgFlow.enterDepth
#print axioms Machine.ArgFlow.firstError
#print axioms Machine.ArgFlow.resultWidth
#print axioms Machine.ArgFlow.sameMeter
#print axioms Machine.ArgFlow.rawAgreement
#print axioms Machine.ArgFlow.measuredAgreement
#print axioms Machine.ArgFlow.childSucceeded
#print axioms Machine.ArgFlow.collapse
#print axioms Machine.ArgFlow.upperPrefix
#print axioms Machine.ArgFlow.sufficient
#print axioms Machine.ArgFlow.lengthLaw
#print axioms Machine.ArgFlow.successLaw
#print axioms Machine.ArgFlow.errorForm
#print axioms Machine.ArgFlow.measuredBudget
#print axioms Machine.ArgFlow.depleted
#print axioms Machine.ArgFlow.earlyCharge
#print axioms Machine.ArgFlow.successFee
#print axioms Machine.ArgFlow.minimumFee
#print axioms Machine.ArgFlow.nestedFee
#print axioms Machine.ArgFlow.totalFee
#print axioms Machine.ArgFlow.chargedLaw
#print axioms Machine.ClosureFlow.noCapture
#print axioms Machine.ClosureFlow.savedDepth
#print axioms Machine.ClosureFlow.freeDepth
#print axioms Machine.ClosureFlow.conserved
#print axioms Machine.ClosureFlow.accumulated
#print axioms Machine.ClosureFlow.leftAppend
#print axioms Machine.ClosureFlow.freePrefix
#print axioms Machine.ClosureFlow.retainPrior
#print axioms Machine.ClosureFlow.appendGroup
#print axioms Machine.ClosureFlow.noLoss
#print axioms Machine.ClosureFlow.movedPrice
#print axioms Machine.ClosureFlow.zeroPrice
#print axioms Machine.ClosureFlow.preservesBound
#print axioms Machine.ClosureFlow.extraGuard
#print axioms Machine.ClosureFlow.admits
#print axioms Machine.ClosureFlow.priced
#print axioms Machine.ClosureFlow.glue
#print axioms Machine.ClosureFlow.splitPrices
#print axioms Machine.ClosureFlow.firstShort
#print axioms Machine.ClosureFlow.lastShort
#print axioms Machine.ClosureFlow.output
#print axioms Machine.ClosureFlow.whole
#print axioms Machine.ClosureFlow.copyUnbound
#print axioms Machine.ClosureFlow.freshJump
#print axioms Machine.ClosureFlow.sameDemand
#print axioms Machine.ClosureFlow.freshEntry
#print axioms Machine.ClosureFlow.immediate
#print axioms Machine.ClosureFlow.immediateRun
#print axioms Machine.ClosureFlow.monotonePrice
#print axioms Machine.ClosureFlow.lastCopy
#print axioms Machine.ClosureFlow.cheapBinds
#print axioms Machine.ClosureFlow.smallPrices
#print axioms Machine.ClosureFlow.noCopies

namespace Machine.RefFlow

-- Keys identify ordinary cells by an externally supplied representation.
-- The ordered list below is a membership cache, with no overwrite cost.
abbrev Cache := List Nat

def touch (cache : Cache) (key : Nat) := if key ∈ cache then cache else key::cache
def tariff (cache : Cache) (key : Nat) := if key ∈ cache then 25 else 100
def collect (cache : Cache) (keys : List Nat) := keys.foldl touch cache
def loads : Cache → List Nat → List Nat
  | _, [] => []
  | cache, x::xs => tariff cache x :: loads (touch cache x) xs

theorem moved (cache : Cache) (k : Nat) (xs : List Nat) :
    collect cache (k::xs) = collect (touch cache k) xs := by rfl

theorem touched (cache : Cache) (k i : Nat) :
    i ∈ touch cache k ↔ i = k ∨ i ∈ cache := by
  unfold touch; split
  · constructor
    · exact Or.inr
    · rintro (rfl|h) <;> assumption
  · simp

theorem allVisited (cache : Cache) (xs : List Nat) (i : Nat) :
    i ∈ collect cache xs ↔ i ∈ xs ∨ i ∈ cache := by
  induction xs generalizing cache with
  | nil => simp [collect]
  | cons k xs ih =>
    rw [moved,ih,touched,List.mem_cons]
    simp [or_assoc,or_left_comm]

theorem once (cache : Cache) (xs : List Nat) (unique : cache.Nodup) :
    (collect cache xs).Nodup := by
  induction xs generalizing cache with
  | nil => exact unique
  | cons k xs ih =>
    rw [moved]
    apply ih
    unfold touch; split <;> simp_all

theorem collectAppend (cache : Cache) (xs ys : List Nat) :
    collect cache (xs++ys) = collect (collect cache xs) ys := by simp [collect]

theorem loadAppend (cache : Cache) (xs ys : List Nat) :
    loads cache (xs++ys) = loads cache xs ++ loads (collect cache xs) ys := by
  induction xs generalizing cache with
  | nil => rfl
  | cons x xs ih => simp [loads,moved,ih]

theorem costStep (cache : Cache) (x : Nat) :
    tariff cache x + 75*cache.length = 25 + 75*(touch cache x).length := by
  by_cases h : x ∈ cache <;> simp [tariff,touch,h] <;> omega

theorem accounting (cache : Cache) (xs : List Nat) :
    (loads cache xs).sum + 75*cache.length = 25*xs.length + 75*(collect cache xs).length := by
  induction xs generalizing cache with
  | nil => simp [collect,loads]
  | cons x xs ih =>
    have step := costStep cache x
    have next := ih (touch cache x)
    rw [moved,loads,List.sum_cons,List.length_cons]
    omega

theorem known (cache : Cache) (xs : List Nat) (seen : ∀ x ∈ xs, x ∈ cache) :
    collect cache xs = cache ∧ loads cache xs = List.replicate xs.length 25 := by
  induction xs with
  | nil => simp [collect,loads]
  | cons x xs ih =>
    have h := seen x (by simp)
    obtain ⟨a,b⟩ := ih (fun i hi => seen i (by simp [hi]))
    simp [moved,loads,tariff,touch,h,a,b,List.replicate_succ]

theorem replayCosts (cache : Cache) (xs : List Nat) :
    loads cache (xs++xs) = loads cache xs ++ List.replicate xs.length 25 := by
  rw [loadAppend,(known _ _ (fun i h => (allVisited ..).mpr (Or.inl h))).2]

theorem orderInvariant (cache : Cache) (unique : cache.Nodup) (xs ys : List Nat)
    (perm : xs.Perm ys) : (loads cache xs).sum = (loads cache ys).sum := by
  have p : (collect cache xs).Perm (collect cache ys) := by
    apply (List.perm_ext_iff_of_nodup (once _ _ unique) (once _ _ unique)).mpr
    intro x
    rw [allVisited,allVisited,perm.mem_iff]
  have a := accounting cache xs
  have b := accounting cache ys
  rw [perm.length_eq,p.length_eq] at a
  omega

-- The route builder selects a key without loading skipped child cells.
-- A trace carries the instructions in the order that actually execute.
inductive Op where
  | pay (n : Nat)
  | load (k : Nat)
  | push (m : Nat)
  deriving DecidableEq, Repr

def keys (xs : List Op) := xs.filterMap fun op =>
  match op with | .load k => some k | _ => none

def emit (xs : List Op) := xs.filterMap fun op =>
  match op with | .push m => some m | _ => none

def fixed (xs : List Op) := (xs.map fun op =>
  match op with | .pay n => n | .push _ => 18 | _ => 0).sum

def schedule : Cache → List Op → List Nat
  | _, [] => []
  | cache,.pay n::xs => n::schedule cache xs
  | cache,.push _::xs => 18::schedule cache xs
  | cache,.load key::xs => tariff cache key::schedule (touch cache key) xs

theorem keyAppend (xs ys : List Op) : keys (xs++ys) = keys xs ++ keys ys :=
  List.filterMap_append

theorem emitAppend (xs ys : List Op) : emit (xs++ys) = emit xs ++ emit ys :=
  List.filterMap_append

theorem fixedAppend (xs ys : List Op) : fixed (xs++ys) = fixed xs + fixed ys := by
  simp [fixed]

theorem scheduleAppend (cache : Cache) (xs ys : List Op) :
    schedule cache (xs++ys) = schedule cache xs ++ schedule (collect cache (keys xs)) ys := by
  induction xs generalizing cache with
  | nil => rfl
  | cons op xs ih => cases op <;> simp [schedule,ih,keys,moved]

theorem separate (cache : Cache) (xs : List Op) :
    (schedule cache xs).sum = fixed xs + (loads cache (keys xs)).sum := by
  induction xs generalizing cache with
  | nil => rfl
  | cons op xs ih =>
    cases op <;> simp [schedule,ih,keys,fixed,loads] <;> omega

theorem totalCost (cache : Cache) (xs : List Op) :
    (schedule cache xs).sum + 75*cache.length =
      fixed xs + 25*(keys xs).length + 75*(collect cache (keys xs)).length := by
  rw [separate]
  have h := accounting cache (keys xs)
  omega

theorem repeats (cache : Cache) (xs : List Op) :
    (schedule cache (xs++xs)).sum =
      (schedule cache xs).sum + fixed xs + 25*(keys xs).length := by
  rw [separate,keyAppend,replayCosts,List.sum_append,fixedAppend,separate]
  have fee (n : Nat) : (List.replicate n 25).sum = 25*n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.sum_cons,ih]; omega
  rw [fee]
  omega

def play (g : Nat) (cache : Cache) (xs : List Op) (stack : List Nat) : Nat × Nat × List Nat :=
  let price := Builder.spend g 0 (schedule cache xs)
  if g < price then (14,price,[price]) else (0,price,stack++emit xs)

theorem succeeds (g : Nat) (cache : Cache) (xs : List Op) (stack : List Nat) :
    (play g cache xs stack).1 = 0 ↔ (schedule cache xs).sum ≤ g := by
  have ok := ArgFlow.covers (schedule cache xs) g 0
  simp only [play]
  split <;> simp <;> omega

theorem fundedTrace (g : Nat) (cache : Cache) (xs : List Op) (stack : List Nat)
    (ok : (schedule cache xs).sum ≤ g) :
    play g cache xs stack = (0,(schedule cache xs).sum,stack++emit xs) := by
  have h := Builder.spendCovered g 0 (schedule cache xs) (by simpa)
  simp [play,h,Nat.not_lt.mpr ok]

theorem interrupted (g : Nat) (cache : Cache) (xs ys : List Op) (stack : List Nat)
    (key : Nat) (ok : (schedule cache xs).sum ≤ g)
    (low : g < (schedule cache xs).sum + tariff (collect cache (keys xs)) key) :
    let n := (schedule cache xs).sum + tariff (collect cache (keys xs)) key
    play g cache (xs ++ .load key::ys) stack = (14,n,[n]) := by
  simp [play,scheduleAppend,ArgFlow.spliceBill _ _ g 0 (by simpa),schedule,Builder.spend,low]


-- Straight-line return sites. Each selected ordinary child pushes one
-- marker and returns. A skipped reference still advances the cursor.
inductive Site where
  | call (k : Nat)
  | test (positive value : Bool) (k : Nat)
  | either (value : Bool) (a b : Nat)
  deriving DecidableEq, Repr

inductive Tail where
  | resume
  | jump (k : Nat)
  | implicitRef (k : Nat)
  deriving DecidableEq, Repr

def childCode (key : Nat) : List Op := [.load key,.push (6+key),.pay 5]

def refs : Site → List Nat
  | .call k | .test _ _ k => [k]
  | .either _ a b => [a,b]

def choose : Site → Option Nat
  | .call k => some k
  | .test positive value k => if positive = value then some k else none
  | .either value a b => some (if value then a else b)

def beginSite : Site → List Op
  | .call _ => [.pay 26]
  | _ => [.pay 18,.pay 26]

def executeSite (s : Site) : List Op :=
  beginSite s ++ ((choose s).toList.flatMap childCode)

def finish : Tail → List Op
  | .resume => [.push 9,.pay 5]
  | .jump k => .pay 26 :: childCode k
  | .implicitRef k => .pay 10 :: childCode k

def sequence (xs : List Site) (t : Tail) := xs.flatMap executeSite ++ finish t

theorem consumed (s : Site) :
    (refs s).length = (match s with | .either .. => 2 | _ => 1) := by cases s <;> rfl

theorem selected (s : Site) (k : Nat) (ok : choose s = some k) : k ∈ refs s := by
  cases s with
  | call => simp_all [refs,choose]
  | test p v x =>
    unfold choose at ok
    split at ok <;> simp_all [refs]
  | either v a b => cases v <;> simp_all [refs,choose]

theorem loadSelection (s : Site) :
    keys (executeSite s) = (choose s).toList := by
  rw [executeSite,keyAppend]
  cases h : choose s <;> cases s <;> rfl

theorem emitSelection (s : Site) :
    emit (executeSite s) = (choose s).toList.map (6+·) := by
  rw [executeSite,emitAppend]
  cases h : choose s <;> cases s <;> rfl

theorem loadList (xs : List Site) :
    keys (xs.flatMap executeSite) = xs.filterMap choose := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,keyAppend,loadSelection,ih]
    simp [List.filterMap_cons]
    cases choose x <;> rfl

theorem outputList (xs : List Site) :
    emit (xs.flatMap executeSite) = (xs.filterMap choose).map (6+·) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,emitAppend,emitSelection,ih]
    simp [List.filterMap_cons]
    cases choose x <;> rfl

theorem readsOnly (xs : List Site) (k : Nat) (used : k ∈ keys (xs.flatMap executeSite)) :
    k ∈ xs.flatMap refs := by
  rw [loadList,List.mem_filterMap] at used
  obtain ⟨s,h,e⟩ := used
  exact List.mem_flatMap.mpr ⟨s,h,selected _ _ e⟩

theorem terminalJump (xs : List Site) (k : Nat) :
    emit (sequence xs (.jump k)) = (xs.filterMap choose).map (6+·) ++ [6+k] := by
  rw [sequence,emitAppend,outputList]; rfl

theorem terminalImplicit (xs : List Site) (k : Nat) :
    emit (sequence xs (.implicitRef k)) = emit (sequence xs (.jump k)) := by
  rw [sequence,sequence,emitAppend,emitAppend]; rfl

theorem terminalReturn (xs : List Site) :
    emit (sequence xs .resume) = (xs.filterMap choose).map (6+·) ++ [9] := by
  rw [sequence,emitAppend,outputList]; rfl

theorem jumpDifference (cache : Cache) (xs : List Site) (k : Nat) :
    (schedule cache (sequence xs (.jump k))).sum =
    (schedule cache (sequence xs (.implicitRef k))).sum + 16 := by
  rw [sequence,sequence,scheduleAppend,scheduleAppend,List.sum_append,List.sum_append]
  simp only [finish,schedule,List.sum_cons]
  omega

theorem skippedLoad (cache : Cache) (k : Nat) (p b : Bool) (no : p ≠ b) :
    schedule cache (executeSite (.test p b k)) = [18,26] ∧
    collect cache (keys (executeSite (.test p b k))) = cache := by
  simp [executeSite,choose,no,beginSite,schedule,collect,keys]

theorem skippedNext (cache : Cache) (k : Nat) (p b : Bool) (no : p ≠ b) (xs : List Op) :
    schedule cache (executeSite (.test p b k) ++ xs) = [18,26] ++ schedule cache xs := by
  obtain ⟨a,v⟩ := skippedLoad cache k p b no
  rw [scheduleAppend,a,v]

theorem warmTail (cache : Cache) (xs : List Site) (k : Nat)
    (hit : k ∈ xs.filterMap choose ∨ k ∈ cache) :
    schedule cache (sequence xs (.implicitRef k)) =
    schedule cache (xs.flatMap executeSite) ++ [10,25,18,5] := by
  rw [sequence,scheduleAppend,loadList]
  simp [finish,schedule,childCode,tariff,(allVisited ..).mpr hit]

theorem coldTail (cache : Cache) (xs : List Site) (k : Nat)
    (miss : k ∉ xs.filterMap choose ∧ k ∉ cache) :
    schedule cache (sequence xs (.implicitRef k)) =
    schedule cache (xs.flatMap executeSite) ++ [10,100,18,5] := by
  rw [sequence,scheduleAppend,loadList]
  simp [finish,schedule,childCode,tariff,allVisited,miss.1,miss.2]

-- Decode a complete ordinary program from the projected code bytes
-- and reference keys, leaving BOC decoding and key identity external.
def siteBytes : Site → List Nat
  | .call _ => [0xdb,0x3c]
  | .test p b _ => [0x70+b.toNat,0xe3,if p then 0 else 1]
  | .either b _ _ => [0x70+b.toNat,0xe3,15]

def tailBytes : Tail → List Nat
  | .resume => [0x79]
  | .jump _ => [0xdb,0x3d,0x79]
  | .implicitRef _ => []

def tailRefs : Tail → List Nat
  | .resume => []
  | .jump k | .implicitRef k => [k]

def wire (xs : List Site) (t : Tail) := xs.flatMap siteBytes ++ tailBytes t
def cells (xs : List Site) (t : Tail) := xs.flatMap refs ++ tailRefs t

def parseSite : List Nat → List Nat → Option (Site × List Nat × List Nat)
  | 0xdb::0x3c::bs,k::ks => some (.call k,bs,ks)
  | b::0xe3::code::bs,k::ks =>
    if b = 0x70 ∨ b = 0x71 then
      if code = 0 ∨ code = 1 then some (.test (code == 0) (b == 0x71) k,bs,ks)
      else if code = 15 then ks.head?.map fun j => (.either (b == 0x71) k j,bs,ks.tail)
      else none
    else none
  | _,_ => none

def parseTail : List Nat → List Nat → Option Tail
  | [0x79],[] => some .resume
  | [0xdb,0x3d,0x79],[k] => some (.jump k)
  | [],[k] => some (.implicitRef k)
  | _,_ => none

def decode : Nat → List Nat → List Nat → Option (List Site × Tail)
  | 0,bs,ks => (parseTail bs ks).map fun t => ([],t)
  | fuel+1,bs,ks =>
    match parseSite bs ks with
    | none => (parseTail bs ks).map fun t => ([],t)
    | some (s,next,rest) => (decode fuel next rest).map fun p => (s::p.1,p.2)

theorem sitePrefix (s : Site) (bs ks : List Nat) :
    parseSite (siteBytes s ++ bs) (refs s ++ ks) = some (s,bs,ks) := by
  cases s with
  | call => rfl
  | test p b _ => cases p <;> cases b <;> rfl
  | either b _ _ => cases b <;> rfl

theorem tailOnly (t : Tail) (fuel : Nat) :
    decode fuel (tailBytes t) (tailRefs t) = some ([],t) := by
  cases t <;> cases fuel <;> rfl

theorem programRound (xs : List Site) (t : Tail) (fuel : Nat) (room : xs.length ≤ fuel) :
    decode fuel (wire xs t) (cells xs t) = some (xs,t) := by
  induction xs generalizing fuel with
  | nil => exact tailOnly t fuel
  | cons s xs ih =>
    cases fuel with
    | zero => simp at room
    | succ n =>
      simp only [wire,cells,List.flatMap_cons,List.append_assoc]
      rw [decode,sitePrefix]
      have rest := ih n (by simpa using room)
      simp [wire,cells] at rest
      simp [rest]

theorem referenceBound (xs : List Site) : xs.length ≤ (xs.flatMap refs).length := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    rw [List.length_cons,List.flatMap_cons,List.length_append,consumed]
    split <;> omega

theorem actualCapacity (xs : List Site) (t : Tail) (ok : (cells xs t).length ≤ 4) :
    decode 4 (wire xs t) (cells xs t) = some (xs,t) := by
  apply programRound
  have q := referenceBound xs
  rw [cells,List.length_append] at ok; omega

theorem noAliases (xs ys : List Site) (u v : Tail)
    (bytes : wire xs u = wire ys v) (links : cells xs u = cells ys v) :
    xs = ys ∧ u = v := by
  have h := programRound xs u (xs.length+ys.length) (by omega)
  rw [bytes,links,programRound _ _ _ (by omega)] at h
  exact Prod.mk.inj (Option.some.inj h.symm)

theorem missingCandidate (b k : Nat) (bs : List Nat) :
    parseSite (b::0xe3::15::bs) [k] = none := by
  simp [parseSite]

theorem explicitTail (t : Tail) (k : Nat) :
    parseTail (tailBytes t) (tailRefs t ++ [k]) = none := by cases t <;> rfl

theorem missingHead (bs : List Nat) : parseSite bs [] = none := by
  unfold parseSite; split <;> simp_all

theorem truncatedBranch (b : Bool) (k : Nat) :
    parseSite [0x70+b.toNat,0xe3] [k] = none := by cases b <;> rfl

theorem siteBack (bs ks : List Nat) (s : Site) (next rest : List Nat)
    (seen : parseSite bs ks = some (s,next,rest)) :
    bs = siteBytes s ++ next ∧ ks = refs s ++ rest := by
  unfold parseSite at seen
  split at seen
  · cases seen; exact ⟨rfl,rfl⟩
  · split at seen
    · rename_i b op bytes k links choices
      split at seen
      · rename_i pair
        cases seen
        rcases choices with h|h <;> rcases pair with t|t <;> subst_vars <;> exact ⟨rfl,rfl⟩
      · split at seen
        · rename_i tag
          cases links with
          | nil => contradiction
          | cons j links =>
            cases seen
            rcases choices with h|h <;> subst_vars <;> exact ⟨rfl,rfl⟩
        · contradiction
    · contradiction
  · contradiction

theorem tailBack (bs ks : List Nat) (t : Tail) (seen : parseTail bs ks = some t) :
    bs = tailBytes t ∧ ks = tailRefs t := by
  unfold parseTail at seen
  split at seen <;> cases seen <;> exact ⟨rfl,rfl⟩

theorem decodeBack (bs ks : List Nat) (xs : List Site) (t : Tail) (fuel : Nat)
    (seen : decode fuel bs ks = some (xs,t)) :
    bs = wire xs t ∧ ks = cells xs t ∧ xs.length ≤ fuel := by
  induction fuel generalizing bs ks xs with
  | zero =>
    rw [decode] at seen
    cases h : parseTail bs ks <;> rw [h] at seen
    · contradiction
    · cases seen
      exact ⟨(tailBack _ _ _ h).1,(tailBack _ _ _ h).2,Nat.zero_le _⟩
  | succ n ih =>
    rw [decode] at seen
    cases h : parseSite bs ks with
    | none =>
      rw [h] at seen
      cases e : parseTail bs ks <;> rw [e] at seen
      · contradiction
      · cases seen
        exact ⟨(tailBack _ _ _ e).1,(tailBack _ _ _ e).2,Nat.zero_le _⟩
    | some found =>
      obtain ⟨s,a,b⟩ := found
      obtain ⟨one,two⟩ := siteBack _ _ _ _ _ h
      rw [h] at seen
      dsimp only at seen
      cases e : decode n a b with
      | none => simp [e] at seen
      | some part =>
        obtain ⟨ys,u⟩ := part
        rw [e] at seen
        cases seen
        obtain ⟨first,second,width⟩ := ih a b ys e
        simp [one,two,first,second,wire,cells,width]

theorem inverseWire (bs ks : List Nat) (xs : List Site) (t : Tail) (fuel : Nat) :
    decode fuel bs ks = some (xs,t) ↔ bs = wire xs t ∧ ks = cells xs t ∧ xs.length ≤ fuel := by
  refine ⟨decodeBack _ _ _ _ _,?_⟩
  rintro ⟨rfl,rfl,room⟩
  exact programRound _ _ _ room

theorem insufficient (bs ks : List Nat) (xs : List Site) (t : Tail) (fuel : Nat)
    (missing : ks.length < (cells xs t).length) :
    decode fuel bs ks ≠ some (xs,t) := by
  intro h; rw [(decodeBack _ _ _ _ _ h).2.1] at missing; omega

theorem wordCount (xs : List Site) : (xs.flatMap siteBytes).length ≤ 3*xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases a <;> simp only [List.flatMap_cons,List.length_append,siteBytes,List.length_cons,List.length_nil] <;> omega

theorem boundedCode (xs : List Site) (t : Tail) (ok : (cells xs t).length ≤ 4) :
    (wire xs t).length ≤ 14 := by
  have h := referenceBound xs
  have v := wordCount xs
  cases t <;> simp only [cells,wire,tailBytes,tailRefs,List.length_append,List.length_cons,List.length_nil] at ok ⊢ <;> omega

end Machine.RefFlow

namespace Machine.RefFlow

-- The existing single-site model receives the predicate on its stack.
-- Omit the generated PUSHINT that supplies it in the sequence replay.
def branchEnd (b : Bool) := if b then Tail.jump 1 else Tail.resume

def single (k : Nat) (b : Bool) : List Op :=
  match k with
  | 1 => sequence [.call 1] .resume
  | 2 => finish (.jump 1)
  | 5 => (sequence [.test true b 1] .resume).tail
  | 6 => (sequence [.test false b 1] .resume).tail
  | 7 => if b then finish (branchEnd b) else .pay 26 :: finish .resume
  | 8 => if b then .pay 26 :: finish .resume else finish (branchEnd (!b))
  | 11 => (sequence [.either b 1 2] .resume).tail
  | _ => []

def supported (k : Nat) : Prop :=
  k = 1 ∨ k = 2 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 11

theorem shown (k : Nat) (b : Bool) (ok : supported k) :
    emit (single k b) = markers (route k b) := by
  rcases ok with h|h|h|h|h|h|h <;> subst k <;> cases b <;> rfl

theorem oldSchedule (k : Nat) (b : Bool) (ok : supported k) :
    schedule [] (single k b) = 26 :: charge (route k b) := by
  rcases ok with h|h|h|h|h|h|h <;> subst k <;> cases b <;> rfl

def wrap (r : Nat × Nat × List Nat) :=
  if r.1 = 0 then (0,r.2.1,0::0::0::r.2.2) else r

theorem singleResult (g k : Nat) (b : Bool) (ok : supported k) :
    run g k 0 (need k) 0 (if k ≥ 5 then 1 else 0) 0 b.toNat =
      wrap (play g [] (single k b) []) := by
  have valid : fault k (need k) 0 (if k ≥ 5 then 1 else 0) 0 = 0 := by
    rcases ok with h|h|h|h|h|h|h <;> subst k <;> rfl
  have keep : (if k ≥ 5 ∧ k ≤ 11 then (if k ≥ 5 then 1 else 0)-1 else if k ≥ 5 then 1 else 0) = 0 := by
    rcases ok with h|h|h|h|h|h|h <;> subst k <;> rfl
  have plain : view k = [0,0] := by
    rcases ok with h|h|h|h|h|h|h <;> subst k <;> rfl
  have low : ¬ k ≥ 12 := by unfold supported at ok; omega
  have pred : (b.toNat != 0) = b := by cases b <;> rfl
  simp [run,play,valid,low,pred,plain,keep,oldSchedule k b ok,shown k b ok]
  split <;> rfl

def conditional (s : Site) := match s with | .call _ => false | _ => true
def endFee : Tail → Nat
  | .resume => 23
  | .jump _ => 74
  | .implicitRef _ => 58

theorem fixedSite (s : Site) :
    fixed (executeSite s) = 26 + 18*(conditional s).toNat + 23*(choose s).toList.length := by
  cases s with
  | call => rfl
  | test p b _ => cases p <;> cases b <;> rfl
  | either b _ _ => cases b <;> rfl

theorem siteSum (xs : List Site) :
    fixed (xs.flatMap executeSite) =
      26*xs.length + 18*(xs.filter conditional).length + 23*(xs.filterMap choose).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,fixedAppend,fixedSite,ih,List.length_cons,List.filter_cons,List.filterMap_cons]
    cases conditional x <;> cases choose x <;> simp <;> omega

theorem tailSum (t : Tail) : fixed (finish t) + 25*(keys (finish t)).length = endFee t := by
  cases t <;> rfl

theorem finalKeys (xs : List Site) (t : Tail) :
    keys (sequence xs t) = xs.filterMap choose ++ tailRefs t := by
  rw [sequence,keyAppend,loadList]
  cases t <;> rfl

theorem bill (xs : List Site) (t : Tail) (cache : Cache) :
    (schedule cache (sequence xs t)).sum + 75*cache.length =
      26*xs.length + 18*(xs.filter conditional).length + 48*(xs.filterMap choose).length +
      endFee t + 75*(collect cache (xs.filterMap choose ++ tailRefs t)).length := by
  rw [totalCost,finalKeys,sequence,fixedAppend,siteSum,List.length_append]
  have h := tailSum t
  have e : keys (finish t) = tailRefs t := by cases t <;> rfl
  rw [e] at h; omega

theorem everyCall (ks : List Nat) (cache : Cache) :
    (schedule cache (sequence (ks.map Site.call) .resume)).sum + 75*cache.length =
      74*ks.length + 23 + 75*(collect cache ks).length := by
  have eq : (ks.map Site.call).filterMap choose = ks := by
    induction ks with
    | nil => rfl
    | cons k ks ih => rw [List.map_cons,List.filterMap_cons,ih]; rfl
  have no : (ks.map Site.call).filter conditional = [] := by
    clear eq
    induction ks with
    | nil => rfl
    | cons k ks ih => rw [List.map_cons,List.filter_cons,ih]; rfl
  rw [bill,no,eq]
  simp [tailRefs,endFee]
  omega

theorem partitioned (cache : Cache) (unique : cache.Nodup) (xs ys : List Site) (t : Tail)
    (same : xs.Perm ys) :
    (schedule cache (sequence xs t)).sum = (schedule cache (sequence ys t)).sum := by
  have perm : (xs.filterMap choose ++ tailRefs t).Perm (ys.filterMap choose ++ tailRefs t) :=
    (same.filterMap choose).append_right _
  have cost := orderInvariant cache unique _ _ perm
  have eq := (same.filter conditional).length_eq
  have picked := (same.filterMap choose).length_eq
  rw [separate,separate,finalKeys,finalKeys,cost,sequence,sequence,fixedAppend,
    fixedAppend,siteSum,siteSum,eq,picked,same.length_eq]

theorem noneRead (xs : List Site) (cache : Cache) (skip : ∀ s ∈ xs, choose s = none) :
    collect cache (keys (sequence xs .resume)) = cache ∧ emit (sequence xs .resume) = [9] := by
  have h : xs.filterMap choose = [] := by
    induction xs with
    | nil => rfl
    | cons s xs ih =>
      rw [List.filterMap_cons,skip _ (by simp),ih (fun i mem => skip i (by simp [mem]))]
  rw [finalKeys,terminalReturn,h]
  exact ⟨rfl,rfl⟩

theorem twoCalls (cache : Cache) (k : Nat) (cold : k ∉ cache) :
    schedule cache (sequence [.call k,.call k] .resume) = [26,100,18,5,26,25,18,5,18,5] := by
  simp [sequence,executeSite,choose,beginSite,childCode,finish,schedule,tariff,touch,cold]

theorem skippedGas (cache : Cache) (k : Nat) (cold : k ∉ cache) :
    schedule cache (sequence [.test true false k,.call k] .resume) = [18,26,26,100,18,5,18,5] := by
  simp [sequence,executeSite,choose,beginSite,childCode,finish,schedule,tariff,cold]

theorem shortReload (cache : Cache) (k : Nat) (cold : k ∉ cache) (g : Nat)
    (paid : 175 ≤ g) (low : g < 200) :
    play g cache (sequence [.call k,.call k] .resume) [] = (14,200,[200]) := by
  simp only [play,twoCalls _ _ cold,Builder.spend]
  repeat' first | split | rfl | omega

theorem exactReload (cache : Cache) (k : Nat) (cold : k ∉ cache) :
    play 246 cache (sequence [.call k,.call k] .resume) [] = (0,246,[6+k,6+k,9]) := by
  rw [fundedTrace,twoCalls _ _ cold,terminalReturn]
  · rfl
  · rw [twoCalls _ _ cold]; decide

end Machine.RefFlow

#print axioms Machine.RefFlow.moved
#print axioms Machine.RefFlow.touched
#print axioms Machine.RefFlow.allVisited
#print axioms Machine.RefFlow.once
#print axioms Machine.RefFlow.collectAppend
#print axioms Machine.RefFlow.loadAppend
#print axioms Machine.RefFlow.costStep
#print axioms Machine.RefFlow.accounting
#print axioms Machine.RefFlow.known
#print axioms Machine.RefFlow.replayCosts
#print axioms Machine.RefFlow.orderInvariant
#print axioms Machine.RefFlow.keyAppend
#print axioms Machine.RefFlow.emitAppend
#print axioms Machine.RefFlow.fixedAppend
#print axioms Machine.RefFlow.scheduleAppend
#print axioms Machine.RefFlow.separate
#print axioms Machine.RefFlow.totalCost
#print axioms Machine.RefFlow.repeats
#print axioms Machine.RefFlow.succeeds
#print axioms Machine.RefFlow.fundedTrace
#print axioms Machine.RefFlow.interrupted
#print axioms Machine.RefFlow.consumed
#print axioms Machine.RefFlow.selected
#print axioms Machine.RefFlow.loadSelection
#print axioms Machine.RefFlow.emitSelection
#print axioms Machine.RefFlow.loadList
#print axioms Machine.RefFlow.outputList
#print axioms Machine.RefFlow.readsOnly
#print axioms Machine.RefFlow.terminalJump
#print axioms Machine.RefFlow.terminalImplicit
#print axioms Machine.RefFlow.terminalReturn
#print axioms Machine.RefFlow.jumpDifference
#print axioms Machine.RefFlow.skippedLoad
#print axioms Machine.RefFlow.skippedNext
#print axioms Machine.RefFlow.warmTail
#print axioms Machine.RefFlow.coldTail
#print axioms Machine.RefFlow.sitePrefix
#print axioms Machine.RefFlow.tailOnly
#print axioms Machine.RefFlow.programRound
#print axioms Machine.RefFlow.referenceBound
#print axioms Machine.RefFlow.actualCapacity
#print axioms Machine.RefFlow.noAliases
#print axioms Machine.RefFlow.missingCandidate
#print axioms Machine.RefFlow.explicitTail
#print axioms Machine.RefFlow.missingHead
#print axioms Machine.RefFlow.truncatedBranch
#print axioms Machine.RefFlow.siteBack
#print axioms Machine.RefFlow.tailBack
#print axioms Machine.RefFlow.decodeBack
#print axioms Machine.RefFlow.inverseWire
#print axioms Machine.RefFlow.insufficient
#print axioms Machine.RefFlow.wordCount
#print axioms Machine.RefFlow.boundedCode
#print axioms Machine.RefFlow.shown
#print axioms Machine.RefFlow.oldSchedule
#print axioms Machine.RefFlow.singleResult
#print axioms Machine.RefFlow.fixedSite
#print axioms Machine.RefFlow.siteSum
#print axioms Machine.RefFlow.tailSum
#print axioms Machine.RefFlow.finalKeys
#print axioms Machine.RefFlow.bill
#print axioms Machine.RefFlow.everyCall
#print axioms Machine.RefFlow.partitioned
#print axioms Machine.RefFlow.noneRead
#print axioms Machine.RefFlow.twoCalls
#print axioms Machine.RefFlow.skippedGas
#print axioms Machine.RefFlow.shortReload
#print axioms Machine.RefFlow.exactReload

namespace Machine.SpecialEnd

-- Compare the two field checks after tag and shape validation. Hashes
-- are opaque bytes. All reference children in this projection are leaves.
def readZero : Nat → List Nat → Bool
  | 0, ds => ds.isEmpty
  | k+1, hi::lo::tail => decide (hi*256+lo = 0) && readZero k tail
  | _+1, _ => false

def fieldCheck (strict : Bool) (arity : Nat) (body hashes : List Nat) : Bool :=
  decide (body.length = 34*arity ∧ body.take (32*arity) = hashes) &&
    (!strict || readZero arity (body.drop (32*arity)))

theorem readZeroIff (n : Nat) (ds : List Nat) :
    readZero n ds = true ↔ ds = List.replicate (2*n) 0 := by
  induction n generalizing ds with
  | zero => simp [readZero]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    match ds with
    | [] | [_] => simp [readZero,List.replicate]
    | h::l::rest =>
      simp [readZero,ih,List.replicate,Nat.mul_eq_zero,and_assoc]

theorem readZeroLength (n : Nat) (ds : List Nat) (ok : readZero n ds) :
    ds.length = 2*n := by rw [(readZeroIff n ds).mp ok,List.length_replicate]

theorem readBoth (n : Nat) (head tail : List Nat) (ok : head.length = 2*n) (k : Nat) :
    readZero (n+k) (head++tail) = (readZero n head && readZero k tail) := by
  induction n generalizing head with
  | zero => simp at ok; subst head; simp [readZero]
  | succ n ih =>
    match head with
    | [] | [_] => simp at ok <;> omega
    | h::l::rest =>
      simp at ok
      rw [Nat.succ_add]
      simp only [List.cons_append, readZero,ih rest (by omega),Bool.and_assoc]

theorem splitFields (n : Nat) (hs ds : List Nat)
    (hh : hs.length = 32*n) (hd : ds.length = 2*n) (strict : Bool) :
    fieldCheck strict n (hs++ds) hs = (!strict || readZero n ds) := by
  have length : (hs++ds).length=34*n := by rw [List.length_append];omega
  have h₁ : (hs++ds).take (32*n) = hs := by rw [← hh]; simp
  have h₂ : (hs++ds).drop (32*n) = ds := by rw [← hh]; simp
  simp [fieldCheck,length,h₁,h₂]

theorem fieldExact (n : Nat) (xs hs : List Nat) (hh : hs.length = 32*n) :
    fieldCheck true n xs hs = true ↔ xs = hs ++ List.replicate (2*n) 0 := by
  constructor
  · simp [fieldCheck,readZeroIff]
    intro _ a b
    rw [←a,←b,List.take_append_drop]
  · rintro rfl
    simp [splitFields n hs _ hh, readZeroIff]

theorem matchModel (n refs arity : Nat) (xs hs : List Nat) (hh : hs.length = 32*arity) :
    (decide (refs = arity ∧ n = 8+272*arity) && fieldCheck true arity xs hs)
    = merkle n refs arity xs hs := by
  rw [Bool.eq_iff_iff]
  simp [fieldExact _ _ _ hh,merkle,and_assoc]

theorem rejectsSomeByte (n : Nat) (ds : List Nat) (b : Nat) (mem : b ∈ ds) (nonzero : b ≠ 0) :
    readZero n ds = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have r := (readZeroIff n ds).mp h
  rw [r,List.mem_replicate] at mem
  exact nonzero mem.2

theorem acceptsSubset (n : Nat) (xs hs : List Nat) (ok : fieldCheck true n xs hs) :
    fieldCheck false n xs hs = true := by
  simp [fieldCheck] at ok ⊢
  exact ok.1

theorem differsExactly (n : Nat) (hs ds : List Nat)
    (hh : hs.length = 32*n) (hd : ds.length = 2*n) :
    fieldCheck false n (hs++ds) hs ≠ fieldCheck true n (hs++ds) hs ↔ ds ≠ List.replicate (2*n) 0 := by
  rw [splitFields _ _ _ hh hd,splitFields _ _ _ hh hd]
  simp only [Bool.not_false,Bool.not_true,Bool.true_or,Bool.false_or,ne_eq,eq_comm (a:=true),readZeroIff]

def finish (strict : Bool) (g flag n : Nat) (body hashes : List Nat) :=
  run g 4 flag (if fieldCheck strict n body hashes then some 0 else none)

theorem proofBody (n refs : Nat) (xs hs : List Nat) (hh : hs.length = 32) :
    validate n refs (3::xs) hs =
      (if refs = 1 ∧ n = 280 ∧ fieldCheck true 1 xs hs then some 0 else none) := by
  simp [validate,merkle,fieldExact 1 _ _ hh]

theorem updateBody (n refs : Nat) (xs hs : List Nat) (hh : hs.length = 64) :
    validate n refs (4::xs) hs =
      (if refs = 2 ∧ n = 552 ∧ fieldCheck true 2 xs hs then some 0 else none) := by
  simp [validate,merkle,fieldExact 2 _ _ hh]

theorem allocationUnchanged (g flag n : Nat) (body hashes : List Nat)
    (f : flag ≥ 2) (low : 80 ≤ g) (high : g < 580) :
    finish false g flag n body hashes = finish true g flag n body hashes := by
  simp only [finish,allocationFirst g flag _ (by omega) low high]

theorem oldPass (g flag n : Nat) (hs ds : List Nat)
    (f : flag ≥ 2) (paid : 585 ≤ g) (hh : hs.length = 32*n) (hd : ds.length = 2*n) :
    finish false g flag n (hs++ds) hs = (0,585,0) := by
  simp [finish,splitFields n hs ds hh hd,completed _ _ _ f paid]

theorem newFail (g flag n : Nat) (body hs : List Nat)
    (f : flag ≥ 2) (paid : 630 ≤ g) (hh : hs.length = 32*n)
    (bad : body ≠ hs++List.replicate (2*n) 0) :
    finish true g flag n body hs = (8,630,0) := by
  simp [finish,fieldExact _ _ _ hh,bad,exoticFailure g flag f (by omega),Nat.not_lt.mpr paid]

theorem newPass (g flag n : Nat) (hs : List Nat) (f : flag ≥ 2)
    (paid : 585 ≤ g) (hh : hs.length = 32*n) :
    finish true g flag n (hs++List.replicate (2*n) 0) hs = (0,585,0) := by
  simp [finish,fieldExact _ _ _ hh,completed _ _ _ f paid]

theorem pairAgrees (g flag n : Nat) (hs ds : List Nat)
    (f : flag ≥ 2) (paid : 630 ≤ g) (hh : hs.length = 32*n) (hd : ds.length = 2*n) :
    finish false g flag n (hs++ds) hs = finish true g flag n (hs++ds) hs ↔
      ds = List.replicate (2*n) 0 := by
  rw [oldPass _ _ _ _ _ f (by omega) hh hd]
  by_cases h : ds = List.replicate (2*n) 0
  · rw [h,newPass _ _ _ _ f (by omega) hh]
    simp
  · rw [newFail _ _ _ _ _ f paid hh (by simpa using h)]
    simp [h]

theorem oneDepth (g flag : Nat) (hs : List Nat) (hi lo : Nat)
    (f : flag ≥ 2) (paid : 630 ≤ g) (hh : hs.length = 32) :
    finish false g flag 1 (hs++[hi,lo]) hs = finish true g flag 1 (hs++[hi,lo]) hs ↔
      hi = 0 ∧ lo = 0 := by
  rw [pairAgrees _ _ _ _ _ f paid hh rfl]
  simp [List.replicate]

theorem twoDepths (g flag : Nat) (hs : List Nat) (a b c d : Nat)
    (f : flag ≥ 2) (paid : 630 ≤ g) (hh : hs.length = 64) :
    finish false g flag 2 (hs++[a,b,c,d]) hs = finish true g flag 2 (hs++[a,b,c,d]) hs ↔
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rw [pairAgrees _ _ _ _ _ f paid hh rfl]
  simp [List.replicate]

-- For the invalid cell-type fixtures, one policy checks the charge at
-- allocation and the other after the exception surcharge. Start after
-- dispatch and argument setup, at 80. This is a receipt projection.
def delayed (g : Nat) : Nat × Nat × Nat :=
  if g < 630 then (14,630,630) else (8,630,0)

theorem delayChanges (g flag : Nat) (f : flag ≥ 2)
    (ready : 80 ≤ g) (low : g < 580) :
    run g 4 flag none = (14,580,580) ∧ delayed g = (14,630,630) := by
  rw [allocationFirst g flag _ (by omega) ready low]
  simp [delayed,show g < 630 by omega]

theorem delayExact (g flag : Nat) (f : flag ≥ 2) (ready : 80 ≤ g) :
    run g 4 flag none = delayed g ↔ 580 ≤ g := by
  by_cases h : g < 580
  · obtain ⟨a,b⟩ := delayChanges g flag f ready h
    simp [a,b,Nat.not_le.mpr h]
  · rw [exoticFailure g flag f (by omega)]
    simp [delayed,Nat.le_of_not_lt h]

theorem delayCode (g flag : Nat) (f : flag ≥ 2) (ready : 80 ≤ g) :
    (run g 4 flag none).1 = (delayed g).1 := by
  by_cases h : g < 580
  · obtain ⟨a,b⟩ := delayChanges g flag f ready h
    rw [a,b]
  · rw [(delayExact g flag f ready).mpr (by omega)]

theorem delayCharge (g flag : Nat) (f : flag ≥ 2) (ready : 80 ≤ g) :
    (delayed g).2.1 = (run g 4 flag none).2.1 + if g < 580 then 50 else 0 := by
  by_cases h : g < 580
  · obtain ⟨a,b⟩ := delayChanges g flag f ready h
    simp [a,b,h]
  · rw [(delayExact g flag f ready).mpr (by omega)]
    simp [h]

end Machine.SpecialEnd

#print axioms Machine.SpecialEnd.readZeroIff
#print axioms Machine.SpecialEnd.readZeroLength
#print axioms Machine.SpecialEnd.readBoth
#print axioms Machine.SpecialEnd.splitFields
#print axioms Machine.SpecialEnd.fieldExact
#print axioms Machine.SpecialEnd.matchModel
#print axioms Machine.SpecialEnd.rejectsSomeByte
#print axioms Machine.SpecialEnd.acceptsSubset
#print axioms Machine.SpecialEnd.differsExactly
#print axioms Machine.SpecialEnd.proofBody
#print axioms Machine.SpecialEnd.updateBody
#print axioms Machine.SpecialEnd.allocationUnchanged
#print axioms Machine.SpecialEnd.oldPass
#print axioms Machine.SpecialEnd.newFail
#print axioms Machine.SpecialEnd.newPass
#print axioms Machine.SpecialEnd.pairAgrees
#print axioms Machine.SpecialEnd.oneDepth
#print axioms Machine.SpecialEnd.twoDepths
#print axioms Machine.SpecialEnd.delayChanges
#print axioms Machine.SpecialEnd.delayExact
#print axioms Machine.SpecialEnd.delayCode
#print axioms Machine.SpecialEnd.delayCharge

namespace Machine.Digests

-- Shared receipt semantics for the four public API projections. The data
-- returned by each primitive are parameters, independent of the budget.
structure Meter where
  fees : List Nat
  code : Nat
  result : List Nat
  deriving Repr

def settle (p : Meter) (g : Nat) : Nat × Nat × List Nat :=
  let n := Page.charge g 0 p.fees
  if g < n then (14,n,[n]) else if p.code ≠ 0 then (p.code,n,[0]) else (0,n,p.result)

def bill (p : Meter) := p.fees.sum

def interval (p : Meter) (g lo hi : Nat) :=
  ∃ a c b, p.fees = a ++ c::b ∧ lo = a.sum ∧ hi = lo+c ∧ lo ≤ g ∧ g < hi

def receipt (p : Meter) (g : Nat) (obs : Nat × Nat × List Nat) :=
  (bill p ≤ g ∧ obs = (p.code,bill p,if p.code = 0 then p.result else [0])) ∨
  (∃ lo hi, interval p g lo hi ∧ obs = (14,hi,[hi]))

theorem completedBill (p : Meter) (g : Nat) (h : bill p ≤ g) :
    settle p g = (p.code,bill p,if p.code = 0 then p.result else [0]) := by
  have eq := Builder.spendCovered g 0 p.fees (by simpa [bill] using h)
  unfold bill at *
  by_cases e : p.code = 0 <;> simp [settle,Page.builderSpend,eq,Nat.not_lt.mpr h,e]

theorem stepCost (p : Meter) (g lo hi : Nat) (atStep : interval p g lo hi) :
    settle p g = (14,hi,[hi]) := by
  obtain ⟨a,c,b,shape,rfl,rfl,paid,short⟩ := atStep
  simp [settle,Page.builderSpend,shape,ArgFlow.spliceBill _ _ g 0 (by simpa using paid),
    Builder.spend,short]

theorem lowerIncluded (p : Meter) (g lo hi : Nat) (h : interval p g lo hi) :
    lo ≤ g ∧ g < hi ∧ hi ≤ bill p := by
  obtain ⟨a,c,b,shape,rfl,rfl,paid,short⟩ := h
  simp [bill,shape,paid,short]

theorem existsInterval (p : Meter) (g : Nat) (h : g < bill p) :
    ∃ lo hi, interval p g lo hi := by
  obtain ⟨a,c,b,shape,paid,short,_⟩ := Page.firstUnpaid g p.fees h
  exact ⟨a.sum,a.sum+c,a,c,b,shape,rfl,rfl,paid,short⟩

theorem intervalStable (p : Meter) (g lo hi x : Nat) (h : interval p g lo hi)
    (a : lo ≤ x) (b : x < hi) : interval p x lo hi := by
  obtain ⟨cs,c,ds,m,n,k,_⟩ := h
  exact ⟨cs,c,ds,m,n,k,a,b⟩

theorem samePlateau (p : Meter) (g lo hi x : Nat) (h : interval p g lo hi)
    (a : lo ≤ x) (b : x < hi) : settle p x = settle p g := by
  rw [stepCost p g lo hi h,stepCost p x lo hi (intervalStable p g lo hi x h a b)]

theorem rightWitness (p : Meter) (g lo hi : Nat) (h : interval p g lo hi) :
    settle p (hi-1) = settle p g := by
  have := lowerIncluded p g lo hi h
  apply samePlateau p g lo hi _ h <;> omega

theorem receiptIff (p : Meter) (g : Nat) (obs : Nat × Nat × List Nat) :
    receipt p g obs ↔ settle p g = obs := by
  constructor
  · rintro (⟨a,rfl⟩|⟨lo,hi,h,rfl⟩)
    · exact completedBill p g a
    · exact stepCost p g lo hi h
  · rintro rfl
    by_cases h : bill p ≤ g
    · exact .inl ⟨h,completedBill p g h⟩
    obtain ⟨lo,hi,w⟩ := existsInterval p g (by omega)
    exact .inr ⟨lo,hi,w,stepCost p g lo hi w⟩

theorem noWrap (p : Meter) (g max : Nat) (bound : bill p ≤ max) :
    (settle p g).2.1 ≤ max := by
  rcases (receiptIff p g _).mpr rfl with ⟨_,e⟩|⟨lo,hi,w,e⟩
  · rw [e]; exact bound
  · rw [e]; exact Nat.le_trans (lowerIncluded p g lo hi w).2.2 bound

theorem exactGas (p : Meter) (g : Nat) :
    (settle p g).2.1 ≤ g ↔ bill p ≤ g := by
  by_cases h : bill p ≤ g
  · rw [completedBill p g h]
  obtain ⟨lo,hi,w⟩ := existsInterval p g (by omega)
  rw [stepCost p g lo hi w]
  simp [h,Nat.not_le.mpr (lowerIncluded p g lo hi w).2.1]

theorem firstReturn (p : Meter) (g : Nat) :
    (settle p g).1 = 0 ↔ p.code = 0 ∧ bill p ≤ g := by
  by_cases h : bill p ≤ g
  · simp [completedBill p g h,h]
  obtain ⟨lo,hi,w⟩ := existsInterval p g (by omega)
  simp [stepCost p g lo hi w,h]

theorem alignedCharge (p : Meter) (g : Nat) :
    (settle p g).1 = 14 ∨ (settle p g).1 = p.code := by
  rcases (receiptIff p g _).mpr rfl with ⟨_,e⟩|⟨lo,hi,_,e⟩ <;> simp [e]

theorem prefixBound (p : Meter) (a b : List Nat) (n max : Nat)
    (shape : p.fees = a ++ n::b) (bound : bill p ≤ max) :
    a.sum ≤ max ∧ n ≤ max ∧ a.sum+n ≤ max := by
  simp [bill,shape] at bound
  omega

def cuts (n : Nat) : List Nat → List Nat
  | [] => []
  | c::cs => (n+c)::cuts (n+c) cs

def witnesses (p : Meter) := bill p :: (cuts 0 p.fees).map (·-1)

theorem cutAt (n : Nat) (a b : List Nat) (c : Nat) :
    n + a.sum + c ∈ cuts n (a ++ c::b) := by
  induction a generalizing n with
  | nil => simp [cuts]
  | cons x xs ih =>
    simp only [List.cons_append,cuts,List.sum_cons,List.mem_cons]
    exact .inr (by rw [← Nat.add_assoc n x xs.sum];exact ih _)

theorem boundedCuts (n : Nat) (xs : List Nat) (m : Nat) (mem : m ∈ cuts n xs) :
    m ≤ n + xs.sum := by
  induction xs generalizing n with
  | nil => simp [cuts] at mem
  | cons x xs ih =>
    simp only [cuts,List.mem_cons] at mem
    rw [List.sum_cons]
    rcases mem with rfl | h
    · omega
    have := ih (n+x) h
    omega

theorem upperWitness (p : Meter) (g : Nat) (h : g < bill p) :
    ∃ x ∈ witnesses p, g ≤ x ∧ x < bill p ∧ settle p x = settle p g := by
  obtain ⟨lo,hi,atStep⟩ := existsInterval p g h
  have same := rightWitness p g lo hi atStep
  have bounds := lowerIncluded p g lo hi atStep
  refine ⟨hi-1,?_,by omega,by omega,same⟩
  obtain ⟨a,c,b,shape,rfl,rfl,_⟩ := atStep
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a.sum+c,
    by rw [shape];simpa using cutAt 0 a b c,rfl⟩)

theorem representative (p : Meter) (g : Nat) :
    ∃ x ∈ witnesses p, x ≤ bill p ∧ settle p x = settle p g := by
  by_cases h : bill p ≤ g
  · exact ⟨bill p, by simp [witnesses], Nat.le_refl _, by
      rw [completedBill p g h, completedBill p _ (Nat.le_refl _)]⟩
  obtain ⟨x,m,_,b,c⟩ := upperWitness p g (by omega)
  exact ⟨x,m,Nat.le_of_lt b,c⟩

theorem witnessSize (p : Meter) :
    (witnesses p).length = p.fees.length + 1 := by
  have l (xs : List Nat) (n : Nat) : (cuts n xs).length = xs.length := by
    induction xs generalizing n with
    | nil => rfl
    | cons x xs ih => simp [cuts,ih]
  simp [witnesses,l]

theorem minimum (p : Meter) (g : Nat) :
    settle p g = settle p (bill p) ↔ bill p ≤ g := by
  rw [completedBill p _ (Nat.le_refl _)]
  by_cases h : bill p ≤ g
  · simp [completedBill p g h,h]
  obtain ⟨lo,hi,w⟩ := existsInterval p g (by omega)
  rw [stepCost p g lo hi w]
  simp only [h,iff_false,Prod.mk.injEq]
  rintro ⟨a,b,c⟩
  have := lowerIncluded p g lo hi w
  split at c <;> simp_all <;> omega

def meter (k s x t : Nat) : Meter :=
  let e := error k x t
  ⟨setup k s t ++ [if k = 9 then 34 else 26] ++ costs k x t e ++ [if e = 0 then 5 else 50], e,layout k s⟩

theorem asMeter (k s x t g : Nat) : run k s x t g = settle (meter k s x t) g := rfl

theorem exactReceipt (k s x t g : Nat) (out : Nat × Nat × List Nat) :
    run k s x t g = out ↔ receipt (meter k s x t) g out := (receiptIff (meter k s x t) g out).symm

theorem setupBound (k s t : Nat) : (setup k s t).sum ≤ 54 := by
  unfold setup
  (repeat' split) <;> decide

theorem snakeBound (x : Nat) : (snake ([0,3,127][x]?.getD 0)).sum ≤ 104 := by
  match x with
  | 0 | 1 | 2 => decide
  | n+3 => simp [snake]

theorem costsBound (k x t e : Nat) : (costs k x t e).sum ≤ 500 := by
  unfold costs
  (repeat' split) <;> first | decide | exact Nat.le_trans (snakeBound x) (by decide)

theorem limitMeter (k s x t : Nat) : bill (meter k s x t) ≤ 638 := by
  have := setupBound k s t
  have := costsBound k x t (error k x t)
  simp only [bill,meter,List.sum_append,List.sum_cons,List.sum_nil]
  (repeat' split) <;> omega

theorem meterWord (k s x t g : Nat) : (run k s x t g).2.1 < 2^16 :=
  Nat.lt_of_le_of_lt (noWrap _ g _ (limitMeter k s x t)) (by decide)

theorem meterReturn (k s x t g : Nat) : (run k s x t g).1 = 0 ↔
    error k x t = 0 ∧ bill (meter k s x t) ≤ g := firstReturn (meter k s x t) g

end Machine.Digests

namespace Machine.PublicOps
open Digests (Meter bill settle receipt receiptIff noWrap firstReturn)

def meter (k t : Nat) : Meter :=
  let e := fault k t
  let extra := if operand k t = 0 then [price k] else []
  ⟨base k :: (extra ++ [if e = 0 then 5 else 50]),e,layout k t⟩

theorem asMeter (k t g : Nat) : run k t g = settle (meter k t) g := rfl

theorem exactReceipt (k t g : Nat) (out : Nat × Nat × List Nat) :
    run k t g = out ↔ receipt (meter k t) g out := (receiptIff (meter k t) g out).symm

theorem priceBound (k : Nat) : price k ≤ 3500 := by
  unfold price
  generalize op k = x
  match x with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => decide
  | n+13 => simp

theorem operandOnly (k t : Nat) (err : operand k t ≠ 0) :
    bill (meter k t) = base k+50 := by simp [bill,meter,fault,err]

theorem paidPrice (k t : Nat) (ok : operand k t = 0) :
    bill (meter k t) = base k + price k + (if bad k t ∧ k < 13 then 50 else 5) := by
  simp [bill,meter,fault,ok,Nat.add_assoc]
  split <;> simp_all

theorem limitMeter (k t : Nat) : bill (meter k t) ≤ 3584 := by
  have b : base k ≤ 34 := by unfold base;split <;> decide
  have p := priceBound k
  by_cases h : operand k t = 0
  · rw [paidPrice k t h];split <;> omega
  rw [operandOnly k t h];omega

theorem meterWord (k t g : Nat) : (run k t g).2.1 < 2^16 :=
  Nat.lt_of_le_of_lt (noWrap _ g _ (limitMeter k t)) (by decide)

theorem meterReturn (k t g : Nat) : (run k t g).1 = 0 ↔
    fault k t = 0 ∧ bill (meter k t) ≤ g := firstReturn (meter k t) g

end Machine.PublicOps

namespace Machine.PairingOps
open Digests (Meter bill settle receipt receiptIff noWrap firstReturn)

def meter (k t : Nat) : Meter :=
  let e := if t = 2 then 2 else if t = 3 then 7 else 0
  ⟨[34,price k t,if e = 0 then 5 else 50],e,[kind k t,price k t]⟩

theorem asMeter (k t g : Nat) : run k t g = settle (meter k t) g := rfl

theorem exactReceipt (k t g : Nat) (out : Nat × Nat × List Nat) :
    run k t g = out ↔ receipt (meter k t) g out := (receiptIff (meter k t) g out).symm

theorem batchBound (k n : Nat) (bound : n ≤ 2) : batch k n ≤ 44368 := by
  unfold batch
  (repeat' split) <;> omega

theorem priceBound (k t : Nat) : price k t ≤ 83500 := by
  unfold price
  split
  · decide
  split
  · exact Nat.le_trans (batchBound _ _ (by split <;> decide)) (by decide)
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => decide
  | n+24 => simp

theorem limitMeter (k t : Nat) : bill (meter k t) ≤ 83584 := by
  have := priceBound k t
  simp only [bill,meter,List.sum_cons,List.sum_nil]
  (repeat' split) <;> omega

theorem meterWord (k t g : Nat) : (run k t g).2.1 < 2^32 :=
  Nat.lt_of_le_of_lt (noWrap _ g _ (limitMeter k t)) (by decide)

theorem meterReturn (k t g : Nat) : (run k t g).1 = 0 ↔
    t ≠ 2 ∧ t ≠ 3 ∧ 39+price k t ≤ g := by
  rw [asMeter,firstReturn]
  simp only [bill,meter,List.sum_cons,List.sum_nil]
  (repeat' split) <;> omega

theorem beforeBody (k t : Nat) (h : early k t) :
    bill (meter k t) = 84 := by
  have f : t = 2 ∨ t = 3 := by
    unfold early at h
    split at h
    · exact .inl (by assumption)
    simp at h
    exact .inr h.1
  simp only [bill,meter,price,h,ite_true,List.sum_cons,List.sum_nil]
  rcases f with rfl|rfl <;> rfl

end Machine.PairingOps

namespace Machine.VMExtensions
open Digests (Meter bill settle receipt receiptIff noWrap firstReturn witnesses)

def meter (k t : Nat) : Meter :=
  ⟨[34,price k t,if t = 2 then 50 else 5],if t = 2 then 2 else 0,[tag k t,if k = 4 then 8 else 1]⟩

theorem asMeter (k t g : Nat) : run k t g = settle (meter k t) g := by
  by_cases h : t = 2 <;> simp [run,settle,meter,h]

theorem exactReceipt (k t g : Nat) (out : Nat × Nat × List Nat) :
    run k t g = out ↔ receipt (meter k t) g out := by rw [asMeter,receiptIff]

theorem priceBound (k t : Nat) (h : t ≤ 2) : price k t ≤ 23160 := by
  unfold price
  (repeat' split) <;> omega

theorem limitMeter (k t : Nat) (h : t ≤ 2) : bill (meter k t) ≤ 23199 := by
  by_cases e : t = 2
  · simp [bill,meter,e,price]
  have := priceBound k t h
  simp [bill,meter,e]
  omega

theorem meterWord (k t g : Nat) (h : t ≤ 2) : (run k t g).2.1 < 2^32 := by
  rw [asMeter]
  exact Nat.lt_of_le_of_lt (noWrap _ g _ (limitMeter k t h)) (by decide)

theorem meterReturn (k t g : Nat) :
    (run k t g).1 = 0 ↔ t ≠ 2 ∧ 39+price k t ≤ g := by
  rw [asMeter,firstReturn]
  simp only [bill,meter,List.sum_cons,List.sum_nil]
  split <;> omega

theorem enough (k t : Nat) : admissible k t (bill (meter k t)) := by
  simp only [domain,bill,meter,List.sum_cons,List.sum_nil]
  split <;> omega

theorem withinDomain (k t g : Nat) (ad : admissible k t g) :
    ∃ x ∈ witnesses (meter k t), admissible k t x ∧ x ≤ bill (meter k t) ∧ run k t x = run k t g := by
  rcases (domain k t g).mp ad with early|late
  · refine ⟨33,?_,(domain k t 33).mpr (.inl (by decide)),?_,?_⟩
    · simp [witnesses,Digests.cuts,meter]
    · simp [bill,meter];omega
    · rw [fetched k t g early,fetched k t 33 (by decide)]
  by_cases paid : bill (meter k t) ≤ g
  · refine ⟨bill (meter k t),by simp [witnesses],enough k t,Nat.le_refl _,?_⟩
    rw [asMeter,asMeter,Digests.completedBill _ _ paid,Digests.completedBill _ _ (Nat.le_refl _)]
  obtain ⟨x,m,h,b,c⟩ := Digests.upperWitness (meter k t) g (by omega)
  exact ⟨x,m,(domain k t x).mpr (.inr (by omega)),Nat.le_of_lt b,by rw [asMeter,asMeter,c]⟩

end Machine.VMExtensions

namespace Machine.Digests

-- These four forms range over the existing fixture selectors. The
-- executable drivers additionally restrict which selectors they admit.
inductive Profile where
  | digest (k s x t : Nat)
  | signature (k t : Nat)
  | pairing (k t : Nat)
  | extension (k t : Nat)

def plan : Profile → Meter
  | .digest k s x t => meter k s x t
  | .signature k t => PublicOps.meter k t
  | .pairing k t => PairingOps.meter k t
  | .extension k t => VMExtensions.meter k t

def observe : Profile → Nat → Nat × Nat × List Nat
  | .digest k s x t => run k s x t
  | .signature k t => PublicOps.run k t
  | .pairing k t => PairingOps.run k t
  | .extension k t => VMExtensions.run k t

def regular : Profile → Bool
  | .extension _ t => decide (t ≤ 2)
  | _ => true

def domain : Profile → Nat → Bool
  | .extension k t => VMExtensions.admissible k t
  | _ => fun _ => true

def cap : Profile → Nat
  | .digest .. => 800
  | .signature .. => 4000
  | _ => 100000

def candidates (p : Profile) :=
  (witnesses (plan p) ++ cuts 0 (plan p).fees ++ [0,cap p]).filter (domain p)

theorem master (p : Profile) (g : Nat) :
    observe p g = settle (plan p) g := by
  cases p with
  | extension k t => exact VMExtensions.asMeter k t g
  | _ => rfl

theorem ceiling (p : Profile) (ok : regular p) :
    bill (plan p) ≤ cap p := by
  cases p with
  | digest k s x t => exact Nat.le_trans (limitMeter k s x t) (by simp [cap])
  | signature k t => exact Nat.le_trans (PublicOps.limitMeter k t) (by simp [cap])
  | pairing k t => exact Nat.le_trans (PairingOps.limitMeter k t) (by simp [cap])
  | extension k t =>
    simp [regular] at ok
    exact Nat.le_trans (VMExtensions.limitMeter k t ok) (by simp [cap])

theorem partition (p : Profile) (g : Nat) (ad : domain p g) :
    ∃ x ∈ witnesses (plan p), domain p x ∧ x ≤ bill (plan p) ∧ observe p x = observe p g := by
  cases p with
  | extension k t => exact VMExtensions.withinDomain k t g ad
  | _ =>
    simp only [domain,true_and,master]
    exact representative _ _

theorem witnessesBound (p : Meter) (x : Nat) (mem : x ∈ witnesses p) : x ≤ bill p := by
  rcases List.mem_cons.mp mem with rfl|h
  · exact Nat.le_refl _
  obtain ⟨m,hs,rfl⟩ := List.mem_map.mp h
  have := boundedCuts 0 p.fees m hs
  unfold bill
  omega

theorem emittedBound (p : Profile) (ok : regular p) (x : Nat) (h : x ∈ candidates p) :
    domain p x ∧ x ≤ cap p := by
  obtain ⟨mem,d⟩ := List.mem_filter.mp h
  refine ⟨d,?_⟩
  have b := ceiling p ok
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (a|a)|(rfl|rfl)
  · exact Nat.le_trans (witnessesBound (plan p) x a) b
  · have := boundedCuts 0 (plan p).fees x a
    unfold bill at b
    omega
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem exhaustive (p : Profile) (g : Nat) (ad : domain p g) :
    ∃ x ∈ candidates p, observe p x = observe p g := by
  obtain ⟨x,h,a,_,e⟩ := partition p g ad
  exact ⟨x,List.mem_filter.mpr ⟨by simp [h],a⟩,e⟩

theorem everyResult (p : Profile) (P : Nat × Nat × List Nat → Prop) :
    (∀ g, domain p g → P (observe p g)) ↔ (∀ x ∈ candidates p, P (observe p x)) := by
  constructor
  · intro h x mem
    exact h _ (List.mem_filter.mp mem).2
  intro h g ad
  obtain ⟨x,m,e⟩ := exhaustive p g ad
  rw [← e]
  exact h x m

theorem noSpuriousReturn (p : Profile) (g : Nat) :
    (observe p g).1 = 0 ↔ (plan p).code = 0 ∧ bill (plan p) ≤ g := by
  rw [master,firstReturn]

theorem allPrefixes (p : Profile) (ok : regular p) (a b : List Nat) (n : Nat)
    (shape : (plan p).fees = a ++ n::b) :
    a.sum ≤ cap p ∧ n ≤ cap p ∧ a.sum+n ≤ cap p :=
  prefixBound _ _ _ _ _ shape (ceiling p ok)

end Machine.Digests

#print axioms Machine.Digests.completedBill
#print axioms Machine.Digests.stepCost
#print axioms Machine.Digests.lowerIncluded
#print axioms Machine.Digests.existsInterval
#print axioms Machine.Digests.intervalStable
#print axioms Machine.Digests.samePlateau
#print axioms Machine.Digests.rightWitness
#print axioms Machine.Digests.receiptIff
#print axioms Machine.Digests.noWrap
#print axioms Machine.Digests.exactGas
#print axioms Machine.Digests.firstReturn
#print axioms Machine.Digests.alignedCharge
#print axioms Machine.Digests.prefixBound
#print axioms Machine.Digests.cutAt
#print axioms Machine.Digests.boundedCuts
#print axioms Machine.Digests.upperWitness
#print axioms Machine.Digests.representative
#print axioms Machine.Digests.witnessSize
#print axioms Machine.Digests.minimum
#print axioms Machine.Digests.asMeter
#print axioms Machine.Digests.exactReceipt
#print axioms Machine.Digests.setupBound
#print axioms Machine.Digests.snakeBound
#print axioms Machine.Digests.costsBound
#print axioms Machine.Digests.limitMeter
#print axioms Machine.Digests.meterWord
#print axioms Machine.Digests.meterReturn
#print axioms Machine.PublicOps.asMeter
#print axioms Machine.PublicOps.exactReceipt
#print axioms Machine.PublicOps.priceBound
#print axioms Machine.PublicOps.operandOnly
#print axioms Machine.PublicOps.paidPrice
#print axioms Machine.PublicOps.limitMeter
#print axioms Machine.PublicOps.meterWord
#print axioms Machine.PublicOps.meterReturn
#print axioms Machine.PairingOps.asMeter
#print axioms Machine.PairingOps.exactReceipt
#print axioms Machine.PairingOps.batchBound
#print axioms Machine.PairingOps.priceBound
#print axioms Machine.PairingOps.limitMeter
#print axioms Machine.PairingOps.meterWord
#print axioms Machine.PairingOps.meterReturn
#print axioms Machine.PairingOps.beforeBody
#print axioms Machine.VMExtensions.asMeter
#print axioms Machine.VMExtensions.exactReceipt
#print axioms Machine.VMExtensions.priceBound
#print axioms Machine.VMExtensions.limitMeter
#print axioms Machine.VMExtensions.meterWord
#print axioms Machine.VMExtensions.meterReturn
#print axioms Machine.VMExtensions.enough
#print axioms Machine.VMExtensions.withinDomain
#print axioms Machine.Digests.master
#print axioms Machine.Digests.ceiling
#print axioms Machine.Digests.partition
#print axioms Machine.Digests.witnessesBound
#print axioms Machine.Digests.emittedBound
#print axioms Machine.Digests.exhaustive
#print axioms Machine.Digests.everyResult
#print axioms Machine.Digests.noSpuriousReturn
#print axioms Machine.Digests.allPrefixes

namespace Machine.Flow
open Path

-- A short continuation ending in a conditional or unconditional return
-- followed by a marker. c0 restores a saved suffix. c1 leaves all frames.
structure Guard where
  op : Nat
  bit : Bool
  deriving Repr, DecidableEq

structure Frame where
  call : Bool
  guard : Guard
  deriving Repr, DecidableEq

def valid (a : Guard) := 2 ≤ a.op ∧ a.op ≤ 8 ∧ (a.op < 4 → a.bit = false)
def branch (a : Guard) := route a.op a.bit
def testCost (a : Guard) := if a.op < 4 then [26] else [18,width a.op]
def fees (a : Guard) := testCost a ++ suffix (branch a)
def leaves (a : Guard) := decide (branch a = alt)
def kept (a : Guard) := markers (branch a) 0 0
def resume (fs : List Frame) := fs.reverse.filterMap (fun f => if f.call then some f.guard else none)

theorem branchRange (a : Guard) (ok : valid a) :
    branch a = ret ∨ branch a = alt ∨ branch a = fall := by
  rcases a with ⟨n,b⟩
  simp only [valid] at ok
  have : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases this with h|h|h|h|h|h|h <;> subst n <;> cases b <;> decide

-- The last instruction sequence may instead attempt to return with
-- no operand or a null operand. The stack starts empty on this path.
inductive Leaf where
  | normal (a : Guard)
  | failed (op : Nat) (null : Bool)
  deriving Repr, DecidableEq

structure Trail where
  loads : List Nat
  code : Nat
  stack : List Nat
  deriving Repr, DecidableEq

def emptyTrail : Trail := ⟨[],0,[]⟩
def act (a : Guard) : Trail := ⟨fees a, (leaves a).toNat, kept a⟩
def leaf : Leaf → Trail
  | .normal a => act a
  | .failed op null =>
    ⟨(if null then [18] else []) ++ [width op,50],if null then 7 else 2,[0]⟩

def join (x y : Trail) : Trail :=
  if x.code = 0 then ⟨x.loads++y.loads,y.code,x.stack++y.stack⟩ else x

def later : List Guard → Trail
  | [] => emptyTrail
  | a::xs => join (act a) (later xs)

def attach (n : Nat) (x : Trail) : Trail :=
  {x with loads := List.replicate (2*n) 18 ++ x.loads}

-- Walk from the outermost instruction to the leaf and unwind.
def build : List Frame → Leaf → Trail
  | [],z => leaf z
  | f::fs,z =>
    let child := build fs z
    attach 1 (if f.call then join child (act f.guard) else child)

def execute (x : Trail) (g : Nat) : Nat × Nat × List Nat :=
  let n := Page.charge g 0 x.loads
  if g < n then (14,n,[n]) else (x.code,n,x.stack)

theorem directFees (a : Guard) (ok : valid a) :
    fees a = testCost a ++ (if branch a = fall then [18,5] else []) := by
  rcases branchRange a ok with e|e|e <;> simp [fees,suffix,e]

theorem directStack (a : Guard) (ok : valid a) :
    kept a = (if branch a = fall then [9] else []) := by
  rcases branchRange a ok with e|e|e <;> simp [kept,markers,e]

theorem shortAlt (a : Guard) (e : leaves a) :
    act a = ⟨testCost a,1,[]⟩ := by
  simp [leaves] at e
  simp [act,leaves,fees,kept,e,markers,suffix]

theorem joinAssoc (x y z : Trail) :
    join (join x y) z = join x (join y z) := by
  by_cases a : x.code = 0 <;> by_cases b : y.code = 0 <;>
    simp [join,a,b,List.append_assoc]

theorem joinRight (x : Trail) : join x emptyTrail = x := by
  simp [join,emptyTrail]
  intro h; rw [← h]

theorem joined (as bs : List Guard) :
    later (as++bs) = join (later as) (later bs) := by
  induction as with
  | nil => simp [later,emptyTrail,join]
  | cons a as ih => simp [later,ih,joinAssoc]

theorem attachJoin (n : Nat) (x y : Trail) :
    attach n (join x y) = join (attach n x) y := by
  unfold join attach
  simp only [List.append_assoc]
  split <;> rfl

theorem replicateAppend (a b : Nat) : List.replicate (a+b) 18 = List.replicate a 18 ++ List.replicate b 18 := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_add];simp only [List.replicate_succ,ih,List.cons_append]

theorem attachAdd (n k : Nat) (x : Trail) :
    attach n (attach k x) = attach (n+k) x := by
  simp only [attach,Nat.mul_add,replicateAppend,List.append_assoc]

theorem costEntry (n : Nat) (x : Trail) :
    (attach n x).loads.sum = 36*n+x.loads.sum := by
  simp [attach]
  omega

theorem reverseSlots (xs ys : List Frame) :
    resume (xs++ys) = resume ys ++ resume xs := by
  simp [resume]

theorem pushed (f : Frame) (fs : List Frame) :
    resume (f::fs) = resume fs ++ if f.call then [f.guard] else [] := by
  cases h : f.call <;> simp [resume,h]

theorem composition (fs : List Frame) (z : Leaf) :
    build fs z = attach fs.length (join (leaf z) (later (resume fs))) := by
  induction fs with
  | nil => simp [build,resume,later,joinRight,attach]
  | cons f fs ih =>
    cases h : f.call <;>
      simp [build,h,ih,pushed,joined,later,joinRight,← joinAssoc,← attachJoin,attachAdd,
        Nat.add_comm 1]

theorem descent (fs : List Frame) (z : Leaf) :
    ∃ suffix, (build fs z).loads = List.replicate (2*fs.length) 18 ++ (leaf z).loads ++ suffix := by
  rw [composition]
  by_cases h : (leaf z).code = 0
  · exact ⟨(later (resume fs)).loads,by simp [join,attach,h]⟩
  exact ⟨[],by simp [join,attach,h]⟩

theorem nested (outer inner : List Frame) (z : Leaf) :
    build (outer++inner) z = attach outer.length (join (build inner z) (later (resume outer))) := by
  simp [composition,reverseSlots,joined,← joinAssoc,← attachJoin,attachAdd]

theorem throughJump (a : Guard) (fs : List Frame) (z : Leaf) :
    build (⟨false,a⟩::fs) z = attach 1 (build fs z) := rfl

theorem throughCall (a : Guard) (fs : List Frame) (z : Leaf) :
    build (⟨true,a⟩::fs) z = attach 1 (join (build fs z) (act a)) := rfl

theorem skipFrame (a b : Guard) (fs : List Frame) (z : Leaf) :
    build (⟨false,a⟩::fs) z = build (⟨false,b⟩::fs) z := rfl

theorem leaveFrames (fs : List Frame) (z : Leaf) (exit : (leaf z).code ≠ 0) :
    build fs z = attach fs.length (leaf z) := by simp [composition,join,exit]

theorem leavePrefix (outer inner : List Frame) (z : Leaf) (exit : (build inner z).code ≠ 0) :
    build (outer++inner) z = attach outer.length (build inner z) := by
  rw [nested]
  simp [join,exit]

theorem callOrJump (a : Guard) (fs : List Frame) (z : Leaf) (exit : (build fs z).code ≠ 0) :
    build (⟨true,a⟩::fs) z = build (⟨false,a⟩::fs) z := by
  simp [throughCall,throughJump,join,exit]

theorem earlyAlt (as bs : List Guard) (a : Guard) (e : leaves a) :
    later (as ++ a::bs) = join (later as) (act a) := by
  rw [joined,later,shortAlt a e]
  simp [join]

theorem beforeAlt (xs : List Guard) (ok : ∀ a ∈ xs, leaves a = false) :
    later xs = ⟨xs.flatMap fees,0,xs.flatMap kept⟩ := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp at ok
    simp [later,ih ok.2,join,act,ok.1]

theorem terminalAlt (as bs : List Guard) (a : Guard)
    (ok : ∀ g ∈ as, leaves g = false) (e : leaves a) :
    later (as++a::bs) = ⟨as.flatMap fees ++ testCost a,1,as.flatMap kept⟩ := by
  rw [earlyAlt as bs a e,beforeAlt as ok,shortAlt a e]
  simp [join]

theorem visits (fs : List Frame) (a : Guard) :
    build fs (.normal a) = attach fs.length (later (a :: resume fs)) := by
  rw [composition];rfl

theorem finishes (fs : List Frame) (a : Guard) :
    (build fs (.normal a)).code = 0 ↔ ∀ g ∈ a::resume fs, leaves g = false := by
  have visit (xs : List Guard) : (later xs).code = 0 ↔ ∀ g ∈ xs, leaves g = false := by
    induction xs with
    | nil => simp [later,emptyTrail]
    | cons g gs ih =>
      cases h : leaves g <;> simp [later,join,act,h,ih]
  rw [visits]
  exact visit _

theorem normalCodes (fs : List Frame) (a : Guard) :
    (build fs (.normal a)).code ≤ 1 := by
  have visit (xs : List Guard) : (later xs).code ≤ 1 := by
    induction xs with
    | nil => decide +revert
    | cons g gs ih =>
      cases h : leaves g <;> simp [later,join,act,h,ih]
  rw [visits]
  exact visit _

theorem alternative (fs : List Frame) (a : Guard) :
    (build fs (.normal a)).code = 1 ↔ ∃ g ∈ a::resume fs, leaves g := by
  have h := finishes fs a
  have b := normalCodes fs a
  rw [show (build fs (.normal a)).code = 1 ↔ ¬(build fs (.normal a)).code = 0 by omega,h]
  cases e : leaves a <;> simp [e]

theorem dropSuffix (xs ys : List Frame) (a : Guard) (first : leaves a) :
    build (xs++ys) (.normal a) = ⟨List.replicate (2*(xs.length+ys.length)) 18 ++ testCost a,1,[]⟩ := by
  rw [visits,later,shortAlt a first]
  simp [join,attach]

theorem exactFrames (fs : List Frame) (a : Guard)
    (ok : (build fs (.normal a)).code = 0) :
    (build fs (.normal a)).loads.sum = 36*fs.length + ((a::resume fs).flatMap fees).sum ∧
    (build fs (.normal a)).stack = (a::resume fs).flatMap kept := by
  rw [visits,costEntry,beforeAlt _ ((finishes fs a).mp ok)]
  exact ⟨rfl,rfl⟩

theorem partialFrames (fs : List Frame) (a : Guard)
    (exit : (build fs (.normal a)).code = 1) :
    ∃ as b bs, a :: resume fs = as ++ b::bs ∧ leaves b ∧ (∀ g ∈ as, leaves g = false) ∧
      (build fs (.normal a)).loads.sum = 36*fs.length + (as.flatMap fees).sum + (testCost b).sum ∧
      (build fs (.normal a)).stack = as.flatMap kept := by
  have first (xs : List Guard) (h : ∃ g ∈ xs, leaves g) :
      ∃ as b bs, xs = as ++ b::bs ∧ leaves b ∧ ∀ g ∈ as, leaves g = false := by
    induction xs with
    | nil => simp at h
    | cons g gs ih =>
      cases e : leaves g with
      | true => exact ⟨[],g,gs,rfl,e,by simp⟩
      | false =>
        have next : ∃ g ∈ gs, leaves g := by simpa [e] using h
        obtain ⟨as,b,bs,shape,ok,p⟩ := ih next
        exact ⟨g::as,b,bs,by rw [shape];rfl,ok,by simp [e];exact p⟩
  obtain ⟨as,b,bs,shape,ok,p⟩ := first _ ((alternative fs a).mp exit)
  refine ⟨as,b,bs,shape,ok,p,?_⟩
  rw [visits,costEntry,shape,terminalAlt as bs b p ok]
  exact ⟨by simp [Nat.add_assoc],rfl⟩

-- Encode the original leaf receipt rule as a one-step execution on
-- the empty stack. Condition setup is paid before entering run.
def operands (a : Guard) := if a.op < 4 then [] else [a.bit.toNat]

theorem placement (a : Guard) (ok : valid a) :
    fault a.op 0 (operands a) = 0 ∧
    route a.op (((operands a)[(operands a).length - args a.op]?.getD 0) != 0) = branch a ∧
    (operands a).length = args a.op := by
  rcases a with ⟨n,b⟩
  simp only [valid] at ok
  have : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases this with h|h|h|h|h|h|h <;> subst n <;> cases b <;> decide

theorem opCost (a : Guard) (ok : valid a) :
    testCost a = (if a.op < 4 then [] else [18]) ++ [width a.op] := by
  simp [testCost]
  split
  · unfold valid at ok;unfold width;split <;> simp <;> omega
  rfl

theorem correspondence (a : Guard) (ok : valid a) (g : Nat) :
    run g a.op 0 (operands a) =
      execute ⟨width a.op :: suffix (branch a),(leaves a).toNat,kept a⟩ g := by
  obtain ⟨f,b,e⟩ := placement a ok
  have b' : route a.op (((operands a)[0]?.getD 0) != 0) = branch a := by simpa [e] using b
  simp [run,f,e,b',execute,Page.builderSpend,kept,leaves]
  split
  · rfl
  split <;> simp_all
  · rfl
  rcases branchRange a ok with h|h|h <;> rw [h] <;> rfl

theorem failedOp (k : Nat) (lo : 4 ≤ k) (hi : k ≤ 8) (g : Nat) (n : Bool) :
    run g k 0 (if n then [3] else []) =
    execute ⟨[width k,50],if n then 7 else 2,[0]⟩ g := by
  have a : args k = 1 := by simp [args,Nat.not_lt.mpr lo,show k < 14 by omega]
  have c : conts k = 0 := by simp [conts,show k ≠ 13 by omega,
    show ¬k < 2 by omega,show ¬9 ≤ k by omega]
  cases n <;> simp [run,execute,Page.builderSpend,fault,c,a,Nat.not_lt.mpr lo,show k ≠ 15 by omega]

theorem failure (fs : List Frame) (k : Nat) (null : Bool) :
    build fs (.failed k null) = attach fs.length (leaf (.failed k null)) := by
  apply leaveFrames
  cases null <;> simp [leaf]

theorem failureAmount (fs : List Frame) (k : Nat) (null : Bool) :
    (build fs (.failed k null)).loads.sum = 36*fs.length + (if null then 18 else 0) + width k + 50 := by
  rw [failure,costEntry]
  cases null <;> simp [leaf,Nat.add_assoc]

def meter (x : Trail) : Digests.Meter := ⟨x.loads,0,x.stack⟩
def finish (x : Trail) (result : Nat × Nat × List Nat) :=
  (if result.1 = 14 then 14 else x.code,result.2)

theorem reduction (x : Trail) (g : Nat) :
    execute x g = finish x (Digests.settle (meter x) g) := by
  simp [execute,finish,Digests.settle,meter]
  split <;> rfl

theorem traceBudget (x : Trail) (g : Nat) :
    ∃ b ∈ Digests.witnesses (meter x), b ≤ x.loads.sum ∧ execute x g = execute x b := by
  obtain ⟨b,h,s,e⟩ := Digests.representative (meter x) g
  exact ⟨b,h,s,by rw [reduction,reduction,e]⟩

theorem funded (x : Trail) (g : Nat) (ok : x.loads.sum ≤ g) :
    execute x g = (x.code,x.loads.sum,x.stack) := by
  rw [reduction,Digests.completedBill _ _ ok];rfl

theorem shortBudget (x : Trail) (g : Nat) (low : g < x.loads.sum) :
    ∃ a c b, x.loads = a++c::b ∧ a.sum ≤ g ∧ g < a.sum+c ∧
      execute x g = (14,a.sum+c,[a.sum+c]) := by
  obtain ⟨a,c,b,m,p,h,w⟩ := Page.firstUnpaid g x.loads low
  exact ⟨a,c,b,m,p,h,by simp [execute,w,h]⟩

theorem commitEnabled (fs : List Frame) (a : Guard) (g : Nat) :
    (execute (build fs (.normal a)) g).1 ≤ 1 ↔ (build fs (.normal a)).loads.sum ≤ g := by
  by_cases h : (build fs (.normal a)).loads.sum ≤ g
  · simp [funded _ _ h,h,normalCodes fs a]
  obtain ⟨_,_,_,_,_,_,w⟩ := shortBudget _ _ (Nat.lt_of_not_le h)
  simp [w,h]

theorem failedCommit (fs : List Frame) (k : Nat) (n : Bool) (g : Nat) :
    (execute (build fs (.failed k n)) g).1 > 1 := by
  by_cases h : (build fs (.failed k n)).loads.sum ≤ g
  · rw [funded _ _ h,failure]
    cases n <;> simp [attach,leaf]
  obtain ⟨_,_,_,_,_,_,w⟩ := shortBudget _ _ (Nat.lt_of_not_le h)
  simp [w]

theorem budgetPrefix (a b : List Nat) (x : Trail) (fee g : Nat)
    (shape : x.loads = a++fee::b) (lower : a.sum ≤ g) (upper : g < a.sum+fee) :
    execute x g = (14,a.sum+fee,[a.sum+fee]) := by
  rw [reduction,Digests.stepCost (meter x) g a.sum (a.sum+fee)
    ⟨a,fee,b,shape,rfl,rfl,lower,upper⟩]
  rfl

theorem paidEntries (fs : List Frame) (z : Leaf) (g : Nat) (ready : 36*fs.length ≤ g) :
    let body := join (leaf z) (later (resume fs))
    Page.charge g 0 (build fs z).loads = Page.charge g (36*fs.length) body.loads := by
  have amount : (List.replicate (2*fs.length) 18).sum = 36*fs.length := by
    simp;omega
  simp only [composition,attach,Page.builderSpend]
  rw [ArgFlow.spliceBill _ _ g 0 (by simpa only [Nat.zero_add,amount] using ready),Nat.zero_add,amount]

theorem entryExhausted (fs : List Frame) (z : Leaf) (g : Nat) (low : g < 36*fs.length) :
    execute (build fs z) g = (14,18*(g/18+1),[18*(g/18+1)]) := by
  have amount : (List.replicate (g/18) 18).sum+18 = 18*(g/18+1) := by simp;omega
  rw [←amount]
  apply budgetPrefix (List.replicate (g/18) 18)
    (List.replicate (2*fs.length-(g/18+1)) 18 ++ (join (leaf z) (later (resume fs))).loads)
  · rw [composition]
    simp only [attach]
    have part := replicateAppend (g/18) (2*fs.length-(g/18+1)+1)
    rw [show g/18+(2*fs.length-(g/18+1)+1)=2*fs.length by omega] at part
    rw [part,List.append_assoc,List.replicate_succ,List.cons_append]
  · simp;omega
  · omega

def opcode : Nat → List Nat
  | 2 => [219,48] | 3 => [219,49] | 4 => [219,50]
  | 5 => [220] | 6 => [221] | 7 => [227,8] | 8 => [227,9]
  | _ => []

def ending : Leaf → List Nat
  | .normal a =>
    (if a.op < 4 then [] else [112+a.bit.toNat]) ++ opcode a.op ++ [121]
  | .failed op null => (if null then [109] else []) ++ opcode op ++ [121]

def lastOp : List Nat → Option Nat
  | [219,48,121] => some 2 | [219,49,121] => some 3 | [219,50,121] => some 4
  | [220,121] => some 5 | [221,121] => some 6
  | [227,8,121] => some 7 | [227,9,121] => some 8
  | _ => none

def terminal (bs : List Nat) : Option Leaf := do
  match bs with
  | h::tail =>
    if h = 109 || h = 112 || h = 113 then
      let op ← lastOp tail
      guard (op ≥ 4)
      return if h = 109 then .failed op true else .normal ⟨op,h == 113⟩
    else
      let op ← lastOp bs
      return if op < 4 then .normal ⟨op,false⟩ else .failed op false
  | [] => none

def eligible : Leaf → Prop
  | .normal a => valid a
  | .failed n _ => 4 ≤ n ∧ n ≤ 8

theorem terminalRoundtrip (z : Leaf) (h : eligible z) : terminal (ending z) = some z := by
  cases z with
  | normal a =>
    rcases a with ⟨k,b⟩
    simp only [eligible,valid] at h
    have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases this with h'|h'|h'|h'|h'|h'|h' <;> subst k <;> cases b <;>
      first | decide | simp at h
  | failed k b =>
    simp only [eligible] at h
    have : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases this with h'|h'|h'|h'|h' <;> subst k <;> cases b <;> decide

def control (a : Frame) := if a.call then 216 else 217

def wire : List Frame → Leaf → List Nat
  | [],z => ending z
  | f::fs,z =>
    let body := wire fs z
    (144 + body.length)::(body ++ control f :: ending (.normal f.guard))

def fits : List Frame → Leaf → Prop
  | [],z => eligible z
  | f::fs,z => valid f.guard ∧ 1 ≤ (wire fs z).length ∧ (wire fs z).length ≤ 15 ∧ fits fs z

def parse : Nat → List Nat → Option (List Frame × Leaf)
  | 0,bs => (terminal bs).map ([],·)
  | _+1,[] => none
  | n+1,h::bs => do
    guard (145 ≤ h && h ≤ 159)
    let (fs,z) ← parse n (bs.take (h-144))
    let op::tail := bs.drop (h-144) | none
    guard (op = 216 || op = 217)
    let .normal a ← terminal tail | none
    return (⟨op == 216,a⟩::fs,z)

theorem wireRoundtrip (fs : List Frame) (z : Leaf) (h : fits fs z) :
    parse fs.length (wire fs z) = some (fs,z) := by
  induction fs with
  | nil => simp [parse,wire,terminalRoundtrip z h]
  | cons f fs ih =>
    obtain ⟨vf,lo,hi,ok⟩ := h
    have fit : (decide (145 ≤ 144+(wire fs z).length) && decide (144+(wire fs z).length ≤ 159)) = true := by
      simp;omega
    simp only [List.length_cons,wire,parse,fit,Nat.add_sub_cancel_left,List.take_left,List.drop_left,ih ok]
    rcases f with ⟨b,a⟩
    have t := terminalRoundtrip (.normal a) vf
    cases b <;> simp [control,guard,t]

end Machine.Flow

#print axioms Machine.Flow.branchRange
#print axioms Machine.Flow.directFees
#print axioms Machine.Flow.directStack
#print axioms Machine.Flow.shortAlt
#print axioms Machine.Flow.joinAssoc
#print axioms Machine.Flow.joinRight
#print axioms Machine.Flow.joined
#print axioms Machine.Flow.attachJoin
#print axioms Machine.Flow.replicateAppend
#print axioms Machine.Flow.attachAdd
#print axioms Machine.Flow.costEntry
#print axioms Machine.Flow.reverseSlots
#print axioms Machine.Flow.pushed
#print axioms Machine.Flow.composition
#print axioms Machine.Flow.descent
#print axioms Machine.Flow.nested
#print axioms Machine.Flow.throughJump
#print axioms Machine.Flow.throughCall
#print axioms Machine.Flow.skipFrame
#print axioms Machine.Flow.leaveFrames
#print axioms Machine.Flow.leavePrefix
#print axioms Machine.Flow.callOrJump
#print axioms Machine.Flow.earlyAlt
#print axioms Machine.Flow.beforeAlt
#print axioms Machine.Flow.terminalAlt
#print axioms Machine.Flow.visits
#print axioms Machine.Flow.finishes
#print axioms Machine.Flow.normalCodes
#print axioms Machine.Flow.alternative
#print axioms Machine.Flow.dropSuffix
#print axioms Machine.Flow.exactFrames
#print axioms Machine.Flow.partialFrames
#print axioms Machine.Flow.placement
#print axioms Machine.Flow.opCost
#print axioms Machine.Flow.correspondence
#print axioms Machine.Flow.failedOp
#print axioms Machine.Flow.failure
#print axioms Machine.Flow.failureAmount
#print axioms Machine.Flow.reduction
#print axioms Machine.Flow.traceBudget
#print axioms Machine.Flow.funded
#print axioms Machine.Flow.shortBudget
#print axioms Machine.Flow.commitEnabled
#print axioms Machine.Flow.failedCommit
#print axioms Machine.Flow.budgetPrefix
#print axioms Machine.Flow.paidEntries
#print axioms Machine.Flow.entryExhausted
#print axioms Machine.Flow.terminalRoundtrip
#print axioms Machine.Flow.wireRoundtrip

namespace Machine.Credit

-- Prefix instructions use purchased limit zero and explicit credit.
-- After the prefix, only the paid total changes. A fault can retain
-- a previous snapshot but never converts remaining credit to a limit.
structure Exit where
  code : Nat
  spent : Nat
  credit : Nat
  budget : Nat
  saved : Nat
  stack : List Nat
  deriving Repr, DecidableEq

def refused (s : State) : Exit :=
  ⟨14,s.used,s.credit,s.budget,s.saved,[s.used]⟩

def settleBody (s : State) (body : Flow.Trail) : Exit :=
  let (code,n,xs) := Flow.execute body (s.budget-s.used)
  ⟨code,s.used+n,s.credit,s.budget,
   if code ≤ 1 then 1 else s.saved,
   if code = 14 then [s.used+n] else xs⟩

def dispatch (s : State) (m : Nat) (ops : List Nat) (body : Flow.Trail) :=
  let (t,ok) := execute m s ops
  if ok then settleBody t body else refused t

def creditRun (c m : Nat) (ops : List Nat) (fs : List Flow.Frame) (z : Flow.Leaf) :=
  dispatch ⟨c,c,0,0⟩ m ops (Flow.build fs z)

theorem bodyReady (s : State) (body : Flow.Trail) (h : s.used+body.loads.sum ≤ s.budget)
    (code : body.code ≠ 14) :
    settleBody s body =
      ⟨body.code,s.used+body.loads.sum,s.credit,s.budget,
        if body.code ≤ 1 then 1 else s.saved,body.stack⟩ := by
  simp [settleBody,Flow.funded body (s.budget-s.used) (by omega),code]

theorem bodyShort (s : State) (body : Flow.Trail) (paidSoFar : s.used ≤ s.budget)
    (h : s.budget < s.used+body.loads.sum) :
    ∃ a k b, body.loads = a ++ k :: b ∧ s.used+a.sum ≤ s.budget ∧
      s.budget < s.used+a.sum+k ∧
      settleBody s body = refused {s with used := s.used+a.sum+k} := by
  obtain ⟨a,k,b,l,x,y,r⟩ := Flow.shortBudget body (s.budget-s.used) (by omega)
  exact ⟨a,k,b,l,by omega,by omega,by simp [settleBody,r,refused,Nat.add_assoc]⟩

theorem appendDispatch (s : State) (m : Nat) (xs ys : List Nat) (body : Flow.Trail) :
    dispatch s m (xs++ys) body =
      let (t,ok) := execute m s xs
      if ok then dispatch t m ys body else refused t := by
  unfold dispatch
  rw [append]
  cases execute m s xs with
  | mk t ok => cases ok <;> rfl

theorem unpayable (s : State) (m : Nat) (k : Nat) (xs : List Nat) (body : Flow.Trail)
    (h : allowed m s k = false) :
    dispatch s m (k::xs) body = refused {s with used := s.used+26} := by
  rw [dispatch,rejected k m s xs h];rfl

theorem advance (s : State) (m : Nat) (k : Nat) (xs : List Nat) (body : Flow.Trail)
    (h : allowed m s k) :
    dispatch s m (k::xs) body = dispatch (update m s k) m xs body := by
  simp only [dispatch,execute,h,ite_true]

theorem creditAccept (s : State) (m : Nat) (xs : List Nat) (body : Flow.Trail)
    (h : s.budget ≤ m) (funded : s.used+26 ≤ s.budget) :
    dispatch s m (0::xs) body = dispatch ⟨m,0,s.saved,s.used+26⟩ m xs body := by
  exact advance s m 0 xs body ((acceptance m s h).mpr funded)

theorem creditCommit (s : State) (m : Nat) (xs : List Nat) (body : Flow.Trail)
    (funded : s.used+26 ≤ s.budget) :
    dispatch s m (1::xs) body = dispatch {s with used := s.used+26,saved := 1} m xs body := by
  apply advance s m 1
  simp [allowed,pay,limit,funded]

theorem creditSet (s : State) (m n : Nat) (xs : List Nat) (body : Flow.Trail)
    (h : s.budget ≤ m) (funded : s.used+26 ≤ s.budget) (enough : s.used+26 ≤ n) :
    dispatch s m ((n+2)::xs) body = dispatch ⟨min n m,0,s.saved,s.used+26⟩ m xs body := by
  rw [advance s m _ xs body ((setGuard n m s h).mpr ⟨funded,enough⟩)]
  simp [update,requested,left,snapshot]

theorem lowSet (s : State) (m n : Nat) (xs : List Nat) (body : Flow.Trail)
    (h : s.budget ≤ m) (low : n < s.used+26) :
    dispatch s m ((n+2)::xs) body = refused {s with used := s.used+26} := by
  apply unpayable
  rw [Bool.eq_false_iff,ne_eq,setGuard _ _ _ h]
  omega

theorem priorTooSmall (s : State) (m k : Nat) (xs : List Nat) (body : Flow.Trail)
    (low : s.budget < s.used+26) :
    dispatch s m (k::xs) body = refused {s with used := s.used+26} := by
  apply unpayable
  rw [Bool.eq_false_iff,ne_eq,paid]
  omega

theorem allSaved (xs : List Nat) (s : State) (m : Nat) (ok : (execute m s xs).2) :
    (execute m s xs).1.saved = if xs.contains 1 then 1 else s.saved := by
  induction xs generalizing s with
  | nil => rfl
  | cons k ks ih =>
    by_cases h : allowed m s k
    · simp [execute,h] at ok ⊢
      rw [ih _ ok]
      by_cases eq : k = 1 <;> simp [update,snapshot,eq] <;> grind
    · simp [execute,h] at ok

theorem deniedBody (s : State) (m : Nat) (ops : List Nat) (body : Flow.Trail)
    (denied : (execute m s ops).2 = false) :
    dispatch s m ops body = refused (execute m s ops).1 := by
  simp [dispatch,denied]

theorem paidBody (s : State) (m : Nat) (ops : List Nat) (body : Flow.Trail)
    (ok : (execute m s ops).2) :
    dispatch s m ops body = settleBody (execute m s ops).1 body := by
  simp [dispatch,ok]

theorem exitFields (s : State) (m : Nat) (ops : List Nat) (body : Flow.Trail) :
    let t := (execute m s ops).1
    let r := dispatch s m ops body
    r.budget = t.budget ∧ r.credit = t.credit := by
  simp only [dispatch]
  cases execute m s ops with
  | mk t h => cases h <;> exact ⟨rfl,rfl⟩

theorem clearedByPrefix (s : State) (m : Nat) (ops : List Nat) (body : Flow.Trail)
    (ok : (execute m s ops).2) :
    (dispatch s m ops body).credit = if ops.all (· == 1) then s.credit else 0 := by
  exact (exitFields s m ops body).2.trans (creditRule ops s m ok)

theorem successfulBill (s : State) (m : Nat) (ops : List Nat) (body : Flow.Trail)
    (ok : (execute m s ops).2)
    (bill : s.used + 26*ops.length + body.loads.sum ≤ (execute m s ops).1.budget)
    (valid : body.code ≠ 14) :
    let r := dispatch s m ops body
    r.spent = s.used + 26*ops.length + body.loads.sum ∧ r.code = body.code ∧ r.stack = body.stack ∧
    r.saved = if body.code ≤ 1 ∨ ops.contains 1 then 1 else s.saved := by
  rw [paidBody _ _ _ _ ok,bodyReady _ _ (by rw [counted ops s m ok];exact bill) valid]
  simp only [counted ops s m ok,allSaved ops s m ok]
  split <;> simp_all <;> grind

theorem approvedReturn (s : State) (m : Nat) (ops : List Nat) (fs : List Flow.Frame) (a : Flow.Guard)
    (ok : (execute m s ops).2)
    (bill : s.used + 26*ops.length + (Flow.build fs (.normal a)).loads.sum ≤ (execute m s ops).1.budget) :
    (dispatch s m ops (Flow.build fs (.normal a))).saved = 1 := by
  have h := Flow.normalCodes fs a
  rw [(successfulBill _ _ _ _ ok bill (by omega)).2.2.2,ite_eq_left (.inl h)]

theorem failedReturn (s : State) (m : Nat) (ops : List Nat) (fs : List Flow.Frame) (k : Nat) (n : Bool)
    (ok : (execute m s ops).2)
    (bill : s.used + 26*ops.length + (Flow.build fs (.failed k n)).loads.sum ≤ (execute m s ops).1.budget) :
    (dispatch s m ops (Flow.build fs (.failed k n))).saved = if ops.contains 1 then 1 else s.saved := by
  have h : (Flow.build fs (.failed k n)).code = if n then 7 else 2 := by
    rw [Flow.failure];rfl
  rw [(successfulBill _ _ _ _ ok bill (by rw [h];split <;> decide)).2.2.2,h]
  cases n <;> simp

theorem exhaustedBody (s : State) (m : Nat) (ops : List Nat) (body : Flow.Trail)
    (cap : s.budget ≤ m) (initial : s.used ≤ s.budget)
    (ok : (execute m s ops).2)
    (bill : (execute m s ops).1.budget < s.used + 26*ops.length + body.loads.sum) :
    let r := dispatch s m ops body
    ∃ a k b, body.loads = a++k::b ∧
      s.used + 26*ops.length + a.sum ≤ r.budget ∧ r.budget < r.spent ∧
      r.spent = s.used + 26*ops.length + a.sum + k ∧ r.code = 14 ∧ r.stack = [r.spent] ∧
      r.saved = if ops.contains 1 then 1 else s.saved := by
  have enough := (preserved ops s m cap initial).2 ok
  rw [←counted ops s m ok] at bill
  obtain ⟨a,k,b,shape,lo,hi,e⟩ := bodyShort _ _ enough bill
  rw [paidBody _ _ _ _ ok,e,←counted ops s m ok]
  exact ⟨a,k,b,shape,lo,hi,rfl,rfl,rfl,allSaved ops s m ok⟩

theorem compositionFields (s : State) (m : Nat) (ops : List Nat) (body : Flow.Trail)
    (cap : s.budget ≤ m) :
    let r := dispatch s m ops body
    let g := meterRun m (fields s) ops
    r.credit = g.1.credit ∧ r.budget = g.1.base ∧
      (g.1.remaining < body.loads.sum ↔ r.budget < (execute m s ops).1.used + body.loads.sum) := by
  rw [meterTrace _ _ _ cap]
  obtain ⟨h,c⟩ := exitFields s m ops body
  simp only [fields,h,c]
  refine ⟨trivial,trivial,?_⟩
  omega

theorem withBody (s : State) (body : Flow.Trail) :
    ∃ g ∈ Digests.witnesses (Flow.meter body),
      let (k,n,xs) := Flow.execute body g
      settleBody s body =
        ⟨k,s.used+n,s.credit,s.budget,if k ≤ 1 then 1 else s.saved,
          if k = 14 then [s.used+n] else xs⟩ := by
  obtain ⟨g,m,_,e⟩ := Flow.traceBudget body (s.budget-s.used)
  exact ⟨g,m,by rw [settleBody,e]⟩

-- Use a trailing throw after GAS setup as an observable probe of the
-- two prefix instructions. This preserves saved instead of forcing it.
def probe (a b c m : Nat) := run a b 1 c m

def fromProbe (q : Receipt) (body : Flow.Trail) : Exit :=
  let (code,n,values) := q
  match values with
  | [saved,c,budget,_] =>
    if n ≤ 52 then ⟨code,n,c,budget,saved,[n]⟩
    else settleBody ⟨budget,c,saved,52⟩ body
  | _ => ⟨0,0,0,0,0,[]⟩

theorem probeShape (a b c m : Nat) (body : Flow.Trail) :
    fromProbe (probe a b c m) body = dispatch ⟨c,c,0,0⟩ m [a,b] body := by
  have count := counted [a,b] ⟨c,c,0,0⟩ m
  have small : (execute m ⟨c,c,0,0⟩ [a,b]).1.used ≤ 52 := by
    simp [execute]
    split <;> simp [update]
    split <;> simp
  unfold probe run dispatch
  cases h : execute m ⟨c,c,0,0⟩ [a,b] with
  | mk t ok =>
    rw [h] at count small
    cases ok
    · simp [report,fromProbe,refused,small]
    rcases t with ⟨g,left,saved,n⟩
    simp at count
    subst n
    by_cases short : g < 78 <;> by_cases under : g < 128 <;> simp [report,fromProbe,short,under]

theorem twoPrefix (a b c m : Nat) (fs : List Flow.Frame) (z : Flow.Leaf) :
    creditRun c m [a,b] fs z = fromProbe (probe a b c m) (Flow.build fs z) :=
  (probeShape _ _ _ _ _).symm

theorem probeDenial (a b c m : Nat) (h : (execute m ⟨c,c,0,0⟩ [a,b]).2 = false) :
    (probe a b c m).1 = 14 := by simp [probe,run,h,report]

theorem twoEntries (a b c m : Nat) (fs : List Flow.Frame) (z : Flow.Leaf)
    (low : c < 26) : creditRun c m [a,b] fs z = ⟨14,26,c,c,0,[26]⟩ := by
  exact priorTooSmall ⟨c,c,0,0⟩ m a [b] (Flow.build fs z) low

theorem deniedAccept (c m : Nat) (fs : List Flow.Frame) (z : Flow.Leaf)
    (lo : 26 ≤ c) (hi : c < 52) :
    creditRun c m [1,0] fs z = ⟨14,52,c,c,1,[52]⟩ := by
  rw [creditRun,creditCommit _ _ _ _ lo]
  exact priorTooSmall ⟨c,c,1,26⟩ m 0 [] (Flow.build fs z) hi

theorem saveAccept (c m : Nat) (fs : List Flow.Frame) (z : Flow.Leaf)
    (h : c ≤ m) (funds : 52 ≤ c) :
    creditRun c m [1,0] fs z =
      settleBody ⟨m,0,1,52⟩ (Flow.build fs z) := by
  rw [creditRun,creditCommit _ _ _ _ (show 26 ≤ c by omega),creditAccept _ _ _ _ h funds]
  rfl

theorem acceptSave (c m : Nat) (fs : List Flow.Frame) (z : Flow.Leaf)
    (h : c ≤ m) (lo : 26 ≤ c) (funds : 52 ≤ m) :
    creditRun c m [0,1] fs z =
      settleBody ⟨m,0,1,52⟩ (Flow.build fs z) := by
  rw [creditRun,creditAccept _ _ _ _ h lo,creditCommit _ _ _ _ funds]
  rfl

theorem commuteReady (c m : Nat) (fs : List Flow.Frame) (z : Flow.Leaf)
    (h : c ≤ m) (funds : 52 ≤ c) :
    creditRun c m [0,1] fs z = creditRun c m [1,0] fs z := by
  rw [saveAccept c m fs z h funds,acceptSave c m fs z h (by omega) (by omega)]

theorem orderMatters (c m : Nat) (fs : List Flow.Frame) (z : Flow.Leaf)
    (h : 52 ≤ m) (lo : 26 ≤ c) (hi : c < 52) :
    creditRun c m [0,1] fs z ≠ creditRun c m [1,0] fs z := by
  rw [acceptSave c m fs z (by omega) lo h,deniedAccept c m fs z lo hi]
  intro e
  have := congrArg Exit.credit e
  change 0 = c at this
  omega

theorem paySet (c m n : Nat) (fs : List Flow.Frame) (z : Flow.Leaf)
    (h : c ≤ m) (lo : 26 ≤ c) (funds : 52 ≤ m) (req : 52 ≤ n) :
    creditRun c m [0,n+2] fs z =
      settleBody ⟨min n m,0,0,52⟩ (Flow.build fs z) := by
  rw [creditRun,creditAccept _ _ _ _ h lo,creditSet _ _ _ _ _ (Nat.le_refl m) funds req]
  rfl

theorem setDenied (c m n : Nat) (fs : List Flow.Frame) (z : Flow.Leaf)
    (h : c ≤ m) (lo : 26 ≤ c) (low : n < 52) :
    creditRun c m [0,n+2] fs z = ⟨14,52,0,m,0,[52]⟩ := by
  rw [creditRun,creditAccept _ _ _ _ h lo,lowSet _ _ _ _ _ (Nat.le_refl m) low]
  rfl

theorem saveSetDenied (c m n : Nat) (fs : List Flow.Frame) (z : Flow.Leaf)
    (h : c ≤ m) (lo : 26 ≤ c) (low : n < 52) :
    creditRun c m [1,n+2] fs z = ⟨14,52,c,c,1,[52]⟩ := by
  rw [creditRun,creditCommit _ _ _ _ lo,lowSet _ _ _ _ _ h low]
  rfl

theorem cappedOffer (c m n : Nat) (fs : List Flow.Frame) (z : Flow.Leaf)
    (h : c ≤ m) (lo : 26 ≤ c) (funds : 52 ≤ m) (req : m ≤ n) :
    creditRun c m [0,n+2] fs z = creditRun c m [0,0] fs z := by
  rw [paySet _ _ _ _ _ h lo funds (by omega),Nat.min_eq_right req]
  rw [creditRun,creditAccept _ _ _ _ h lo,creditAccept _ _ _ _ (Nat.le_refl m) funds]
  rfl

theorem saveError (c m : Nat) (fs : List Flow.Frame) (k : Nat) (n : Bool)
    (h : c ≤ m) (lo : 26 ≤ c) (funds : 52 ≤ m) :
    (creditRun c m [0,1] fs (.failed k n)).saved = 1 := by
  rw [acceptSave _ _ _ _ h lo funds]
  simp [settleBody]

theorem paidError (c m : Nat) (fs : List Flow.Frame) (k : Nat) (n : Bool)
    (h : c ≤ m) (lo : 26 ≤ c)
    (funds : 52 + 36*fs.length + (if n then 18 else 0) + Flow.width k + 50 ≤ m) :
    creditRun c m [0,1] fs (.failed k n) =
      ⟨if n then 7 else 2,52 + 36*fs.length + (if n then 18 else 0) + Flow.width k + 50,
         0,m,1,[0]⟩ := by
  rw [acceptSave _ _ _ _ h lo (by omega),bodyReady]
  · rw [Flow.failureAmount,Flow.failure]
    cases n <;> simp [Flow.attach,Flow.leaf,Nat.add_assoc]
  · rw [Flow.failureAmount]
    simpa [Nat.add_assoc] using funds
  · rw [Flow.failure]
    cases n <;> simp [Flow.attach,Flow.leaf]

theorem overAtEntry (c m : Nat) (fs : List Flow.Frame) (z : Flow.Leaf)
    (h : c ≤ m) (lo : 26 ≤ c) (funds : 52 ≤ m) (short : m < 52 + 36*fs.length) :
    let n := 52+18*((m-52)/18+1)
    creditRun c m [0,1] fs z = ⟨14,n,0,m,1,[n]⟩ := by
  rw [acceptSave _ _ _ _ h lo funds]
  simp [settleBody,Flow.entryExhausted fs z (m-52) (by omega)]

theorem exhaustedError (c m : Nat) (fs : List Flow.Frame) (k : Nat) (b : Bool)
    (h : c ≤ m) (lo : 26 ≤ c) (funds : 52 ≤ m)
    (low : m < 52+36*fs.length+(if b then 18 else 0)+Flow.width k+50) :
    let r := creditRun c m [0,1] fs (.failed k b)
    r.code = 14 ∧ r.saved = 1 ∧ m < r.spent ∧ r.stack = [r.spent] := by
  rw [acceptSave _ _ _ _ h lo funds]
  obtain ⟨a,n,l,_,_,upper,failed⟩ := bodyShort ⟨m,0,1,52⟩ (Flow.build fs (.failed k b))
    funds (by rw [Flow.failureAmount];simpa [Nat.add_assoc] using low)
  rw [failed]
  exact ⟨rfl,rfl,upper,rfl⟩

theorem readyIff (s : State) (x : Flow.Trail) (h : s.used ≤ s.budget) :
    (settleBody s x).spent ≤ s.budget ↔ s.used + x.loads.sum ≤ s.budget := by
  by_cases ok : s.used + x.loads.sum ≤ s.budget
  · simp [settleBody,Flow.funded x (s.budget-s.used) (by omega),ok]
  obtain ⟨_,_,_,_,_,hi,e⟩ := bodyShort s x h (by omega)
  rw [e]
  exact iff_of_false (Nat.not_le.mpr hi) ok

theorem fullCharge (s : State) (x : Flow.Trail) (h : s.used ≤ s.budget)
    (code : x.code ≠ 14) :
    (settleBody s x).code ≠ 14 ↔ s.used + x.loads.sum ≤ s.budget := by
  by_cases ok : s.used + x.loads.sum ≤ s.budget
  · rw [bodyReady s x ok code]
    exact iff_of_true code ok
  obtain ⟨_,_,_,_,_,_,e⟩ := bodyShort s x h (by omega)
  rw [e]
  exact iff_of_false (by simp [refused]) ok

theorem enoughAfterAcceptance (c m : Nat) (fs : List Flow.Frame) (a : Flow.Guard)
    (h : c ≤ m) (lo : 26 ≤ c) (funds : 52 ≤ m) :
    (creditRun c m [0,1] fs (.normal a)).code ≠ 14 ↔
      52+(Flow.build fs (.normal a)).loads.sum ≤ m := by
  rw [acceptSave _ _ _ _ h lo funds]
  exact fullCharge _ _ funds (by have := Flow.normalCodes fs a;omega)

theorem withoutPurchase (c m : Nat) (fs : List Flow.Frame) (z : Flow.Leaf) (funds : 52 ≤ c) :
    creditRun c m [1,1] fs z = settleBody ⟨c,c,1,52⟩ (Flow.build fs z) := by
  rw [creditRun,creditCommit _ _ _ _ (show 26 ≤ c by omega),creditCommit _ _ _ _ funds]
  rfl

theorem acceptFirst (c m : Nat) (fs : List Flow.Frame) (z : Flow.Leaf)
    (h : c ≤ m) (lo : 26 ≤ c) (funds : 52 ≤ m) :
    creditRun c m [0,0] fs z = settleBody ⟨m,0,0,52⟩ (Flow.build fs z) := by
  rw [creditRun,creditAccept _ _ _ _ h lo,creditAccept _ _ _ _ (Nat.le_refl m) funds]
  rfl

theorem noSnapshotFailure (c m : Nat) (fs : List Flow.Frame) (k : Nat) (n : Bool)
    (h : c ≤ m) (lo : 26 ≤ c) (funds : 52 ≤ m) :
    (creditRun c m [0,0] fs (.failed k n)).saved = 0 := by
  rw [acceptFirst _ _ _ _ h lo funds]
  rw [Flow.failure]
  cases n <;> simp [settleBody,Flow.execute,Flow.attach,Flow.leaf] <;> split <;> simp

theorem snapshotChangesReceipt (c m : Nat) (fs : List Flow.Frame) (k : Nat) (n : Bool)
    (h : c ≤ m) (lo : 26 ≤ c) (funds : 52 ≤ m) :
    creditRun c m [0,0] fs (.failed k n) ≠ creditRun c m [0,1] fs (.failed k n) := by
  intro e
  have q := congrArg Exit.saved e
  rw [noSnapshotFailure _ _ _ _ _ h lo funds,saveError _ _ _ _ _ h lo funds] at q
  contradiction

theorem acceptedError (c m : Nat) (fs : List Flow.Frame) (k : Nat) (b : Bool)
    (h : c ≤ m) (lo : 26 ≤ c) (funds : 52 ≤ m) :
    let x := creditRun c m [0,0] fs (.failed k b)
    let y := creditRun c m [0,1] fs (.failed k b)
    {x with saved := 1} = y := by
  rw [acceptFirst _ _ _ _ h lo funds,acceptSave _ _ _ _ h lo funds]
  simp [settleBody]

theorem creditOnlyDifference (c m : Nat) (fs : List Flow.Frame) (z : Flow.Leaf)
    (lo : 52 ≤ c) :
    let x := creditRun c m [1,1] fs z
    let y := creditRun c c [0,1] fs z
    {x with credit := 0} = y := by
  rw [withoutPurchase _ _ _ _ lo,acceptSave _ _ _ _ (Nat.le_refl c) (by omega) lo]
  simp [settleBody]

theorem equalFunds (c m n : Nat) (fs : List Flow.Frame) (z : Flow.Leaf)
    (h : c ≤ m) (lo : 26 ≤ c) (funds : 52 ≤ m) (req : 52 ≤ n) :
    creditRun c m [0,n+2] fs z =
      creditRun 26 (min n m) [0,0] fs z := by
  rw [paySet _ _ _ _ _ h lo funds req,acceptFirst _ _ _ _ (by omega) (by omega) (by omega)]

theorem exactNormal (c m : Nat) (fs : List Flow.Frame) (a : Flow.Guard)
    (h : c ≤ m) (lo : 26 ≤ c)
    (bill : 52+(Flow.build fs (.normal a)).loads.sum ≤ m) :
    let body := Flow.build fs (.normal a)
    creditRun c m [0,0] fs (.normal a) =
      ⟨body.code,52+body.loads.sum,0,m,1,body.stack⟩ := by
  have r := Flow.normalCodes fs a
  rw [acceptFirst _ _ _ _ h lo (by omega),bodyReady _ _ bill (by omega)]
  simp [r]

theorem shortNormal (c m : Nat) (fs : List Flow.Frame) (a : Flow.Guard)
    (h : c ≤ m) (lo : 26 ≤ c) (funds : 52 ≤ m)
    (bill : m < 52+(Flow.build fs (.normal a)).loads.sum) :
    let q := creditRun c m [0,0] fs (.normal a)
    q.code = 14 ∧ q.saved = 0 ∧ q.spent > m ∧ q.stack = [q.spent] := by
  rw [acceptFirst _ _ _ _ h lo funds]
  obtain ⟨_,_,_,_,_,hi,e⟩ := bodyShort ⟨m,0,0,52⟩ _ funds bill
  rw [e]
  exact ⟨rfl,rfl,hi,rfl⟩

end Machine.Credit

#print axioms Machine.Credit.bodyReady
#print axioms Machine.Credit.bodyShort
#print axioms Machine.Credit.appendDispatch
#print axioms Machine.Credit.unpayable
#print axioms Machine.Credit.advance
#print axioms Machine.Credit.creditAccept
#print axioms Machine.Credit.creditCommit
#print axioms Machine.Credit.creditSet
#print axioms Machine.Credit.lowSet
#print axioms Machine.Credit.priorTooSmall
#print axioms Machine.Credit.allSaved
#print axioms Machine.Credit.deniedBody
#print axioms Machine.Credit.paidBody
#print axioms Machine.Credit.exitFields
#print axioms Machine.Credit.clearedByPrefix
#print axioms Machine.Credit.successfulBill
#print axioms Machine.Credit.approvedReturn
#print axioms Machine.Credit.failedReturn
#print axioms Machine.Credit.exhaustedBody
#print axioms Machine.Credit.compositionFields
#print axioms Machine.Credit.withBody
#print axioms Machine.Credit.probeShape
#print axioms Machine.Credit.twoPrefix
#print axioms Machine.Credit.probeDenial
#print axioms Machine.Credit.twoEntries
#print axioms Machine.Credit.deniedAccept
#print axioms Machine.Credit.saveAccept
#print axioms Machine.Credit.acceptSave
#print axioms Machine.Credit.commuteReady
#print axioms Machine.Credit.orderMatters
#print axioms Machine.Credit.paySet
#print axioms Machine.Credit.setDenied
#print axioms Machine.Credit.saveSetDenied
#print axioms Machine.Credit.cappedOffer
#print axioms Machine.Credit.saveError
#print axioms Machine.Credit.paidError
#print axioms Machine.Credit.overAtEntry
#print axioms Machine.Credit.exhaustedError
#print axioms Machine.Credit.readyIff
#print axioms Machine.Credit.fullCharge
#print axioms Machine.Credit.enoughAfterAcceptance
#print axioms Machine.Credit.withoutPurchase
#print axioms Machine.Credit.acceptFirst
#print axioms Machine.Credit.noSnapshotFailure
#print axioms Machine.Credit.snapshotChangesReceipt
#print axioms Machine.Credit.acceptedError
#print axioms Machine.Credit.creditOnlyDifference
#print axioms Machine.Credit.equalFunds
#print axioms Machine.Credit.exactNormal
#print axioms Machine.Credit.shortNormal

namespace Machine.Digests

-- Public API stack shapes. Every selector below denotes an existing
-- fixture. Integers, nulls, slices, cells, builders and pairs are tags.
inductive Slot where
  | int | null | slice | cell | builder | pair
  deriving DecidableEq, Repr

def slotId : Slot → Nat
  | .int => 0 | .null => 1 | .slice => 2 | .cell => 3 | .builder => 4 | .pair => 5

def selectors : Nat → List Profile
  | 0 => (List.range 10).flatMap fun k =>
      let width := [1,6,6,6,4,4,4,5,4,1][k]?.getD 0
      ((List.range (if k = 9 then 16 else 1)).flatMap fun s =>
        (List.range width).map fun x => .digest k s x 0) ++
        if k = 0 then [] else [.digest k 0 0 1,.digest k 0 0 2]
  | 1 => (List.range 18).flatMap fun k =>
      let tags := if k = 3 then [0,1,3,4,5] else if k = 12 then [0]
        else if k = 10 ∨ k = 16 then [0,1,2,4,5]
        else if k < 6 then List.range 6 else [0,1,4,5]
      tags.map (Profile.signature k)
  | 2 => (List.range 24).flatMap fun k =>
      let tags := if [9,18,23].contains k then [0]
        else if [6,10,15,19].contains k then [0,2,3] else List.range 4
      tags.map (Profile.pairing k)
  | 3 => (List.range 7).flatMap fun k => (List.range 3).map (Profile.extension k)
  | _ => []

def family : Profile → Nat
  | .digest .. => 0 | .signature .. => 1 | .pairing .. => 2 | .extension .. => 3

def key : Profile → List Nat
  | .digest k s x t => [2041,k,s,x,t]
  | .signature k t => [2042,k,t]
  | .pairing k t => [2043,k,t]
  | .extension k t => [2044,k,t]

def decodeKey : List Nat → Option Profile
  | [2041,k,s,x,t] => some (.digest k s x t)
  | [2042,k,t] => some (.signature k t)
  | [2043,k,t] => some (.pairing k t)
  | [2044,k,t] => some (.extension k t)
  | _ => none

def registered (p : Profile) := p ∈ selectors (family p)

theorem selectorCount :
    (List.range 4).map (fun i => (selectors i).length) = [74,82,83,21] := by decide

theorem keyRoundtrip (p : Profile) : decodeKey (key p) = some p := by cases p <;> rfl

theorem keyUnique (p q : Profile) (h : key p = key q) : p = q := by
  simpa [keyRoundtrip] using congrArg decodeKey h

theorem familyBound (p : Profile) : family p < 4 := by cases p <;> simp [family]

def digestOperands (k s t : Nat) : List Slot :=
  if t = 1 then [] else if t = 2 then [.null] else
  match k with
  | 0 => []
  | 1 | 2 | 3 => [.int]
  | 4 | 7 => [.cell]
  | 9 => if s/2%2 = 1 then [.int,.slice,.slice]
    else if s/4%2 = 1 then [.slice,.slice,.int,.int] else [.slice,.slice,.int]
  | _ => [.slice]

def signatureArgs (k : Nat) : List Slot :=
  match PublicOps.op k with
  | 0 => [.int,.slice,.int]
  | 1 => [.slice,.slice,.int]
  | 2 => [.int,.int,.int,.int]
  | 4 => [.int,.slice,.slice]
  | 5 => [.slice,.slice,.slice]
  | 7 | 11 => [.int]
  | 12 => []
  | _ => [.int,.int]

def pairingArgs (k t : Nat) : List Slot :=
  match k with
  | 0 => [.slice,.slice,.slice]
  | 1 => if t = 1 then [.slice,.int] else [.slice,.slice,.int]
  | 2 => [.slice,.slice,.int,.slice,.slice]
  | 3 => [.slice,.slice,.slice,.slice,.int,.slice]
  | 22 => [.slice,.slice,.int]
  | 23 => []
  | _ => match (k-4)%9 with
    | 0 | 1 => [.slice,.slice]
    | 3 => [.slice,.int]
    | 4 => if t = 1 then [.slice,.int,.int] else [.slice,.int,.slice,.int,.int]
    | 5 => []
    | _ => [.slice]

def extensionArgs (k : Nat) : List Slot :=
  match k with
  | 0 => List.replicate 4 .cell
  | 1 => List.replicate 3 .cell
  | 2 => [.cell,.cell,.cell,.cell,.int]
  | 3 => [.int,.int,.cell,.cell]
  | 4 | 5 => List.replicate 8 .int
  | _ => [.int,.int,.cell,.int,.int]

def inputShape : Profile → List Slot
  | .digest k s _ t => digestOperands k s t
  | .signature k t => if t = 4 then [] else if t = 5 then
      (signatureArgs k).dropLast ++ [.null] else signatureArgs k
  | .pairing k t => if t = 2 then [] else if t = 3 then
      (pairingArgs k t).dropLast ++ [.null] else pairingArgs k t
  | .extension k t => if t = 2 then [] else extensionArgs k

def signatureReturns (k flag : Nat) :=
  (if k = 1 ∨ k = 2 then 3 else if k = 0 then 0 else 1) + (if flag = 0 then 0 else 1)

def successShape : Profile → List Slot
  | .digest k s _ _ =>
    if k ≤ 1 then [.int,.int] else if k ≠ 9 then [.int]
    else if s/2%2 = 1 then [.builder] else if s ≥ 8 then [.pair] else [.int]
  | .signature k t =>
    let stamp := PublicOps.layout k t
    List.replicate (signatureReturns (stamp[0]?.getD 0) (stamp[1]?.getD 0)) .int
  | .pairing k t => if PairingOps.kind k t < 3 then [.int] else [.slice]
  | .extension k _ => List.replicate (if k = 4 then 8 else 1) .int

def missing : Profile → Bool
  | .digest _ _ _ t => t == 1
  | .signature _ t => t == 4
  | .pairing _ t | .extension _ t => t == 2

def wrongType : Profile → Bool
  | .digest _ _ _ t => t == 2
  | .signature _ t => t == 5
  | .pairing _ t => t == 3
  | .extension .. => false

def classification (p : Profile) : Bool :=
  regular p && (inputShape p).length ≤ 8 && (successShape p).length ≤ 8 &&
    [0,2,5,7,9].contains (plan p).code &&
    (missing p == ((plan p).code == 2)) &&
    (wrongType p == ((plan p).code == 7)) &&
    (wrongType p == (inputShape p).contains .null) &&
    (!missing p || (inputShape p).isEmpty)

theorem allClassified (n : Nat) (lo : n < 4) : (selectors n).all classification := by
  have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases this with h|h|h|h <;> subst n <;> decide

theorem exactClass (p : Profile) (ok : registered p) : classification p := by
  exact List.all_eq_true.mp (allClassified _ (familyBound p)) p ok

theorem correctDomain (p : Profile) (ok : registered p) : regular p := by
  have h := exactClass p ok
  simp only [classification,Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1

theorem operandLength (p : Profile) (ok : registered p) : (inputShape p).length ≤ 8 := by
  have h := exactClass p ok
  simp only [classification,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.2

theorem outputLength (p : Profile) (ok : registered p) : (successShape p).length ≤ 8 := by
  have h := exactClass p ok
  simp only [classification,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1.1.1.2

theorem legalCodes (p : Profile) (ok : registered p) : (plan p).code ∈ [0,2,5,7,9] := by
  have h := exactClass p ok
  simp only [classification,Bool.and_eq_true,List.contains_iff_mem] at h
  exact h.1.1.1.1.2

theorem underflowTag (p : Profile) (ok : registered p) :
    missing p ↔ (plan p).code = 2 := by
  have h := exactClass p ok
  simp only [classification,Bool.and_eq_true] at h
  simpa using congrArg (· = true) (eq_of_beq h.1.1.1.2)

theorem nullTag (p : Profile) (ok : registered p) :
    Slot.null ∈ inputShape p ↔ (plan p).code = 7 := by
  have h := exactClass p ok
  simp only [classification,Bool.and_eq_true] at h
  have e := (eq_of_beq h.1.2).symm.trans (eq_of_beq h.1.1.2)
  simpa using congrArg (· = true) e

theorem emptyMissing (p : Profile) (ok : registered p) (h : missing p) :
    inputShape p = [] := by
  have e := exactClass p ok
  simpa [h] using (show (!missing p || (inputShape p).isEmpty) = true from
    (by simp only [classification,Bool.and_eq_true] at e;exact e.2))

-- Stack lists run bottom first. An underflow fixture must remain empty.
-- A successful fixture consumes exactly the supplied argument segment.
def permitted (p : Profile) (g : Nat) (xs : List Slot) :=
  registered p ∧ domain p g ∧ g ≤ cap p ∧ xs.length + (inputShape p).length ≤ 255 ∧
  (missing p → xs = [])

def decode (p : Profile) (slots : List Slot) : Option (List Slot) :=
  let k := slots.length-(inputShape p).length
  if slots.drop k = inputShape p then some (slots.take k) else none

def stackAt (p : Profile) (g : Nat) (xs : List Slot) :=
  let (code,amt,_) := observe p g
  (code,amt,if code = 0 then xs ++ successShape p else [.int])

def onStack (p : Profile) (g : Nat) (slots : List Slot) :=
  (decode p slots).map (stackAt p g)

theorem decodeArgs (p : Profile) (xs : List Slot) :
    decode p (xs ++ inputShape p) = some xs := by simp [decode]

theorem decodeIff (p : Profile) (slots xs : List Slot) :
    decode p slots = some xs ↔ slots = xs ++ inputShape p := by
  refine ⟨?_,fun e => by rw [e,decodeArgs]⟩
  unfold decode
  simp only
  split
  next e =>
    intro h
    have t := Option.some.inj h
    have q := List.take_append_drop (slots.length-(inputShape p).length) slots
    rw [t,e] at q
    exact q.symm
  simp

theorem prefixUnique (p : Profile) (slots xs ys : List Slot)
    (a : slots = xs ++ inputShape p) (b : slots = ys ++ inputShape p) : xs = ys := by
  have h := (decodeIff p slots xs).mpr a
  rw [(decodeIff p slots ys).mpr b] at h
  exact (Option.some.inj h).symm

theorem acceptsArgs (p : Profile) (g : Nat) (xs : List Slot) :
    onStack p g (xs ++ inputShape p) = some (stackAt p g xs) := by simp [onStack,decodeArgs]

theorem noOtherArgs (p : Profile) (g : Nat) (slots : List Slot) :
    onStack p g slots = none ↔ ¬ ∃ xs, slots = xs ++ inputShape p := by
  simp only [onStack,←decodeIff]
  cases decode p slots <;> simp

theorem successIff (p : Profile) (g : Nat) (xs : List Slot) :
    (stackAt p g xs).1 = 0 ↔ (plan p).code = 0 ∧ bill (plan p) ≤ g := by
  by_cases h : bill (plan p) ≤ g
  · simp [stackAt,master,completedBill _ _ h,h]
  obtain ⟨a,b,e⟩ := existsInterval _ _ (Nat.lt_of_not_ge h)
  simp [stackAt,master,stepCost _ _ _ _ e,h]

theorem successful (p : Profile) (g : Nat) (xs : List Slot)
    (ok : (plan p).code = 0) (funded : bill (plan p) ≤ g) :
    stackAt p g xs = (0,bill (plan p),xs ++ successShape p) := by
  simp [stackAt,master,completedBill _ _ funded,ok]

theorem apiError (p : Profile) (g : Nat) (xs : List Slot)
    (bad : (plan p).code ≠ 0) (funded : bill (plan p) ≤ g) :
    stackAt p g xs = ((plan p).code,bill (plan p),[.int]) := by
  simp [stackAt,master,completedBill _ _ funded,bad]

theorem overGas (p : Profile) (g : Nat) (xs : List Slot)
    (low : g < bill (plan p)) :
    ∃ a b, interval (plan p) g a b ∧ stackAt p g xs = (14,b,[.int]) := by
  obtain ⟨a,b,e⟩ := existsInterval _ _ low
  exact ⟨a,b,e,by simp [stackAt,master,stepCost _ _ _ _ e]⟩

theorem stackBudget (p : Profile) (g : Nat) (xs : List Slot) (ad : permitted p g xs) :
    ∃ b ∈ candidates p, permitted p b xs ∧ stackAt p b xs = stackAt p g xs := by
  obtain ⟨ok,valid,_,len,empty⟩ := ad
  obtain ⟨b,inSet,h⟩ := exhaustive p g valid
  obtain ⟨dom,amount⟩ := emittedBound p (correctDomain p ok) b inSet
  exact ⟨b,inSet,⟨ok,dom,amount,len,empty⟩,by rw [stackAt,stackAt,h]⟩

theorem inspectBudget (p : Profile) (xs : List Slot) (prop : Nat × Nat × List Slot → Prop)
    (sample : ∀ b ∈ candidates p, permitted p b xs → prop (stackAt p b xs))
    (g : Nat) (ad : permitted p g xs) : prop (stackAt p g xs) := by
  obtain ⟨b,k,allowed,e⟩ := stackBudget p g xs ad
  rw [←e]
  exact sample b k allowed

theorem stackCharge (p : Profile) (g : Nat) (xs : List Slot) :
    (stackAt p g xs).2.1 = (observe p g).2.1 := rfl

theorem opWidth (p : Profile) (g : Nat) (xs : List Slot) (ok : registered p) :
    (stackAt p g xs).2.1 ≤ cap p := by
  rw [stackCharge,master]
  exact noWrap _ _ _ (ceiling p (correctDomain p ok))

theorem preserveTail (p : Profile) (g : Nat) (xs : List Slot) (ok : (stackAt p g xs).1 = 0) :
    (stackAt p g xs).2.2.take xs.length = xs ∧
    (stackAt p g xs).2.2.drop xs.length = successShape p := by
  obtain ⟨e,paid⟩ := (successIff p g xs).mp ok
  simp [successful p g xs e paid]

theorem replaceOnFault (p : Profile) (g : Nat) (xs : List Slot)
    (bad : (stackAt p g xs).1 ≠ 0) : (stackAt p g xs).2.2 = [.int] := by
  simp only [stackAt] at bad ⊢
  simp [bad]

theorem noReorder (p : Profile) (g : Nat) (xs ys : List Slot)
    (ok : (stackAt p g xs).1 = 0) (h : stackAt p g xs = stackAt p g ys) : xs = ys := by
  obtain ⟨e,paid⟩ := (successIff p g xs).mp ok
  simpa [successful p g xs e paid,successful p g ys e paid] using h

theorem eraseOnFault (p : Profile) (g : Nat) (xs ys : List Slot)
    (bad : (stackAt p g xs).1 ≠ 0) : stackAt p g xs = stackAt p g ys := by
  simp only [stackAt] at bad ⊢
  simp [bad]

theorem arityDelta (p : Profile) (g : Nat) (xs : List Slot) (ok : (stackAt p g xs).1 = 0) :
    (stackAt p g xs).2.2.length + (inputShape p).length =
      (xs ++ inputShape p).length + (successShape p).length := by
  obtain ⟨e,paid⟩ := (successIff p g xs).mp ok
  simp [successful p g xs e paid];omega

theorem exhaustedIff (p : Profile) (g : Nat) (xs : List Slot) (ok : registered p) :
    (stackAt p g xs).1 = 14 ↔ g < bill (plan p) := by
  by_cases low : g < bill (plan p)
  · obtain ⟨a,b,_,e⟩ := overGas p g xs low
    simp [e,low]
  have h := legalCodes p ok
  simp at h
  simp [stackAt,master,completedBill _ _ (Nat.le_of_not_gt low),low]
  omega

theorem failedIff (p : Profile) (g status : Nat) (xs : List Slot) (bad : status ≠ 14) :
    (stackAt p g xs).1 = status ↔ (plan p).code = status ∧ bill (plan p) ≤ g := by
  by_cases funded : bill (plan p) ≤ g
  · simp [stackAt,master,completedBill _ _ funded,funded]
  obtain ⟨a,b,_,e⟩ := overGas p g xs (Nat.lt_of_not_ge funded)
  simp [e,funded,Ne.symm bad]

theorem missingOperand (p : Profile) (g : Nat) (xs : List Slot) (ok : registered p) :
    (stackAt p g xs).1 = 2 ↔ missing p ∧ bill (plan p) ≤ g := by
  rw [failedIff _ _ _ _ (by decide),underflowTag _ ok]

theorem wrongOperand (p : Profile) (g : Nat) (xs : List Slot) (ok : registered p) :
    (stackAt p g xs).1 = 7 ↔ Slot.null ∈ inputShape p ∧ bill (plan p) ≤ g := by
  rw [failedIff _ _ _ _ (by decide),nullTag _ ok]

theorem noExtraOnMissing (p : Profile) (g : Nat) (xs : List Slot) (ok : permitted p g xs)
    (under : missing p) : xs ++ inputShape p = [] := by
  rw [ok.2.2.2.2 under,emptyMissing p ok.1 under];rfl

theorem carryAvailable (p : Profile) (g : Nat) (xs : List Slot)
    (ok : registered p) (ad : domain p g) (within : g ≤ cap p)
    (len : xs.length ≤ 247) (inputs : ¬missing p) : permitted p g xs := by
  exact ⟨ok,ad,within,by have := operandLength p ok;omega,fun h => (inputs h).elim⟩

theorem keyFamily (p : Profile) : (key p).head? = some (2041 + family p) := by
  cases p <;> rfl

def allProfiles := (List.range 4).flatMap selectors

theorem profileCount : allProfiles.length = 260 := by
  rw [allProfiles,List.length_flatMap,selectorCount]
  rfl

theorem stableFamily (n : Nat) (h : n < 4) :
    (selectors n).all (fun p => family p == n) := by
  have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases this with h|h|h|h <;> subst n <;> decide

theorem completeDomain (p : Profile) : p ∈ allProfiles ↔ registered p := by
  simp only [allProfiles,List.mem_flatMap,List.mem_range]
  refine ⟨?_,fun h => ⟨_,familyBound p,h⟩⟩
  rintro ⟨n,h,x⟩
  have e := eq_of_beq (List.all_eq_true.mp (stableFamily _ h) p x)
  unfold registered
  rw [e]
  exact x

theorem supported (p : Profile) :
    (key p ∈ allProfiles.map key) ↔ registered p := by
  rw [←completeDomain,List.mem_map]
  exact ⟨fun ⟨_,h,e⟩ => keyUnique _ _ e ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem prefixes (p : Profile) (g : Nat) (ok : registered p) (ad : domain p g) (bound : g ≤ cap p) :
    permitted p g [] ∧ (permitted p g [.null,.int,.int] ↔ ¬missing p) := by
  have h := operandLength _ ok
  refine ⟨⟨ok,ad,bound,by simp;omega,fun _ => rfl⟩,?_,carryAvailable p g _ ok ad bound (by decide)⟩
  intro ready low
  cases ready.2.2.2.2 low

theorem coverage (p : Profile) (g : Nat) (ok : registered p) (ad : domain p g) :
    ∃ b ∈ candidates p, permitted p b [] ∧ ∀ xs, stackAt p b xs = stackAt p g xs := by
  obtain ⟨b,h,e⟩ := exhaustive p g ad
  obtain ⟨valid,cap⟩ := emittedBound p (correctDomain p ok) b h
  exact ⟨b,h,(prefixes _ _ ok valid cap).1,fun _ => by rw [stackAt,stackAt,e]⟩

theorem pairedTags (p : Profile) (ok : registered p) :
    (inputShape p).contains .null = true ↔ wrongType p = true := by
  have h := exactClass p ok
  simp only [classification,Bool.and_eq_true] at h
  rw [eq_of_beq h.1.2]

theorem noMalformedSuccess (p : Profile) (g : Nat) (xs : List Slot) (ok : registered p)
    (done : (stackAt p g xs).1 = 0) : ¬missing p ∧ .null ∉ inputShape p := by
  have e := ((successIff _ _ _).mp done).1
  rw [underflowTag _ ok,nullTag _ ok,e]
  decide

theorem noBudgetSuccess (p : Profile) (g : Nat) (xs : List Slot) (ok : registered p)
    (h : missing p ∨ .null ∈ inputShape p) : (stackAt p g xs).1 ≠ 0 := by
  intro e
  exact h.elim (noMalformedSuccess p g xs ok e).1 (noMalformedSuccess p g xs ok e).2

-- Values below the operand segment are opaque. Even malformed operand
-- tags are compared to their fixture and dropped on an exceptional exit.
structure Tagged (α : Type) where
  tag : Slot
  payload : α

def stamp {α : Type} (slots : List (Tagged α)) := slots.map Tagged.tag

def applyStack {α : Type} (p : Profile) (g : Nat)
    (initial result : List (Tagged α)) (faultValue : α) : List (Tagged α) :=
  if (observe p g).1 = 0 then
    initial.take (initial.length - (inputShape p).length) ++ result
  else [⟨.int,faultValue⟩]

variable {α : Type}

theorem applied (p : Profile) (g : Nat) (xs args result : List (Tagged α)) (e : α)
    (shape : stamp args = inputShape p) (ok : (observe p g).1 = 0) :
    applyStack p g (xs++args) result e = xs++result := by
  have h := congrArg List.length shape
  simp only [stamp,List.length_map] at h
  simp [applyStack,ok,h]

theorem faulted (p : Profile) (g : Nat) (xs result : List (Tagged α)) (e : α)
    (bad : (observe p g).1 ≠ 0) : applyStack p g xs result e = [⟨.int,e⟩] := by
  simp [applyStack,bad]

theorem typed (p : Profile) (g : Nat) (xs args result : List (Tagged α)) (e : α)
    (shape : stamp args = inputShape p) (ret : stamp result = successShape p) :
    stamp (applyStack p g (xs++args) result e) = (stackAt p g (stamp xs)).2.2 := by
  by_cases h : (observe p g).1 = 0
  · rw [applied _ _ _ _ _ _ shape h]
    simp only [stamp] at ret ⊢
    simp [stackAt,h,ret]
  rw [faulted _ _ _ _ _ h]
  simp [stackAt,h,stamp]

theorem payloadPrefix (p : Profile) (g : Nat) (xs args result : List (Tagged α)) (e : α)
    (shape : stamp args = inputShape p) (ok : (observe p g).1 = 0) :
    (applyStack p g (xs++args) result e).take xs.length = xs := by
  simp [applied _ _ _ _ _ _ shape ok]

theorem payloadOutput (p : Profile) (g : Nat) (xs args result : List (Tagged α)) (e : α)
    (shape : stamp args = inputShape p) (ok : (observe p g).1 = 0) :
    (applyStack p g (xs++args) result e).drop xs.length = result := by
  simp [applied _ _ _ _ _ _ shape ok]

theorem payloadReceipt (p : Profile) (g : Nat) (xs args result : List (Tagged α)) (e : α)
    (shape : stamp args = inputShape p) (ret : stamp result = successShape p) :
    onStack p g (stamp (xs++args)) =
      some ((observe p g).1,(observe p g).2.1,stamp (applyStack p g (xs++args) result e)) := by
  have h : stamp (xs++args) = stamp xs ++ stamp args := List.map_append
  rw [h,shape,acceptsArgs,typed _ _ _ _ _ _ shape ret]
  rfl

-- Selector-specific stack growth. Even the eight-output API consumes
-- eight inputs. The two-output seed query needs no operand slots.
def growth (p : Profile) : Bool :=
  decide ((plan p).code = 0 → (successShape p).length ≤ (inputShape p).length+2)

theorem shapeGrowth (n : Nat) (h : n < 4) : (selectors n).all growth := by
  have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases this with h|h|h|h <;> subst n <;> decide

theorem netGrowth (p : Profile) (ok : registered p) (paid : (plan p).code = 0) :
    (successShape p).length ≤ (inputShape p).length+2 :=
  of_decide_eq_true (List.all_eq_true.mp (shapeGrowth _ (familyBound p)) p ok) paid

theorem finalHeight (p : Profile) (g : Nat) (xs : List Slot) (ad : permitted p g xs) :
    (stackAt p g xs).2.2.length ≤ 257 := by
  by_cases ok : (stackAt p g xs).1 = 0
  · have size := arityDelta _ _ _ ok
    have bound := ad.2.2.2.1
    have out := netGrowth p ad.1 ((successIff _ _ _).mp ok).1
    rw [List.length_append] at size
    omega
  rw [replaceOnFault _ _ _ ok]
  decide

theorem fullStack (p : Profile) (g : Nat) (ok : registered p)
    (ad : domain p g) (bounded : g ≤ cap p) (args : ¬missing p) :
    let xs := List.replicate (255-(inputShape p).length) Slot.int
    permitted p g xs ∧ (xs ++ inputShape p).length = 255 := by
  have h := operandLength p ok
  simp only [permitted,List.length_replicate,List.length_append]
  exact ⟨⟨ok,ad,bounded,by omega,fun low => (args low).elim⟩,by omega⟩

theorem heightTight :
    let p := Profile.digest 0 0 0 0
    let xs := List.replicate 255 Slot.int
    permitted p 800 xs ∧ (stackAt p 800 xs).2.2.length = 257 := by
  have ok : registered (.digest 0 0 0 0) := List.mem_cons_self
  refine ⟨(fullStack _ 800 ok rfl (Nat.le_refl _) (by decide)).1,?_⟩
  rw [successful _ _ _ (by decide) (by decide)]
  simp only [List.length_append,List.length_replicate]
  rfl

def sampleFor (n k : Nat) : Profile :=
  match n with
  | 0 => .digest k 0 0 0
  | 1 => .signature k 0
  | 2 => .pairing k 0
  | _ => .extension k 0

def intervals (n : Nat) := [10,18,24,7][n]?.getD 0

theorem reachable (n k : Nat) (familyIndex : n < 4) (inFamily : k < intervals n) :
    registered (sampleFor n k) ∧ (plan (sampleFor n k)).code = 0 := by
  have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases this with hn|hn|hn|hn <;> subst n <;>
    simp [registered,family,sampleFor,selectors,plan,meter,error,PublicOps.meter,
      PublicOps.fault,PublicOps.operand,PublicOps.bad,PairingOps.meter,VMExtensions.meter]
  · have w : ∀ i : Fin 10, 0 < [1,6,6,6,4,4,4,5,4,1][i.val]?.getD 0 := by decide
    refine ⟨k,inFamily,?_⟩
    exact ⟨0,by split <;> decide,0,w ⟨k,inFamily⟩,rfl,rfl,rfl⟩
  · refine ⟨inFamily,?_⟩; (repeat' split) <;> simp
  · refine ⟨inFamily,?_⟩; (repeat' split) <;> simp
  · exact inFamily

theorem fundedSample (n k : Nat) (tier : n < 4) (slot : k < intervals n) :
    let p := sampleFor n k
    (stackAt p (cap p) []).1 = 0 := by
  obtain ⟨r,e⟩ := reachable n k tier slot
  exact (successIff _ _ _).mpr ⟨e,ceiling _ (correctDomain _ r)⟩

theorem intervalTotal : ((List.range 4).map intervals).sum = 59 := by decide

theorem outputGuard (p : Profile) : Slot.null ∉ successShape p := by
  cases p with
  | digest k s x t =>
    simp [successShape]
    (repeat' split) <;> simp
  | signature k t => simp [successShape]
  | pairing k t =>
    simp [successShape]
    split <;> simp
  | extension k t => simp [successShape]

theorem extensionOutputs (k t : Nat) :
    (successShape (.extension k t)).length = if k = 4 then 8 else 1 := by
  simp [successShape]

theorem pairingOutput (k t : Nat) :
    (successShape (.pairing k t)).length = 1 := by simp [successShape];split <;> rfl

theorem seedOutputs (s x t : Nat) :
    successShape (.digest 0 s x t) = [.int,.int] := rfl

theorem signatureCheck (k t : Nat) (h : k < 2 ∨ k = 4 ∨ k = 5) :
    successShape (.signature k t) = [.int] := by
  simp [successShape,PublicOps.layout,show k < 6 by omega,show k ≠ 2 by omega,
    show k ≠ 3 by omega,signatureReturns]
  split <;> rfl

theorem recoveryOutputs (k t : Nat) (h : k = 2 ∨ k = 3) (valid : t ≠ 1) :
    (successShape (.signature k t)).length = 4 := by
  rcases h with rfl|rfl <;> simp [successShape,PublicOps.layout,valid,signatureReturns]

theorem quietFailure (k : Nat) (lo : 13 ≤ k) (hi : k ≤ 16) :
    successShape (.signature k 1) = [.int] := by
  have : k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> rfl

theorem missingPriority (p : Profile) (g : Nat) (ok : registered p)
    (h : missing p) :
    (stackAt p g []).1 = if g < bill (plan p) then 14 else 2 := by
  split
  next low => exact (exhaustedIff p g [] ok).mpr low
  next high => exact (missingOperand p g [] ok).mpr ⟨h,Nat.le_of_not_gt high⟩

theorem typePriority (p : Profile) (g : Nat) (ok : registered p)
    (h : Slot.null ∈ inputShape p) :
    (stackAt p g []).1 = if g < bill (plan p) then 14 else 7 := by
  split
  next low => exact (exhaustedIff p g [] ok).mpr low
  next high => exact (wrongOperand p g [] ok).mpr ⟨h,Nat.le_of_not_gt high⟩


-- An instruction family and its argument selectors have unique keys.
theorem disjointIds (n : Nat) (h : n < 4) : ((selectors n).map key).Nodup := by
  have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases this with h|h|h|h <;> subst n <;> decide

theorem profilesUnique (n : Nat) (h : n < 4) : (selectors n).Nodup :=
  by
    have aux (xs : List Profile) (d : (xs.map key).Nodup) : xs.Nodup := by
      induction xs with
      | nil => simp
      | cons a xs ih =>
        rw [List.map_cons,List.nodup_cons] at d
        exact List.nodup_cons.mpr ⟨fun e => d.1 (List.mem_map.mpr ⟨a,e,rfl⟩),ih d.2⟩
    exact aux _ (disjointIds _ h)

theorem distinctEntries (a b : Nat) (p : Profile) (ha : a < 4) (hb : b < 4)
    (x : p ∈ selectors a) (y : p ∈ selectors b) : a = b := by
  have ax := eq_of_beq (List.all_eq_true.mp (stableFamily _ ha) p x)
  have bx := eq_of_beq (List.all_eq_true.mp (stableFamily _ hb) p y)
  exact ax.symm.trans bx

theorem feeOrException (p : Profile) (ok : registered p) (g : Nat) (xs : List Slot)
    (bad : (stackAt p g xs).1 ≠ 0) :
    (stackAt p g xs).1 ∈ [2,5,7,9,14] ∧ (stackAt p g xs).2.2 = [.int] := by
  refine ⟨?_,replaceOnFault _ _ _ bad⟩
  by_cases low : g < bill (plan p)
  · rw [(exhaustedIff _ _ _ ok).mpr low];simp
  have h := legalCodes p ok
  simp [stackAt,master,completedBill _ _ (Nat.le_of_not_gt low)] at bad ⊢
  simp at h
  omega

theorem nominalCap (p : Profile) (ok : registered p) : domain p (cap p) := by
  have within := ceiling p (correctDomain p ok)
  cases p with
  | extension k t =>
    simp only [plan,bill,VMExtensions.meter,List.sum_cons,List.sum_nil] at within
    apply (VMExtensions.domain k t _).mpr
    right;omega
  | _ => rfl

theorem maximumSample (p : Profile) (ok : registered p) :
    cap p ∈ candidates p := List.mem_filter.mpr ⟨by simp,nominalCap _ ok⟩

theorem notTruncated (p : Profile) (ok : registered p) (xs : List Slot) :
    (stackAt p (cap p) xs).1 = (plan p).code := by
  simp [stackAt,master,completedBill _ _ (ceiling p (correctDomain p ok))]

theorem arityLimit (p : Profile) (ok : registered p) (g : Nat) (xs : List Slot)
    (h : (stackAt p g xs).1 = 0) :
    (stackAt p g xs).2.2.length ≤ (xs ++ inputShape p).length + 2 := by
  have eq := arityDelta p g xs h
  have lim := netGrowth p ok ((successIff _ _ _).mp h).1
  omega

theorem budgetIndependentTail (p : Profile) (g : Nat) (ok : registered p) (ad : domain p g) :
    ∃ b ∈ candidates p, ∀ xs args result : List (Tagged α), ∀ e : α,
      applyStack p g (xs++args) result e = applyStack p b (xs++args) result e := by
  obtain ⟨b,k,_,same⟩ := coverage p g ok ad
  have e := congrArg Prod.fst (same [])
  simp only [stackAt] at e
  exact ⟨b,k,fun _ _ _ _ => by simp only [applyStack,e]⟩

theorem allUnique : allProfiles.Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i h => profilesUnique i (List.mem_range.mp h),?_⟩
  have disjoint : (List.range 4).Pairwise (· ≠ ·) := by decide
  apply disjoint.imp_of_mem
  intro i j a b neq x hx y hy e
  subst y
  exact neq (distinctEntries i j x (List.mem_range.mp a) (List.mem_range.mp b) hx hy)

end Machine.Digests

#print axioms Machine.Digests.selectorCount
#print axioms Machine.Digests.keyRoundtrip
#print axioms Machine.Digests.keyUnique
#print axioms Machine.Digests.familyBound
#print axioms Machine.Digests.allClassified
#print axioms Machine.Digests.exactClass
#print axioms Machine.Digests.correctDomain
#print axioms Machine.Digests.operandLength
#print axioms Machine.Digests.outputLength
#print axioms Machine.Digests.legalCodes
#print axioms Machine.Digests.underflowTag
#print axioms Machine.Digests.nullTag
#print axioms Machine.Digests.emptyMissing
#print axioms Machine.Digests.decodeArgs
#print axioms Machine.Digests.decodeIff
#print axioms Machine.Digests.prefixUnique
#print axioms Machine.Digests.acceptsArgs
#print axioms Machine.Digests.noOtherArgs
#print axioms Machine.Digests.successIff
#print axioms Machine.Digests.successful
#print axioms Machine.Digests.apiError
#print axioms Machine.Digests.overGas
#print axioms Machine.Digests.stackBudget
#print axioms Machine.Digests.inspectBudget
#print axioms Machine.Digests.stackCharge
#print axioms Machine.Digests.opWidth
#print axioms Machine.Digests.preserveTail
#print axioms Machine.Digests.replaceOnFault
#print axioms Machine.Digests.noReorder
#print axioms Machine.Digests.eraseOnFault
#print axioms Machine.Digests.arityDelta
#print axioms Machine.Digests.exhaustedIff
#print axioms Machine.Digests.failedIff
#print axioms Machine.Digests.missingOperand
#print axioms Machine.Digests.wrongOperand
#print axioms Machine.Digests.noExtraOnMissing
#print axioms Machine.Digests.carryAvailable
#print axioms Machine.Digests.keyFamily
#print axioms Machine.Digests.profileCount
#print axioms Machine.Digests.stableFamily
#print axioms Machine.Digests.completeDomain
#print axioms Machine.Digests.supported
#print axioms Machine.Digests.prefixes
#print axioms Machine.Digests.coverage
#print axioms Machine.Digests.pairedTags
#print axioms Machine.Digests.noMalformedSuccess
#print axioms Machine.Digests.noBudgetSuccess
#print axioms Machine.Digests.applied
#print axioms Machine.Digests.faulted
#print axioms Machine.Digests.typed
#print axioms Machine.Digests.payloadPrefix
#print axioms Machine.Digests.payloadOutput
#print axioms Machine.Digests.payloadReceipt
#print axioms Machine.Digests.shapeGrowth
#print axioms Machine.Digests.netGrowth
#print axioms Machine.Digests.finalHeight
#print axioms Machine.Digests.fullStack
#print axioms Machine.Digests.heightTight
#print axioms Machine.Digests.reachable
#print axioms Machine.Digests.fundedSample
#print axioms Machine.Digests.intervalTotal
#print axioms Machine.Digests.outputGuard
#print axioms Machine.Digests.extensionOutputs
#print axioms Machine.Digests.pairingOutput
#print axioms Machine.Digests.seedOutputs
#print axioms Machine.Digests.signatureCheck
#print axioms Machine.Digests.recoveryOutputs
#print axioms Machine.Digests.quietFailure
#print axioms Machine.Digests.missingPriority
#print axioms Machine.Digests.typePriority
#print axioms Machine.Digests.disjointIds
#print axioms Machine.Digests.profilesUnique
#print axioms Machine.Digests.distinctEntries
#print axioms Machine.Digests.feeOrException
#print axioms Machine.Digests.nominalCap
#print axioms Machine.Digests.maximumSample
#print axioms Machine.Digests.notTruncated
#print axioms Machine.Digests.arityLimit
#print axioms Machine.Digests.budgetIndependentTail
#print axioms Machine.Digests.allUnique

namespace Machine.Checkpoint.DoubleCommit
open Machine.Checkpoint

def visible (r : Receipt) := r.2.2.take 2

theorem noSave (xs : List Event) (s : State) (g n c : Nat) (stk : List Nat)
    (bad : c > 1) (free : ∀ e ∈ xs, e.2 ≠ 5) :
    visible (exec g c stk n s xs) = [s.2.1,s.2.2] := by
  induction xs generalizing s n with
  | nil => simp [visible,exec,finish,publish,show ¬ c ≤ 1 by omega]
  | cons e xs ih =>
    simp only [List.forall_mem_cons] at free
    rw [exec]
    split
    · rfl
    · rw [ih _ _ free.2]
      simp [advance,save,free.1]

theorem boundary (xs ys : List Event) (s : State) (g n w c : Nat) (stk : List Nat)
    (bad : c > 1) (pre : ∀ e ∈ xs, e.2 ≠ 5) (post : ∀ e ∈ ys, e.2 ≠ 5) :
    visible (exec g c stk n s (xs ++ (w,5)::ys)) =
      if n + cost xs + w ≤ g then
        [(xs.foldl advance s).1.1,(xs.foldl advance s).1.2] else [s.2.1,s.2.2] := by
  induction xs generalizing s n with
  | nil =>
    simp only [List.nil_append,List.foldl_nil,exec,cost,List.map_nil,List.sum_nil,Nat.add_zero]
    split
    · rw [ite_eq_right (by omega)]; rfl
    · rw [ite_eq_left (by omega),noSave _ _ _ _ _ _ bad post]; rfl
  | cons e xs ih =>
    simp only [List.forall_mem_cons] at pre
    rw [List.cons_append,exec,List.foldl_cons,show cost (e::xs) = e.1 + cost xs by simp [cost],← Nat.add_assoc]
    split
    · rw [ite_eq_right (by omega)]; rfl
    · rw [ih _ _ pre.2]
      simp only [advance,save,ite_eq_right pre.1]

def updates (rev : Bool) : List Event :=
  if rev then [(18,0),(26,4),(18,0),(26,3)] else [(18,0),(26,3),(18,0),(26,4)]

def initial : State := ((0,0),(0,0))
def first : List Event := [(26,5)]
def tailEvents (ok : Bool) : List Event :=
  if ok then [(26,5),(26,0),(50,0)] else [(26,0),(50,0)]
def run (g : Nat) (rev ok : Bool) :=
  exec g (if ok then 16 else 8) [0] 0 initial
    ([(18,0),(26,1),(18,0),(26,2)] ++ first ++ (updates rev ++ tailEvents ok))

theorem projected (g : Nat) (rev ok : Bool) :
    visible (run g rev ok) =
      if g < 114 then [0,0] else if ok ∧ 228 ≤ g then [3,4] else [1,2] := by
  by_cases h : g < 114
  · rw [ite_eq_left h]
    simp only [run,first,List.cons_append,List.nil_append,exec]
    repeat' first | rfl | split | omega
  rw [ite_eq_right h]
  unfold run
  rw [compose _ _ _ _ _ _ _ (by change 0 + 114 ≤ g; omega)]
  change visible (exec g _ _ 114 ((1,2),(1,2)) _) = _
  cases ok
  · rw [noSave _ _ _ _ _ _ (by decide) (by cases rev <;> simp [updates,tailEvents])]
    simp
  · change visible (exec g 16 [0] 114 ((1,2),(1,2)) (updates rev ++ (26,5)::[(26,0),(50,0)])) = _
    rw [boundary _ _ _ _ _ _ _ _ (by decide) (by cases rev <;> simp [updates]) (by simp)]
    simp only [true_and]; cases rev <;> rfl
end Machine.Checkpoint.DoubleCommit
#print axioms Machine.Checkpoint.DoubleCommit.noSave
#print axioms Machine.Checkpoint.DoubleCommit.boundary
#print axioms Machine.Checkpoint.DoubleCommit.projected

namespace Machine.Checkpoint.LastPaid
open Machine.Checkpoint

-- Retain precisely the prefix ending before the first unaffordable event.
def paid (g n : Nat) : List Event → List Event
  | [] => []
  | e::es => if g < n+e.1 then [] else e::paid g (n+e.1) es

theorem budget (g n : Nat) (es : List Event) (ok : n ≤ g) :
    n + cost (paid g n es) ≤ g := by
  induction es generalizing n with
  | nil => simpa [paid,cost] using ok
  | cons e es ih =>
    rw [paid]
    split
    · simpa [cost] using ok
    · rw [show cost (e :: paid g (n + e.1) es) = e.1 + cost (paid g (n + e.1) es) by simp [cost],← Nat.add_assoc]
      exact ih _ (by omega)

theorem fundedPrefix (g n : Nat) (es : List Event) :
    paid g n es <+: es := by
  induction es generalizing n with
  | nil => simp [paid]
  | cons e es ih =>
    rw [paid]
    split
    · simp
    · obtain ⟨zs,h⟩ := ih (n+e.1)
      exact ⟨zs,by rw [List.cons_append,h]⟩

theorem visible (g n c : Nat) (s : State) (stk : List Nat) (es : List Event) (bad : c > 1) :
    DoubleCommit.visible (exec g c stk n s es) =
    let saved := ((paid g n es).foldl advance s).2
    [saved.1,saved.2] := by
  induction es generalizing s n with
  | nil => simp [DoubleCommit.visible,exec,finish,publish,paid,show ¬ c ≤ 1 by omega]
  | cons e es ih =>
    rw [exec,paid]
    split
    · rfl
    · exact ih _ _

theorem latestPaid (g n c w : Nat) (s : State) (stk : List Nat) (es xs ys : List Event)
    (bad : c > 1) (cut : paid g n es = xs ++ (w,5)::ys) (free : ∀ e ∈ ys, e.2 ≠ 5) :
    DoubleCommit.visible (exec g c stk n s es) =
      [(xs.foldl advance s).1.1,(xs.foldl advance s).1.2] := by
  rw [visible _ _ _ _ _ _ bad,cut]
  simp only [latest xs ys s w free]

theorem payThrough (g n : Nat) (xs ys : List Event) (ok : n + cost xs ≤ g) :
    paid g n (xs ++ ys) = xs ++ paid g (n + cost xs) ys := by
  induction xs generalizing n with
  | nil => simp [cost]
  | cons e xs ih =>
    have h : cost (e::xs) = e.1 + cost xs := by simp [cost]
    rw [h] at ok
    rw [List.cons_append,paid,ite_eq_right (by omega),ih _ (by omega),h,List.cons_append,Nat.add_assoc]

theorem maximal (g n : Nat) (xs es : List Event) (ok : n ≤ g) (pre : xs <+: es) :
    xs <+: paid g n es ↔ n + cost xs ≤ g := by
  constructor
  · rintro ⟨zs,h⟩
    have b := budget g n es ok
    rw [←h,appendCost] at b
    omega
  · intro le
    obtain ⟨ys,h⟩ := pre
    rw [←h,payThrough _ _ _ _ le]
    exact ⟨_,rfl⟩

theorem unaffected (g n c : Nat) (s : State) (stk : List Nat) (es : List Event)
    (bad : c > 1) (free : ∀ e ∈ paid g n es, e.2 ≠ 5) :
    DoubleCommit.visible (exec g c stk n s es) = [s.2.1,s.2.2] := by
  rw [visible _ _ _ _ _ _ bad]
  simp only [stable _ _ free]

end Machine.Checkpoint.LastPaid
#print axioms Machine.Checkpoint.LastPaid.budget
#print axioms Machine.Checkpoint.LastPaid.fundedPrefix
#print axioms Machine.Checkpoint.LastPaid.visible
#print axioms Machine.Checkpoint.LastPaid.latestPaid
#print axioms Machine.Checkpoint.LastPaid.payThrough
#print axioms Machine.Checkpoint.LastPaid.maximal
#print axioms Machine.Checkpoint.LastPaid.unaffected

namespace Machine.Checkpoint.Multi
open Machine.Checkpoint LastPaid

-- The four operands arrive in reference order, each immediately consumed.
def write (i : Nat) : List Event := [(18,0),(26,i)]
def saves (m : Nat) : List Event := List.replicate m (26,5)
def lastWrites (rev : Bool) (j : Nat) :=
  write (if rev then 4 else 3) ++ saves j ++ write (if rev then 3 else 4)
def trace (rev : Bool) (i j k : Nat) :=
  write 1 ++ write 2 ++ saves i ++ lastWrites rev j ++ saves k ++ [(26,0),(50,0)]
def initial : State := ((0,0),(0,0))
def response (g : Nat) (rev : Bool) (i j k : Nat) :=
  exec g 16 [0] 0 initial (trace rev i j k)

theorem savesCost (m : Nat) : cost (saves m) = 26*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have step : cost (saves (m+1)) = 26 + cost (saves m) := by
      simp [cost,saves,List.replicate_succ]
    rw [step,ih]; omega

theorem fullCost (rev : Bool) (i j k : Nat) :
    cost (trace rev i j k) = 252 + 26*(i+j+k) := by
  have wr (x : Nat) : cost (write x) = 44 := by rfl
  simp only [trace,lastWrites,appendCost,savesCost,wr,show cost [(26,0),(50,0)] = 76 by rfl]
  omega

theorem repeatSave (m : Nat) (s : State) :
    (saves (m+1)).foldl advance s = (s.1,s.1) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [show saves (m+2) = (26,5)::saves (m+1) by simp only [saves,List.replicate_succ],List.foldl_cons,ih]
    rfl

theorem front (g n : Nat) (xs : List Event) (s : State) (m : Nat)
    (ok : n+26 ≤ g) :
    (paid g n (saves (m+1) ++ xs)).foldl advance s =
    (paid g (n+26) (saves m ++ xs)).foldl advance (s.1,s.1) := by
  rw [show saves (m+1) = (26,5)::saves m by simp only [saves,List.replicate_succ],
    List.cons_append,paid,ite_eq_right (by simpa using Nat.not_lt.mpr ok),List.foldl_cons]
  rfl

theorem saved (g i j k : Nat) (rev : Bool) :
    DoubleCommit.visible (response g rev i j k) =
      let r := ((paid g 0 (trace rev i j k)).foldl advance initial).2
      [r.1,r.2] := visible _ _ _ _ _ _ (by decide)

end Machine.Checkpoint.Multi
#print axioms Machine.Checkpoint.Multi.savesCost
#print axioms Machine.Checkpoint.Multi.fullCost
#print axioms Machine.Checkpoint.Multi.repeatSave
#print axioms Machine.Checkpoint.Multi.front
#print axioms Machine.Checkpoint.Multi.saved

namespace Machine.Checkpoint.Closed
open Machine.Checkpoint LastPaid Multi

def walk (g n : Nat) (s : State) (xs : List Event) := (paid g n xs).foldl advance s

theorem blocked (g n : Nat) (s : State) (xs : List Event) (lt : g < n) :
    walk g n s xs = s := by
  cases xs with
  | nil => rfl
  | cons e xs => simp [walk,paid,show g < n+e.1 by omega]

theorem append (g n : Nat) (s : State) (xs ys : List Event) :
    walk g n s (xs ++ ys) = walk g (n+cost xs) (walk g n s xs) ys := by
  induction xs generalizing n s with
  | nil => simp [walk,cost,paid]
  | cons e xs ih =>
    rw [List.cons_append,show cost (e::xs) = e.1 + cost xs by simp [cost],← Nat.add_assoc]
    by_cases low : g < n+e.1
    · rw [blocked g (n+e.1+cost xs) _ ys (by omega)]
      simp [walk,paid,low]
    · simp only [walk,paid,ite_eq_right low,List.foldl_cons]
      exact ih _ _

theorem repeated (g n m : Nat) (s : State) :
    walk g n s (saves m) = (s.1,if 0 < m ∧ n+26 ≤ g then s.1 else s.2) := by
  induction m generalizing n s with
  | zero => simp [walk,saves,paid]
  | succ m ih =>
    rw [show saves (m+1) = (26,5)::saves m by simp only [saves,List.replicate_succ]]
    by_cases h : n+26 ≤ g
    · rw [show walk g n s ((26,5)::saves m) = walk g (n+26) (s.1,s.1) (saves m) by
            unfold walk;rw [paid,ite_eq_right (by simpa using Nat.not_lt.mpr h),List.foldl_cons];rfl,ih]
      simp [h]
    · simp [walk,paid,show g < n+26 by omega,h]

theorem publishSave (g n m : Nat) (s : State) (xs : List Event) :
    (walk g n s (xs ++ saves m)).2 =
      if 0 < m ∧ n+cost xs+26 ≤ g then (xs.foldl advance s).1 else (walk g n s xs).2 := by
  rw [append,repeated]
  split
  · rename_i h
    have eq := payThrough g n xs [] (by omega)
    simp only [List.append_nil,paid] at eq
    simp [walk,eq]
  · rfl

theorem unchanged (g n : Nat) (s : State) (xs ys : List Event) (free : ∀ e ∈ ys, e.2 ≠ 5) :
    (walk g n s (xs ++ ys)).2 = (walk g n s xs).2 := by
  rw [append]
  apply stable
  intro e he
  exact free _ ((fundedPrefix g (n+cost xs) ys).subset he)

def expected (g i j k : Nat) (rev : Bool) : Roots :=
  if 0 < k ∧ 202+26*(i+j) ≤ g then (3,4)
  else if 0 < j ∧ 158+26*i ≤ g then (if rev then (1,4) else (3,2))
  else if 0 < i ∧ 114 ≤ g then (1,2) else (0,0)

theorem liveSaves (m : Nat) (s : State) :
    ((saves m).foldl advance s).1 = s.1 := by
  cases m with
  | zero => rfl
  | succ m => rw [repeatSave]

theorem exactPair (g i j k : Nat) (rev : Bool) :
    (walk g 0 initial (trace rev i j k)).2 = expected g i j k rev := by
  have wr (x : Nat) : cost (write x) = 44 := by rfl
  unfold trace lastWrites expected
  rw [unchanged _ _ _ _ _ (by simp),← List.append_assoc,← List.append_assoc,
    publishSave,unchanged _ _ _ _ _ (by cases rev <;> simp [write]),publishSave,
    unchanged _ _ _ _ _ (by cases rev <;> simp [write]),publishSave]
  simp only [appendCost,savesCost,wr,List.foldl_append]
  have base : (walk g 0 initial (write 1 ++ write 2)).2 = (0,0) := by
    exact unchanged g 0 initial [] (write 1 ++ write 2) (by simp [write])
  rw [base]
  have put (x : Nat) (s : State) : ((write x).foldl advance s).1 =
      (if x = 1 ∨ x = 3 then x else s.1.1, if x = 2 ∨ x = 4 then x else s.1.2) := by
    simp [write,advance]
  cases rev <;> simp [put,liveSaves,initial,show 88+26*i+44+26*j+44+26=202+26*(i+j) by omega,show 88+26*i+44+26=158+26*i by omega]

theorem publication (g i j k : Nat) (rev : Bool) :
    DoubleCommit.visible (response g rev i j k) =
      [(expected g i j k rev).1,(expected g i j k rev).2] := by
  rw [Multi.saved,←exactPair]
  rfl
end Machine.Checkpoint.Closed
#print axioms Machine.Checkpoint.Closed.blocked
#print axioms Machine.Checkpoint.Closed.append
#print axioms Machine.Checkpoint.Closed.repeated
#print axioms Machine.Checkpoint.Closed.publishSave
#print axioms Machine.Checkpoint.Closed.unchanged
#print axioms Machine.Checkpoint.Closed.liveSaves
#print axioms Machine.Checkpoint.Closed.exactPair
#print axioms Machine.Checkpoint.Closed.publication
namespace Machine.Checkpoint.Packet
open Multi
abbrev Bytes := List Nat

def commits : Nat → Bytes
| 0 => []
| n+1 => 0xf8 :: 0x0f :: commits n

def count : Bytes → Nat × Bytes
| 0xf8 :: 0x0f :: xs => let (n,ys) := count xs; (n+1,ys)
| xs => (0,xs)

theorem counted (n : Nat) (xs : Bytes) (stop : count xs = (0,xs)) :
    count (commits n ++ xs) = (n,xs) := by
  induction n with
  | zero => exact stop
  | succ n ih => simp only [commits,List.cons_append,count,ih]

structure Plan where
  rev : Bool
  i : Nat
  j : Nat
  k : Nat
  deriving DecidableEq, Repr

def put (rev : Bool) : Bytes := [0x88,0xed,if rev then 0x55 else 0x54]

def code (p : Plan) : Bytes :=
  put false ++ put true ++ commits p.i ++ put p.rev ++ commits p.j ++
    put (!p.rev) ++ commits p.k ++ [0xf2,0x10]

def leaves (rev : Bool) : Bytes :=
  [1,2,3,4,0,2,1,0,2,2,0,2,if rev then 4 else 3,0,2,if rev then 3 else 4]

def wire (p : Plan) : Bytes :=
  let len := (code p).length
  [181,238,156,114,1,1,5,1,0,len+18,0,4,2*len] ++ code p ++ leaves p.rev

def scan (bs : Bytes) : Option Plan := do
  let 181::238::156::114::1::1::5::1::0::_::0::4::_::
    136::237::84::136::237::85::rest := bs | none
  let (i,136::237::x::ys) := count rest | none
  let (j,136::237::_::zs) := count ys | none
  let (k,_) := count zs
  return ⟨x == 85,i,j,k⟩

def parse (bs : Bytes) : Option Plan := do
  let p ← scan bs
  if (code p).length ≤ 127 ∧ bs = wire p then some p else none

theorem skipPut (n : Nat) (xs : Bytes) :
    count (commits n ++ (136::xs)) = (n,136::xs) := counted n _ rfl

theorem skipExit (n : Nat) (xs : Bytes) :
    count (commits n ++ (242::16::xs)) = (n,242::16::xs) := counted n _ rfl

theorem scanned (p : Plan) : scan (wire p) = some p := by
  rcases p with ⟨r,i,j,k⟩
  cases r <;> simp only [wire,code,List.append_assoc,scan] <;>
    simp only [put,List.cons_append,List.nil_append] <;>
    simp [skipPut,skipExit]

theorem sizeCommits (n : Nat) : (commits n).length = 2*n := by
  induction n <;> simp_all [commits] <;> omega

theorem fits (p : Plan) : (code p).length ≤ 127 ↔ p.i+p.j+p.k ≤ 56 := by
  simp only [code,put,List.length_append,List.length_cons,List.length_nil,sizeCommits]
  omega

theorem accepted (bs : Bytes) (p : Plan) :
    parse bs = some p ↔ bs = wire p ∧ p.i+p.j+p.k ≤ 56 := by
  constructor
  · intro ok
    unfold parse at ok
    cases h : scan bs with
    | none => simp [h] at ok
    | some q =>
      simp [h,fits] at ok
      obtain ⟨⟨le,e⟩,rfl⟩ := ok
      exact ⟨e,le⟩
  · rintro ⟨rfl,le⟩
    simp [parse,scanned,fits,le]

theorem injective {p q : Plan} (h : wire p = wire q) : p = q := by
  have e := congrArg scan h
  simpa [scanned] using e

def refs (r : Bool) : Bytes := [1,2,if r then 4 else 3,if r then 3 else 4]

def events : Bytes → Bytes → Option (List Event)
| 136::237::reg::xs, a::rs => do
  if (reg = 84 ∧ (a = 1 ∨ a = 3)) ∨ (reg = 85 ∧ (a = 2 ∨ a = 4)) then
    return (10+8,0)::(10+16,a)::(← events xs rs)
  else none
| 248::15::xs, rs => do return (10+16,5)::(← events xs rs)
| [242,16], [] => some [(10+16,0),(50,0)]
| _, _ => none

theorem savesStep (n : Nat) (xs rs : Bytes) (es : List Event)
    (ok : events xs rs = some es) :
    events (commits n ++ xs) rs = some (saves n ++ es) := by
  induction n with
  | zero => exact ok
  | succ n ih =>
    rw [commits,List.cons_append,List.cons_append,events,ih]
    simp [saves,List.replicate_succ]

theorem putStep (r : Bool) (a : Nat) (xs rs : Bytes) (es : List Event)
    (valid : if r then a = 2 ∨ a = 4 else a = 1 ∨ a = 3)
    (ok : events xs rs = some es) :
    events (put r ++ xs) (a::rs) = some (write a ++ es) := by
  cases r <;> simp_all [put,events,write]

theorem generated (p : Plan) :
    events (code p) (refs p.rev) = some (trace p.rev p.i p.j p.k) := by
  simp only [code,trace,refs,lastWrites,List.append_assoc]
  apply putStep _ _ _ _ _ (by decide)
  apply putStep _ _ _ _ _ (by decide)
  apply savesStep
  apply putStep _ _ _ _ _ (by cases p.rev <;> decide)
  apply savesStep
  apply putStep _ _ _ _ _ (by cases p.rev <;> decide)
  apply savesStep
  rfl

def decode (bs : Bytes) : Option (List Event) := do
  let p ← parse bs
  events (code p) (refs p.rev)

theorem domain (bs : Bytes) (es : List Event) :
    decode bs = some es ↔ ∃ p : Plan, bs = wire p ∧ p.i+p.j+p.k ≤ 56 ∧
      es = trace p.rev p.i p.j p.k := by
  constructor
  · intro ok
    unfold decode at ok
    obtain ⟨p,h,t⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨w,l⟩ := (accepted _ _).mp h
    exact ⟨p,w,l,Option.some.inj (t.symm.trans (generated p))⟩
  · rintro ⟨p,rfl,l,rfl⟩
    have h := (accepted (wire p) p).mpr ⟨rfl,l⟩
    simp [decode,h,generated]

theorem decodeWire (p : Plan) (le : p.i+p.j+p.k ≤ 56) :
    decode (wire p) = some (trace p.rev p.i p.j p.k) :=
  (domain _ _).mpr ⟨p,rfl,le,rfl⟩

theorem price {p : Plan} {bs : Bytes} {es : List Event}
    (h : parse bs = some p) (e : decode bs = some es) :
    cost es = 252 + 26*(p.i+p.j+p.k) := by
  simp [decode,h,generated] at e
  exact e ▸ fullCost p.rev p.i p.j p.k

def run (bs : Bytes) (gas : Nat) : Option Receipt := do
  return exec gas 16 [0] 0 initial (← decode bs)

theorem executes (p : Plan) (g : Nat) (le : p.i+p.j+p.k ≤ 56) :
    run (wire p) g = some (response g p.rev p.i p.j p.k) := by
  simp [run,decodeWire p le,response]

theorem roots (g : Nat) (bs : Bytes) (r : Receipt) (ok : run bs g = some r) :
    ∃ p : Plan, parse bs = some p ∧
      DoubleCommit.visible r = [(Closed.expected g p.i p.j p.k p.rev).1,
        (Closed.expected g p.i p.j p.k p.rev).2] := by
  unfold run at ok
  obtain ⟨es,h,k⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p,rfl,l,rfl⟩ := (domain _ _).mp h
  exact ⟨p,(accepted _ _).mpr ⟨rfl,l⟩,(Option.some.inj k) ▸ Closed.publication g p.i p.j p.k p.rev⟩

end Machine.Checkpoint.Packet
#print axioms Machine.Checkpoint.Packet.counted
#print axioms Machine.Checkpoint.Packet.skipPut
#print axioms Machine.Checkpoint.Packet.skipExit
#print axioms Machine.Checkpoint.Packet.scanned
#print axioms Machine.Checkpoint.Packet.sizeCommits
#print axioms Machine.Checkpoint.Packet.fits
#print axioms Machine.Checkpoint.Packet.accepted
#print axioms Machine.Checkpoint.Packet.injective
#print axioms Machine.Checkpoint.Packet.savesStep
#print axioms Machine.Checkpoint.Packet.putStep
#print axioms Machine.Checkpoint.Packet.generated
#print axioms Machine.Checkpoint.Packet.domain
#print axioms Machine.Checkpoint.Packet.decodeWire
#print axioms Machine.Checkpoint.Packet.price
#print axioms Machine.Checkpoint.Packet.executes
#print axioms Machine.Checkpoint.Packet.roots

namespace Machine.Checkpoint.Meter
open LastPaid Multi

-- Final event is the exception surcharge. All earlier events are instructions.
def counter (g n : Nat) : List Event → Nat
  | [] => 0
  | x::xs =>
    if g < n+x.1 then (if xs.isEmpty then 1 else 2)
    else (if xs.isEmpty then 0 else 1) + counter g (n+x.1) xs

def observe (g n : Nat) (s : State) (es : List Event) :=
  (counter g n es,exec g 16 [0] n s es)

theorem samePrefix (g h n : Nat) (s : State) (es : List Event)
    (same : paid g n es = paid h n es) :
    observe g n s es = observe h n s es := by
  induction es generalizing n s with
  | nil => rfl
  | cons e es ih =>
    by_cases lo : g < n+e.1 <;> by_cases hi : h < n+e.1 <;>
      simp [paid,lo,hi] at same
    · simp [observe,counter,exec,lo,hi]
    · have t := ih (n+e.1) (advance s e) same
      simp only [observe,Prod.mk.injEq] at t
      simp [observe,counter,exec,lo,hi,t.1,t.2]

theorem normalize (g n : Nat) (es : List Event) (ok : n ≤ g) :
    paid (n + cost (paid g n es)) n es = paid g n es := by
  let h := n + cost (paid g n es)
  have le : h ≤ g := budget g n es ok
  have one := (maximal h n (paid g n es) es (by unfold h; omega) (fundedPrefix _ _ _)).mpr (Nat.le_refl _)
  have two := (maximal g n (paid h n es) es ok (fundedPrefix _ _ _)).mpr
    (Nat.le_trans (budget h n es (by unfold h; omega)) le)
  exact two.eq_of_length_le one.length_le

theorem representative (g : Nat) (s : State) (es : List Event) :
    let h := cost (paid g 0 es)
    h ≤ g ∧ h ≤ cost es ∧ observe g 0 s es = observe h 0 s es := by
  have b := budget g 0 es (by omega)
  have t := normalize g 0 es (by omega)
  simp only [Nat.zero_add] at b t
  obtain ⟨ys,eq⟩ := fundedPrefix g 0 es
  have c := congrArg cost eq
  rw [appendCost] at c
  exact ⟨b,by omega,samePrefix _ _ _ _ _ t.symm⟩

theorem countClosed (g n : Nat) (es : List Event) (ok : n ≤ g) :
    counter g n es = if n + cost es ≤ g then es.length-1
      else min es.length ((paid g n es).length+2) := by
  induction es generalizing n with
  | nil => simp [counter,cost,paid]
  | cons e es ih =>
    have c : cost (e::es) = e.1 + cost es := by simp [cost]
    rw [counter,paid,c,← Nat.add_assoc]
    by_cases low : g < n+e.1
    · cases es <;> simp [low] <;> omega
    · rw [ite_eq_right low,ite_eq_right low,ih _ (by omega)]
      cases es <;> simp [cost,paid] <;> first | omega | (split <;> simp_all <;> omega)

def summary (r : Receipt) := (r.1,r.2.1)

theorem status (g n : Nat) (s : State) (es : List Event) (ok : n ≤ g) :
    let r := exec g 16 [0] n s es
    if n + cost es ≤ g then summary r = (16,n + cost es) ∧ r.2.2.drop 2 = [0]
    else r.1 = 14 ∧ g < r.2.1 ∧ r.2.1 ≤ n + cost es ∧ r.2.2.drop 2 = [r.2.1] := by
  induction es generalizing s n with
  | nil => simp [cost,ok,exec,summary,finish]
  | cons e es ih =>
    have c : cost (e::es) = e.1 + cost es := by simp [cost]
    rw [exec,c,← Nat.add_assoc]
    by_cases low : g < n+e.1
    · simp [low,finish,show ¬ n+e.1+cost es ≤ g by omega]
    · rw [ite_eq_right low]
      exact ih _ _ (by omega)

theorem chargeBound (g n : Nat) (s : State) (es : List Event)
    (ok : n ≤ g) (out : (exec g 16 [0] n s es).1 = 14) :
    g < (exec g 16 [0] n s es).2.1 := by
  have t := status g n s es ok
  dsimp only at t
  split at t
  · have h := congrArg Prod.fst t.1
    simp [summary,out] at h
  · exact t.2.1

theorem identified (g h n : Nat) (s : State) (es : List Event)
    (eq : summary (exec g 16 [0] n s es) = summary (exec h 16 [0] n s es)) :
    paid g n es = paid h n es := by
  induction es generalizing s n with
  | nil => rfl
  | cons e es ih =>
    rw [exec,exec] at eq
    rw [paid,paid]
    by_cases a : g < n+e.1 <;> by_cases b : h < n+e.1
    · simp [a,b]
    · simp [a,b,summary,finish] at eq
      have z := chargeBound h (n+e.1) (advance s e) es (by omega) eq.1.symm
      omega
    · simp [a,b,summary,finish] at eq
      have z := chargeBound g (n+e.1) (advance s e) es (by omega) eq.1
      omega
    · simp only [ite_eq_right a,ite_eq_right b] at eq ⊢
      rw [ih _ _ eq]

theorem equivalence (g h n : Nat) (s : State) (es : List Event) :
    observe g n s es = observe h n s es ↔
      summary (exec g 16 [0] n s es) = summary (exec h 16 [0] n s es) := by
  exact ⟨fun eq => congrArg (fun x => summary x.2) eq,
    fun eq => samePrefix _ _ _ _ _ (identified _ _ _ _ _ eq)⟩

theorem separated (es : List Event) (xs ys : List Event) (s : State)
    (py : ys <+: es) (lt : cost xs < cost ys) :
    summary (exec (cost xs) 16 [0] 0 s es) ≠ summary (exec (cost ys) 16 [0] 0 s es) := by
  intro same
  have eq := identified _ _ _ _ _ same
  have hz := (maximal (cost ys) 0 ys es (by omega) py).mpr (by omega)
  rw [← eq] at hz
  have := (maximal (cost xs) 0 ys es (by omega) py).mp hz
  omega

theorem packetClass {bs : List Nat} {es : List Event}
    (dec : Packet.decode bs = some es) (g : Nat) :
    ∃ xs, xs <+: es ∧ cost xs ≤ g ∧
      Packet.run bs g = Packet.run bs (cost xs) ∧
      counter g 0 es = counter (cost xs) 0 es := by
  obtain ⟨le,_,eq⟩ := representative g initial es
  simp only [observe,Prod.mk.injEq] at eq
  exact ⟨_,fundedPrefix g 0 es,le,by simp [Packet.run,dec,eq.2],eq.1⟩

theorem packetCount {bs : List Nat} {es : List Event} {p : Packet.Plan}
    (parsed : Packet.parse bs = some p) (dec : Packet.decode bs = some es) :
    es.length = 10 + p.i + p.j + p.k ∧ es.length ≤ 66 := by
  have bound := ((Packet.accepted bs p).mp parsed).2
  simp [Packet.decode,parsed,Packet.generated] at dec
  rw [← dec]
  simp only [trace,lastWrites,write,saves,List.length_append,List.length_cons,
    List.length_nil,List.length_replicate]
  omega

end Machine.Checkpoint.Meter
#print axioms Machine.Checkpoint.Meter.samePrefix
#print axioms Machine.Checkpoint.Meter.normalize
#print axioms Machine.Checkpoint.Meter.representative
#print axioms Machine.Checkpoint.Meter.countClosed
#print axioms Machine.Checkpoint.Meter.status
#print axioms Machine.Checkpoint.Meter.chargeBound
#print axioms Machine.Checkpoint.Meter.identified
#print axioms Machine.Checkpoint.Meter.equivalence
#print axioms Machine.Checkpoint.Meter.separated
#print axioms Machine.Checkpoint.Meter.packetClass
#print axioms Machine.Checkpoint.Meter.packetCount
namespace Machine.Checkpoint.Meter
open LastPaid Multi

def starts (n : Nat) : List Event → List Nat
| [] => [n]
| e::es => n :: starts (n+e.1) es

theorem startsCount (n : Nat) (es : List Event) :
    (starts n es).length = es.length+1 := by
  induction es generalizing n with
  | nil => rfl
  | cons e es ih => simp [starts,ih]

theorem startsIff (n g : Nat) (es : List Event) :
    g ∈ starts n es ↔ ∃ xs, xs <+: es ∧ g = n+cost xs := by
  induction es generalizing n with
  | nil => simp [starts,cost]
  | cons e es ih =>
    rw [starts,List.mem_cons,ih]
    constructor
    · rintro (rfl | ⟨xs,pre,rfl⟩)
      · exact ⟨[],by simp [cost]⟩
      · exact ⟨e::xs,by simpa using pre, by simp [cost,Nat.add_assoc]⟩
    · rintro ⟨xs,pre,rfl⟩
      cases xs with
      | nil => simp [cost]
      | cons a xs =>
        simp only [List.cons_prefix_cons] at pre
        obtain ⟨rfl,pre⟩ := pre
        exact Or.inr ⟨xs,pre,by simp [cost,Nat.add_assoc]⟩

theorem increasing (es : List Event) (n : Nat) (pos : ∀ e ∈ es, 0 < e.1) :
    (starts n es).Pairwise (· < ·) := by
  induction es generalizing n with
  | nil => simp [starts]
  | cons e es ih =>
    rw [starts,List.pairwise_cons]
    refine ⟨?_,ih _ (fun x h => pos x (by simp [h]))⟩
    intro k h
    obtain ⟨xs,_,rfl⟩ := (startsIff _ _ _).mp h
    have := pos e (by simp)
    omega

theorem uniqueStart (es : List Event) (s : State) (g : Nat) :
    ∃ h ∈ starts 0 es, observe h 0 s es = observe g 0 s es ∧
      ∀ k ∈ starts 0 es, observe k 0 s es = observe g 0 s es → k = h := by
  obtain ⟨_,_,eq⟩ := representative g s es
  refine ⟨cost (paid g 0 es),(startsIff _ _ _).mpr ⟨_,fundedPrefix g 0 es,by simp⟩,eq.symm,?_⟩
  intro k hk ok
  obtain ⟨xs,pre,rfl⟩ := (startsIff _ _ _).mp hk
  rw [Nat.zero_add] at ok ⊢
  have same := (equivalence _ _ _ _ _).mp (ok.trans eq)
  exact Nat.le_antisymm (Nat.le_of_not_lt (fun h => separated _ _ _ _ pre h same.symm))
    (Nat.le_of_not_lt (fun h => separated _ _ _ _ (fundedPrefix g 0 es) h same))

theorem packetStarts {bs : List Nat} {es : List Event} {p : Packet.Plan}
    (parsed : Packet.parse bs = some p) (dec : Packet.decode bs = some es) :
    (starts 0 es).Pairwise (· < ·) ∧
    (starts 0 es).length = 11+p.i+p.j+p.k ∧ (starts 0 es).length ≤ 67 := by
  have c := packetCount parsed dec
  refine ⟨increasing es 0 ?_,by rw [startsCount];omega⟩
  simp [Packet.decode,parsed,Packet.generated] at dec
  rw [← dec]
  simp [trace,lastWrites,saves,write,List.mem_replicate]
  grind
end Machine.Checkpoint.Meter
#print axioms Machine.Checkpoint.Meter.startsCount
#print axioms Machine.Checkpoint.Meter.startsIff
#print axioms Machine.Checkpoint.Meter.increasing
#print axioms Machine.Checkpoint.Meter.uniqueStart
#print axioms Machine.Checkpoint.Meter.packetStarts
