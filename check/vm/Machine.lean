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
