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
