namespace Block

-- IDs are local names for authenticated cell hashes, with zero reserved for absence.
structure Tx where
  account : Nat
  before : Nat
  after : Nat
  prior : Nat
  hash : Nat
  lt : Nat
  fee : Nat
  aborted : Nat
  exit : Nat
  bounce : Nat
  input : Nat
  outputs : List Nat

structure State where
  code : Nat
  last : Nat → Option Tx
  fees : Nat
  received : Nat
  sent : List Nat

def empty (code : Nat) : State := ⟨code,fun _ => none,0,0,[]⟩

def linked (t : Tx) : Option Tx → Bool
  | none => true
  | some p => t.before == p.after && t.prior == p.hash && decide (p.lt < t.lt)

def step (s : State) (t : Tx) : State :=
  if s.code ≠ 0 then s
  else if linked t (s.last t.account) then
    ⟨0,fun a => if a = t.account then some t else s.last a,
      s.fees + t.fee,s.received + (if t.input = 0 then 0 else 1),s.sent ++ t.outputs⟩
  else {s with code := 8}

def publish (old post : Nat) (s : State) : Nat × Nat × Nat × List Nat :=
  if s.code = 0 then (post,s.fees,s.received,s.sent) else (old,0,0,[])

theorem rollback (s : State) (old post : Nat) (h : s.code ≠ 0) :
    publish old post s = (old,0,0,[]) := by simp [publish,h]

theorem stopped (s : State) (xs : List Tx) (h : s.code ≠ 0) :
    xs.foldl step s = s := by
  induction xs with
  | nil => rfl
  | cons t ts ih => simpa [step,h] using ih

theorem applied (s : State) (t : Tx) (h : (step s t).code = 0) :
    s.code = 0 ∧ linked t (s.last t.account) = true ∧
    (step s t).last t.account = some t ∧
    (step s t).fees = s.fees + t.fee ∧
    (step s t).sent = s.sent ++ t.outputs := by
  unfold step at *
  split <;> simp_all
  split <;> simp_all

theorem broken (s : State) (t p : Tx) (ok : s.code = 0)
    (prev : s.last t.account = some p)
    (bad : t.before ≠ p.after ∨ t.prior ≠ p.hash ∨ t.lt ≤ p.lt) :
    (step s t).code = 8 := by
  simp [step,ok,prev,linked]
  split <;> simp_all <;> omega

theorem ordered (s : State) (xs : List Tx) (h : (xs.foldl step s).code = 0) :
    (xs.foldl step s).fees = s.fees + (xs.map Tx.fee).sum ∧
    (xs.foldl step s).sent = s.sent ++ xs.flatMap Tx.outputs := by
  induction xs generalizing s with
  | nil => simp
  | cons t ts ih =>
    have h' : (ts.foldl step (step s t)).code = 0 := h
    have hstep : (step s t).code = 0 := by
      by_cases hb : (step s t).code = 0
      · exact hb
      · rw [stopped _ _ hb] at h'
        exact h'
    obtain ⟨_,_,_,fee,out⟩ := applied _ _ hstep
    obtain ⟨fees,outs⟩ := ih _ h'
    simp [fees,outs,fee,out,Nat.add_assoc]

example : publish 7 8 (empty 0) = (8,0,0,[]) := rfl
example : publish 7 8 (empty 1) = (7,0,0,[]) := rfl
end Block
#print axioms Block.rollback
#print axioms Block.stopped
#print axioms Block.applied
#print axioms Block.broken
#print axioms Block.ordered
