-- Accounting projection. Spend identifiers are opaque labels, and 'valid'
-- includes evidence checks and the identity of the tracked payout.
namespace Pool

structure State where
  debt : Nat
  leaves : Nat
  index : Nat
  held : Nat
  stage : Nat
  spent : List Nat
  deriving Repr

structure Event where
  op : Nat
  amount : Nat
  fee : Nat
  backing : Nat
  valid : Bool
  a : Nat
  b : Nat

def spends (e : Event) : Prop := e.op = 2 ∨ e.op = 3
instance (e : Event) : Decidable (spends e) := by unfold spends; infer_instance

def proposes (s : State) (e : Event) : Option State :=
  match e.op with
  | 1 =>
    if (e.amount > 0) then
      some {s with debt := s.debt + e.amount, leaves := s.leaves + 1}
    else none
  | 2 =>
    if (e.amount = 0 ∧ e.fee = 0) then
      some {s with leaves := s.leaves + 3, index := s.index + 2}
    else none
  | 3 =>
    if (e.amount > 0 ∧ e.fee > 0 ∧ s.stage = 0 ∧ e.amount + e.fee ≤ s.debt) then
      some {s with debt := s.debt - e.amount - e.fee, leaves := s.leaves + 3,
                   index := s.index + 2, held := s.held + 1, stage := 1}
    else none
  | 4 =>
    if (s.stage = 2 ∧ s.held > 0) then
      some {s with stage := 0, held := s.held - 1, debt := s.debt + (e.amount - e.fee),
                   leaves := s.leaves + (if e.fee < e.amount then 1 else 0)}
    else none
  | 5 =>
    if (s.stage = 1) then
      some {s with stage := 0}
    else none
  | 6 =>
    if (s.stage = 1) then
      some {s with stage := 2}
    else none
  | _ => none

def admitted (s : State) (e : Event) (t : State) : Prop :=
  e.valid = true ∧ t.debt ≤ e.backing ∧ t.debt < 2^120 ∧
  t.leaves + t.held ≤ 2^32 ∧ t.index ≤ 2^32 ∧
  (spends e → e.a ≠ e.b ∧ e.a ∉ s.spent ∧ e.b ∉ s.spent)

instance (s : State) (e : Event) (t : State) : Decidable (admitted s e t) := by
  unfold admitted
  infer_instance

def step (s : State) (e : Event) : Bool × State :=
  match proposes s e with
  | none => (false, s)
  | some t =>
    if admitted s e t then
      (true, {t with spent := if spends e then e.a :: e.b :: s.spent else s.spent})
    else (false, s)

theorem atomic (s : State) (e : Event) (h : (step s e).1 = false) :
    (step s e).2 = s := by
  unfold step at *
  split <;> simp_all
  split <;> simp_all

theorem backed (s : State) (e : Event) (h : (step s e).1 = true) :
    let t := (step s e).2
    t.debt ≤ e.backing ∧ t.debt < 2^120 ∧ t.leaves + t.held ≤ 2^32 ∧ t.index ≤ 2^32 := by
  unfold step at *
  split <;> simp_all
  split <;> simp_all
  simp_all [admitted]

theorem persists (s : State) (e : Event) {x : Nat} (hx : x ∈ s.spent) :
    x ∈ (step s e).2.spent := by
  cases p : proposes s e with
  | none => simpa [step, p] using hx
  | some t =>
    by_cases h : admitted s e t <;> by_cases g : spends e <;> simp [step,p,h,g,hx]

theorem consume (s : State) (e : Event) (he : spends e) (h : (step s e).1 = true) :
    e.a ≠ e.b ∧ e.a ∉ s.spent ∧ e.b ∉ s.spent ∧
    e.a ∈ (step s e).2.spent ∧ e.b ∈ (step s e).2.spent := by
  unfold step at *
  split <;> simp_all
  split <;> simp_all
  simp_all [admitted]

def run (s : State) (es : List Event) : State :=
  es.foldl (fun t e => (step t e).2) s

theorem retained (s : State) (es : List Event) {x : Nat} (hx : x ∈ s.spent) :
    x ∈ (run s es).spent := by
  induction es generalizing s with
  | nil => exact hx
  | cons e es ih => exact ih _ (persists s e hx)

theorem once (s : State) (e : Event) (es : List Event) (f : Event)
    (he : spends e) (hf : spends f) (h : (step s e).1 = true)
    (again : (step (run (step s e).2 es) f).1 = true) :
    f.a ≠ e.a ∧ f.a ≠ e.b ∧ f.b ≠ e.a ∧ f.b ≠ e.b := by
  obtain ⟨_, _, _, a, b⟩ := consume s e he h
  obtain ⟨_, x, y, _⟩ := consume _ f hf again
  have ha := retained _ es a
  have hb := retained _ es b
  exact ⟨fun h => x (h.symm ▸ ha), fun h => x (h.symm ▸ hb),
         fun h => y (h.symm ▸ ha), fun h => y (h.symm ▸ hb)⟩

theorem deposit (s : State) (e : Event) (op : e.op = 1) (h : (step s e).1 = true) :
    let t := (step s e).2
    t.debt = s.debt + e.amount ∧ t.leaves = s.leaves + 1 := by
  by_cases ok : e.amount > 0
  · simp only [step, proposes, op, ite_eq_left ok] at *
    split <;> simp_all
  · simp only [step, proposes, op, ite_eq_right ok] at h
    contradiction

theorem transfer (s : State) (e : Event) (op : e.op = 2) (h : (step s e).1 = true) :
    let t := (step s e).2
    t.debt = s.debt ∧ t.index = s.index + 2 ∧ t.leaves = s.leaves + 3 := by
  by_cases ok : e.amount = 0 ∧ e.fee = 0
  · simp only [step, proposes, op, ite_eq_left ok] at *
    split <;> simp_all
  · simp only [step, proposes, op, ite_eq_right ok] at h
    contradiction

theorem withdraw (s : State) (e : Event) (op : e.op = 3) (h : (step s e).1 = true) :
    let t := (step s e).2
    t.debt + e.amount + e.fee = s.debt ∧ t.held = s.held + 1 := by
  by_cases ok : e.amount > 0 ∧ e.fee > 0 ∧ s.stage = 0 ∧ e.amount + e.fee ≤ s.debt
  · simp only [step, proposes, op, ite_eq_left ok] at *
    split <;> simp_all <;> omega
  · simp only [step, proposes, op, ite_eq_right ok] at h
    contradiction

theorem recover (s : State) (e : Event) (op : e.op = 4) (h : (step s e).1 = true) :
    let t := (step s e).2
    t.debt + min e.amount e.fee = s.debt + e.amount ∧ t.held + 1 = s.held := by
  by_cases ok : s.stage = 2 ∧ s.held > 0
  · simp only [step, proposes, op, ite_eq_left ok] at *
    split <;> simp_all <;> split <;> simp_all <;> omega
  · simp only [step, proposes, op, ite_eq_right ok] at h
    contradiction

theorem cash (b v fees out carry : Nat) (h : fees + out + carry ≤ b + v) :
    b + v - (fees + out + carry) + fees + out + carry = b + v := by omega


-- Only positive, bound decisions authorize an accounting step.
inductive Verdict where
  | accepted | refused | error
  deriving DecidableEq

def gate (s : State) (e : Event) (result : Verdict) (bound : Bool) :=
  step s {e with valid := e.valid && bound && decide (result = .accepted)}

theorem unauthorized (s : State) (e : Event) (v : Verdict) (bound : Bool)
    (h : v ≠ .accepted ∨ bound = false ∨ e.valid = false) :
    gate s e v bound = (false, s) := by
  unfold gate step
  split
  · rfl
  · rcases h with h | h | h <;> simp [admitted, h]

theorem authorized (s : State) (e : Event) :
    gate s e .accepted true = step s e := by simp [gate]

example : (gate ⟨0,0,1,0,0,[]⟩ ⟨2,0,0,0,true,1,2⟩ .accepted true).1 = true := by decide
end Pool
#print axioms Pool.atomic
#print axioms Pool.backed
#print axioms Pool.once
#print axioms Pool.withdraw
#print axioms Pool.recover
#print axioms Pool.cash
#print axioms Pool.deposit
#print axioms Pool.transfer
#print axioms Pool.unauthorized
#print axioms Pool.authorized

namespace Payments
-- A serialised receipt history is sufficient to recover the map. The
-- conditional ledger receives already authenticated delivery observations.
structure Book where
  pool : Pool.State
  phase : Nat → Nat

structure Notice where
  key : Nat
  op : Nat
  amount : Nat
  fee : Nat
  backing : Nat

def edge : Nat → Nat → Option Nat
  | 0, 3 => some 1
  | 1, 6 => some 2
  | 1, 5 => some 3
  | 2, 4 => some 4
  | _, _ => none

def post (s : Book) (e : Notice) : Bool × Book :=
  let p := s.phase e.key
  match edge p e.op with
  | none => (false,s)
  | some q =>
    let input : Pool.Event := ⟨e.op,e.amount,e.fee,e.backing,true,2*e.key,2*e.key+1⟩
    let result := Pool.step {s.pool with stage := p} input
    if result.1 then
      (true, ⟨result.2,fun k => if k = e.key then q else s.phase k⟩)
    else (false,s)

def trace (s : Book) (xs : List Notice) :=
  xs.foldl (fun b e => (post b e).2) s

theorem stable (s : Book) (e : Notice) (k : Nat) (h : k ≠ e.key) :
    (post s e).2.phase k = s.phase k := by
  unfold post
  dsimp only
  split
  · rfl
  · split <;> simp [h]

theorem terminal (s : Book) (e : Notice) (h : 3 ≤ s.phase e.key) :
    post s e = (false,s) := by
  obtain ⟨n, hn⟩ : ∃ n, s.phase e.key = n+3 := ⟨s.phase e.key-3, by omega⟩
  simp [post, hn, edge]

theorem retained (s : Book) (xs : List Notice) (k : Nat) (h : 3 ≤ s.phase k) :
    (trace s xs).phase k = s.phase k := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    have same : (post s e).2.phase k = s.phase k := by
      by_cases he : k = e.key
      · subst k
        rw [terminal s e h]
      · exact stable s e k he
    exact (ih _ (same.symm ▸ h)).trans same

theorem once (s : Book) (e : Notice) (xs : List Notice) (f : Notice)
    (h : (post s e).1 = true) (last : e.op = 4 ∨ e.op = 5) (key : f.key = e.key) :
    post (trace (post s e).2 xs) f = (false,trace (post s e).2 xs) := by
  have done : 3 ≤ (post s e).2.phase e.key := by
    unfold post at *
    dsimp only at *
    split
    · simp_all
    · rename_i q he
      have high : 3 ≤ q := by
        unfold edge at he
        split at he <;> simp_all <;> omega
      split <;> simp_all
  apply terminal
  rw [key, retained _ _ _ done]
  exact done

theorem resume (s : Book) (xs ys : List Notice) :
    trace (trace s xs) ys = trace s (xs ++ ys) := by
  simp [trace]

def start : Book := ⟨⟨100, 4, 1, 0, 0, []⟩, fun _ => 0⟩
example :
    let b := trace start [⟨1,3,10,1,100⟩,⟨2,3,10,1,100⟩,⟨2,5,0,0,100⟩,
      ⟨1,6,0,0,100⟩,⟨1,4,9,2,100⟩,⟨1,4,9,2,100⟩]
    b.phase 1 = 4 ∧ b.phase 2 = 3 ∧ b.pool.debt = 85 ∧ b.pool.held = 1 := by decide
end Payments
#print axioms Payments.stable
#print axioms Payments.terminal
#print axioms Payments.retained
#print axioms Payments.once
#print axioms Payments.resume
