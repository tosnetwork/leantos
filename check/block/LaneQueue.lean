import Std
namespace BurnFlow.Flow.Blackhole.LaneQueue

structure Msg where
  lane : Nat
  wire : List Nat
  value : Nat
  route : Nat
  deriving DecidableEq

structure State where
  accounts : List Nat
  queue : List Msg
  fees : Nat

def locked (q : List Msg) := (q.map fun m => m.value + m.route).sum

def total (s : State) := s.accounts.sum + locked s.queue + s.fees

inductive Event where
  | failed (lane credit fee post : Nat)
  | send (m : Msg) (credit fee post : Nat)
  | receive (m : Msg) (fee post : Nat)

def funding : Event → Nat
  | .failed _ c _ _ | .send _ c _ _ => c
  | .receive .. => 0

def settle (s : State) (i credit charge post : Nat) (q : List Msg)
    (collected : Nat) : Option State := do
  let b ← s.accounts[i]?
  guard (post + charge = b + credit)
  return ⟨s.accounts.set i post, q, s.fees + collected⟩

def step (s : State) : Event → Option State
  | .failed i c f p => settle s i c f p s.queue f
  | .send m c f p =>
    settle s m.lane c (f + m.value + m.route) p (s.queue ++ [m]) f
  | .receive m f p => do
    let h :: tail := s.queue | none
    guard (h = m)
    settle s m.lane m.value f p tail (f + m.route)

theorem replace {xs : List Nat} {i b : Nat} (h : xs[i]? = some b) (p : Nat) :
    (xs.set i p).sum + b = xs.sum + p := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp at h; simp [h]; omega
    | succ i =>
      simp at h
      have := ih h
      simp
      omega

theorem balance {s t : State} {i c f p a : Nat} {q : List Msg}
    (h : settle s i c f p q a = some t) :
    total t + f + locked s.queue = total s + c + locked q + a := by
  unfold settle at h
  cases hb : s.accounts[i]? with
  | none => simp [hb] at h
  | some b =>
    by_cases e : p + f = b + c
    · simp [hb, guard, e] at h
      subst t
      have := replace hb p
      unfold total
      dsimp
      omega
    · simp [hb, guard, e, failure] at h

theorem appendLocked (q : List Msg) (m : Msg) :
    locked (q ++ [m]) = locked q + (m.value + m.route) := by
  simp [locked, List.sum_append]

theorem frontLocked (q : List Msg) (m : Msg) :
    locked (m :: q) = m.value + m.route + locked q := by
  simp [locked]

theorem delivered {s t : State} {m : Msg} {f p : Nat}
    (h : step s (.receive m f p) = some t) :
    ∃ q, s.queue = m :: q ∧ settle s m.lane m.value f p q (f + m.route) = some t := by
  cases e : s.queue with
  | nil => simp [step, e] at h
  | cons x xs =>
    by_cases a : x = m
    · subst x
      exact ⟨xs, rfl, by simpa [step, e, guard] using h⟩
    · simp [step, e, guard, a, failure] at h

theorem conserved {s t : State} {e : Event} (h : step s e = some t) :
    total t = total s + funding e := by
  cases e with
  | failed i c f p =>
    have := balance (show settle s i c f p s.queue f = some t from h)
    simp only [funding]
    omega
  | send m c f p =>
    have := balance (show settle s m.lane c (f + m.value + m.route) p
      (s.queue ++ [m]) f = some t from h)
    rw [appendLocked] at this
    simp only [funding]
    omega
  | receive m f p =>
    obtain ⟨q,hq,u⟩ := delivered h
    have := balance u
    rw [hq, frontLocked] at this
    simp only [funding]
    omega

def run (s : State) : List Event → Option State
  | [] => some s
  | e :: es => (step s e).bind fun u => run u es

theorem path {s t : State} {es : List Event} (h : run s es = some t) :
    total t = total s + (es.map funding).sum := by
  induction es generalizing s with
  | nil => simp [run] at h; simp [h]
  | cons e es ih =>
    cases a : step s e with
    | none => simp [run, a] at h
    | some u =>
      have z := ih (s := u) (by simpa [run, a] using h)
      rw [conserved a] at z
      simp [z, Nat.add_assoc]

theorem rejectWrong {s : State} {m : Msg} {f p : Nat}
    (h : s.queue.head? ≠ some m) : step s (.receive m f p) = none := by
  cases e : step s (.receive m f p) with
  | none => rfl
  | some t =>
    obtain ⟨q,hq,_⟩ := delivered e
    exact False.elim (h (by simp [hq]))

theorem closes {s t : State} {es : List Event} (h : run s es = some t)
    (a : s.queue = []) (b : t.queue = []) :
    t.accounts.sum + t.fees = s.accounts.sum + s.fees + (es.map funding).sum := by
  simpa [total, a, b, locked] using path h

theorem cut (s : State) (xs ys : List Event) :
    run s (xs ++ ys) = (run s xs).bind (fun u => run u ys) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons e es ih => cases a : step s e <;> simp [run, a, ih]

def emitted : Event → List Msg
  | .send m .. => [m]
  | _ => []

def consumed : Event → List Msg
  | .receive m .. => [m]
  | _ => []

def collected : Event → Nat
  | .failed _ _ f _ | .send _ _ f _ => f
  | .receive m f _ => f + m.route

theorem settleFields {s t : State} {i c f p a : Nat} {q : List Msg}
    (h : settle s i c f p q a = some t) :
    t.queue = q ∧ t.fees = s.fees + a := by
  unfold settle at h
  cases hb : s.accounts[i]? with
  | none => simp [hb] at h
  | some b =>
    by_cases e : p + f = b + c
    · simp [hb, guard, e] at h
      subst t
      exact ⟨rfl,rfl⟩
    · simp [hb, guard, e, failure] at h

theorem one {s t : State} {e : Event} (h : step s e = some t) :
    s.queue ++ emitted e = consumed e ++ t.queue ∧
    t.fees = s.fees + collected e := by
  cases e with
  | failed i c f p =>
    obtain ⟨hq,hf⟩ := settleFields (show settle s i c f p s.queue f = some t from h)
    simp [hq,hf,emitted,consumed,collected]
  | send m c f p =>
    obtain ⟨hq,hf⟩ := settleFields (show settle s m.lane c (f + m.value + m.route) p
      (s.queue ++ [m]) f = some t from h)
    simp [hq,hf,emitted,consumed,collected]
  | receive m f p =>
    obtain ⟨q,eq,a⟩ := delivered h
    obtain ⟨hq,hf⟩ := settleFields a
    simp [eq,hq,hf,emitted,consumed,collected]

theorem fifo {s t : State} {es : List Event} (h : run s es = some t) :
    s.queue ++ es.flatMap emitted = es.flatMap consumed ++ t.queue ∧
    t.fees = s.fees + (es.map collected).sum := by
  induction es generalizing s with
  | nil => simp [run] at h; simp [h]
  | cons e es ih =>
    cases a : step s e with
    | none => simp [run, a] at h
    | some u =>
      obtain ⟨hq,hf⟩ := one a
      obtain ⟨eq,ef⟩ := ih (s := u) (by simpa [run, a] using h)
      constructor
      · simp only [List.flatMap_cons]
        rw [← List.append_assoc, hq, List.append_assoc, eq, List.append_assoc]
      · simp [ef,hf,Nat.add_assoc]

theorem fullyDelivered {s t : State} {es : List Event} (h : run s es = some t)
    (a : s.queue = []) (b : t.queue = []) :
    es.flatMap emitted = es.flatMap consumed := by
  simpa [a,b] using (fifo h).1

#print axioms replace
#print axioms balance
#print axioms appendLocked
#print axioms frontLocked
#print axioms delivered
#print axioms conserved
#print axioms path
#print axioms rejectWrong
#print axioms closes
#print axioms cut
#print axioms settleFields
#print axioms one
#print axioms fifo
#print axioms fullyDelivered

namespace Example

def a : Msg := ⟨0,[1],5,2⟩
def b : Msg := ⟨1,[1],5,2⟩
def start : State := ⟨[10,9],[],0⟩
def waiting : State := ⟨[2,1],[a,b],2⟩
def sendBoth := [Event.send a 0 1 2, .send b 0 1 1]
def receiveBoth := [Event.receive a 1 6, .receive b 1 5]
def view (s : Option State) := s.map fun t => (t.accounts,t.queue,t.fees)

#guard view (run start sendBoth) == some ([2,1],[a,b],2)
#guard view (run waiting receiveBoth) == some ([6,5],[],8)
#guard (run waiting [.receive b 1 5]).isNone
#guard (run waiting [.receive a 1 6, .receive a 1 10]).isNone
#guard (run waiting [.receive {a with wire := [2]} 1 6]).isNone
#guard (run waiting [.receive {a with route := 1} 1 6]).isNone
#guard (run waiting [.receive {a with value := 4} 1 5]).isNone
#guard (run start [.failed 2 0 1 0]).isNone
#guard (run start [.send a 0 1 4]).isNone
#guard view (run start [.failed 0 4 1 13, .send a 0 1 5, .receive a 1 9]) == some ([9,9],[],5)

end Example

end BurnFlow.Flow.Blackhole.LaneQueue
