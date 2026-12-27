import LaneQueue

-- The ledger omits queue order. The prefix condition restores it.
namespace BurnFlow.Flow.Blackhole.LaneQueue

abbrev Ledger := List Nat × Nat
def book (x : Ledger) (e : Event) : Option Ledger := do
  let (i,c,d,p) := match e with
    | .failed i c f p => (i,c,f,p)
    | .send m c f p => (m.lane,c,f + m.value + m.route,p)
    | .receive m f p => (m.lane,m.value,f,p)
  let b ← x.1[i]?
  guard (p + d = b + c)
  return (x.1.set i p, x.2 + collected e)

def books (x : Ledger) : List Event → Option Ledger
  | [] => some x
  | e :: es => (book x e).bind fun y => books y es

def ValidOrder (q : List Msg) (es : List Event) : Prop :=
  ∀ xs ys, es = xs ++ ys → ∃ rest, q ++ xs.flatMap emitted = xs.flatMap consumed ++ rest

def ledger (s : State) : Ledger := (s.accounts,s.fees)

theorem projected (s : State) (e : Event)
    (a : ∃ q, s.queue ++ emitted e = consumed e ++ q) :
    book (ledger s) e = (step s e).map ledger := by
  cases e with
  | failed i c f p =>
    cases b : s.accounts[i]? <;> simp [book, ledger, step, settle, b, collected]
    rfl
  | send m c f p =>
    cases b : s.accounts[m.lane]? <;> simp [book, ledger, step, settle, b, collected]
    rfl
  | receive m f p =>
    obtain ⟨q,h⟩ := a
    simp [emitted,consumed] at h
    cases b : s.accounts[m.lane]? <;> simp [book, ledger, step, settle, b, collected,h,guard]
    rfl

theorem ordered {s t : State} {es : List Event} (h : run s es = some t) :
    ValidOrder s.queue es := by
  intro xs ys eq
  rw [eq,cut] at h
  cases a : run s xs with
  | none => simp [a] at h
  | some u => exact ⟨u.queue,(fifo a).1⟩

theorem accounted {s t : State} {es : List Event} (h : run s es = some t) :
    books (ledger s) es = some (ledger t) := by
  induction es generalizing s with
  | nil => simp [run] at h; simp [h,books]
  | cons e es ih =>
    cases a : step s e with
    | none => simp [run,a] at h
    | some u =>
      rw [books,projected s e ⟨u.queue,(one a).1⟩,a]
      exact ih (s := u) (by simpa [run,a] using h)

theorem remaining {s u : State} {e : Event} {es : List Event}
    (a : step s e = some u) (h : ValidOrder s.queue (e :: es)) :
    ValidOrder u.queue es := by
  intro xs ys eq
  obtain ⟨r,w⟩ := h (e :: xs) ys (by simp [eq])
  simp only [List.flatMap_cons] at w
  rw [← List.append_assoc, (one a).1, List.append_assoc, List.append_assoc] at w
  exact ⟨r,List.append_cancel_left w⟩

theorem sufficient {s : State} {x : Ledger} {es : List Event}
    (h : ValidOrder s.queue es) (b : books (ledger s) es = some x) :
    ∃ t, run s es = some t ∧ ledger t = x := by
  induction es generalizing s with
  | nil => exact ⟨s,rfl,by simpa [books] using b⟩
  | cons e es ih =>
    obtain ⟨q,w⟩ := h [e] es rfl
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at w
    rw [books,projected s e ⟨q,w⟩] at b
    cases a : step s e with
    | none => simp [a] at b
    | some u =>
      obtain ⟨t,ht,rfl⟩ := ih (remaining a h) (by simpa [a] using b)
      exact ⟨t,by simp [run,a,ht],rfl⟩

theorem exactly {s t : State} {es : List Event} :
    run s es = some t ↔ ValidOrder s.queue es ∧
      books (ledger s) es = some (ledger t) ∧
      s.queue ++ es.flatMap emitted = es.flatMap consumed ++ t.queue := by
  constructor
  · exact fun h => ⟨ordered h,accounted h,(fifo h).1⟩
  · rintro ⟨h,b,a⟩
    obtain ⟨u,w,eq⟩ := sufficient h b
    have q := List.append_cancel_left ((fifo w).1.symm.trans a)
    cases u; cases t
    simp [ledger] at eq
    simp at q
    simp [w,q,eq.1,eq.2]

namespace Checks
def m : Msg := ⟨0,[4],3,1⟩
def s : State := ⟨[10],[],0⟩
def premature : List Event := [.receive m 1 12,.send m 0 1 7]
def short : List Event := [.send m 0 1 6,.receive m 1 8]

#guard books (ledger s) premature == some ([7],3)
#guard premature.flatMap emitted == premature.flatMap consumed
#guard (run s premature).isNone
#guard (books (ledger s) short).isNone
#guard short.flatMap emitted == short.flatMap consumed
#guard (run s short).isNone
#guard (run {s with queue := [m]} premature).isSome

end Checks
end BurnFlow.Flow.Blackhole.LaneQueue

-- A receipt identifies one offer under a separate uniqueness condition.
namespace BurnFlow.Flow.Blackhole.LaneQueue

theorem sameIndex {α : Type} {xs : List α} {i j : Nat} {a : α}
    (n : xs.Nodup) (x : xs[i]? = some a) (y : xs[j]? = some a) : i = j := by
  induction xs generalizing i j with
  | nil => simp at x
  | cons b bs ih =>
    obtain ⟨h,g⟩ := List.nodup_cons.mp n
    cases i <;> cases j
    · rfl
    · simp at x y
      exact False.elim (h (x.symm ▸ List.mem_of_getElem? y))
    · simp at x y
      exact False.elim (h (y.symm ▸ List.mem_of_getElem? x))
    · simp at x y
      exact congrArg Nat.succ (ih g x y)

def offered (s : State) (es : List Event) := s.queue ++ es.flatMap emitted

theorem receiptAt {s t : State} {es : List Event} {i : Nat} {m : Msg}
    (h : run s es = some t) (x : (es.flatMap consumed)[i]? = some m) :
    (offered s es)[i]? = some m := by
  have a := (List.getElem?_eq_some_iff.mp x).choose
  unfold offered
  rw [(fifo h).1,List.getElem?_append_left a,x]

theorem identify {s t : State} {es : List Event} {i j : Nat} {m k : Msg}
    (h : run s es = some t) (n : ((offered s es).map Msg.wire).Nodup)
    (x : (es.flatMap consumed)[i]? = some m)
    (y : (offered s es)[j]? = some k) (b : m.wire = k.wire) :
    i = j ∧ m = k := by
  have a := receiptAt h x
  have eq : i = j := sameIndex (a := m.wire) n
    (by simp [List.getElem?_map,a]) (by simp [List.getElem?_map,y,b])
  subst j
  exact ⟨rfl,Option.some.inj (a.symm.trans y)⟩

theorem outstanding {s t : State} {es : List Event} {i : Nat} {m : Msg}
    (h : run s es = some t) (x : t.queue[i]? = some m) :
    (offered s es)[(es.flatMap consumed).length + i]? = some m := by
  unfold offered
  rw [(fifo h).1,List.getElem?_append_right (by omega)]
  simpa using x

theorem disjoint {s t : State} {es : List Event} {i j : Nat} {m k : Msg}
    (h : run s es = some t) (n : ((offered s es).map Msg.wire).Nodup)
    (x : (es.flatMap consumed)[i]? = some m) (y : t.queue[j]? = some k) :
    m.wire ≠ k.wire := by
  intro b
  have eq := (identify h n x (outstanding h y) b).1
  have lt := (List.getElem?_eq_some_iff.mp x).choose
  omega

end BurnFlow.Flow.Blackhole.LaneQueue

-- Separate the spending account from the queued destination.
namespace BurnFlow.Flow.Blackhole.LaneQueue.Bridge

structure Entry where
  actor : Nat
  event : Event

def applyOne (s : State) (x : Entry) : Option State :=
  match x.event with
  | .send m c f p => do
    guard (x.actor ≠ m.lane ∧ m.lane < s.accounts.length)
    settle s x.actor c (f + m.value + m.route) p (s.queue ++ [m]) f
  | .failed i c f p => do
    guard (x.actor = i)
    step s (.failed i c f p)
  | .receive m f p => do
    guard (x.actor = m.lane)
    step s (.receive m f p)

def execute (s : State) : List Entry → Option State
  | [] => some s
  | x :: xs => (applyOne s x).bind fun t => execute t xs

theorem sendEffect {s t : State} {i c f p : Nat} {m : Msg}
    (a : applyOne s ⟨i,.send m c f p⟩ = some t) :
    i ≠ m.lane ∧ m.lane < s.accounts.length ∧
    settle s i c (f + m.value + m.route) p (s.queue ++ [m]) f = some t := by
  by_cases h : i ≠ m.lane ∧ m.lane < s.accounts.length
  · exact ⟨h.1,h.2,by simpa [applyOne,guard,h] using a⟩
  · simp [applyOne,guard,h,failure] at a

theorem writeOne {s t : State} {i c d p f : Nat} {q : List Msg}
    (a : settle s i c d p q f = some t) :
    t.accounts = s.accounts.set i p ∧ i < s.accounts.length := by
  unfold settle at a
  cases b : s.accounts[i]? with
  | none => simp [b] at a
  | some v =>
    by_cases h : p + d = v + c
    · simp [b,guard,h] at a
      subst t
      exact ⟨rfl,(List.getElem?_eq_some_iff.mp b).choose⟩
    · simp [b,guard,h,failure] at a

theorem noEarlyCredit {s t : State} {i c f p : Nat} {m : Msg}
    (a : applyOne s ⟨i,.send m c f p⟩ = some t) :
    t.accounts[m.lane]? = s.accounts[m.lane]? := by
  obtain ⟨ne,_,h⟩ := sendEffect a
  rw [(writeOne h).1]
  simp [ne]

theorem action {s t : State} {x : Entry} (a : applyOne s x = some t) :
    total t = total s + funding x.event ∧
    s.queue ++ emitted x.event = consumed x.event ++ t.queue ∧
    t.fees = s.fees + collected x.event := by
  obtain ⟨i,e⟩ := x
  cases e with
  | failed j c f p =>
    by_cases h : i = j
    · have g : step s (.failed j c f p) = some t := by simpa [applyOne,guard,h] using a
      exact ⟨conserved g,one g⟩
    · simp [applyOne,guard,h,failure] at a
  | receive m f p =>
    by_cases h : i = m.lane
    · have g : step s (.receive m f p) = some t := by simpa [applyOne,guard,h] using a
      exact ⟨conserved g,one g⟩
    · simp [applyOne,guard,h,failure] at a
  | send m c f p =>
    obtain ⟨_,_,g⟩ := sendEffect a
    have b := balance g
    rw [appendLocked] at b
    obtain ⟨hq,hf⟩ := settleFields g
    simp [funding,emitted,consumed,collected,hq,hf]
    omega

theorem trace {s t : State} {xs : List Entry} (a : execute s xs = some t) :
    total t = total s + ((xs.map Entry.event).map funding).sum ∧
    s.queue ++ (xs.map Entry.event).flatMap emitted =
      (xs.map Entry.event).flatMap consumed ++ t.queue ∧
    t.fees = s.fees + ((xs.map Entry.event).map collected).sum := by
  induction xs generalizing s with
  | nil => simp [execute] at a; simp [a]
  | cons x xs ih =>
    cases h : applyOne s x with
    | none => simp [execute,h] at a
    | some u =>
      obtain ⟨b,q,f⟩ := action h
      obtain ⟨v,r,g⟩ := ih (s := u) (by simpa [execute,h] using a)
      simp only [List.map_cons,List.flatMap_cons,List.sum_cons]
      rw [← List.append_assoc,q,List.append_assoc,r,List.append_assoc]
      exact ⟨by omega,rfl,by omega⟩

theorem receiptOrigin {s t : State} {xs : List Entry} {i j : Nat} {m k : Msg}
    (a : execute s xs = some t)
    (n : ((offered s (xs.map Entry.event)).map Msg.wire).Nodup)
    (x : ((xs.map Entry.event).flatMap consumed)[i]? = some m)
    (y : (offered s (xs.map Entry.event))[j]? = some k)
    (b : m.wire = k.wire) : i = j ∧ m = k := by
  have lt := (List.getElem?_eq_some_iff.mp x).choose
  have h : (offered s (xs.map Entry.event))[i]? = some m := by
    unfold offered
    rw [(trace a).2.1,List.getElem?_append_left lt,x]
  have eq : i = j := sameIndex (a := m.wire) n
    (by simp [List.getElem?_map,h]) (by simp [List.getElem?_map,y,b])
  subst j
  exact ⟨rfl,Option.some.inj (h.symm.trans y)⟩

end BurnFlow.Flow.Blackhole.LaneQueue.Bridge

namespace BurnFlow.Flow.Blackhole.LaneQueue
namespace RoutingChecks
open Bridge

def start : State := ⟨[10,7],[],0⟩
def msg : Msg := ⟨1,[8],3,1⟩
def pay : Entry := ⟨0,.send msg 0 1 5⟩
def take : Entry := ⟨1,.receive msg 1 9⟩

#guard Example.view (execute start [pay]) == some ([5,7],[msg],1)
#guard Example.view (execute start [pay,take]) == some ([5,9],[],3)
#guard (execute start [take,pay]).isNone
#guard (execute start [pay,{take with actor := 0}]).isNone
#guard (execute start [pay,⟨1,.receive {msg with route := 0} 1 9⟩]).isNone
#guard (execute start [pay,take,⟨1,.receive msg 1 11⟩]).isNone
#guard (execute start [⟨1,.send msg 0 1 2⟩]).isNone
#guard (execute start [⟨0,.send {msg with lane := 2} 0 1 5⟩]).isNone

-- An initial offer and a reissue can match by bytes. Success alone
-- does not supply the distinctness premise for receipt identification.
def repeatStart : State := {start with queue := [msg]}
#guard Example.view (execute repeatStart [take,pay]) == some ([5,9],[msg],3)
#guard !decide (((offered repeatStart [take.event,pay.event]).map Msg.wire).Nodup)

end RoutingChecks

#print axioms projected
#print axioms ordered
#print axioms accounted
#print axioms remaining
#print axioms sufficient
#print axioms exactly
#print axioms sameIndex
#print axioms receiptAt
#print axioms identify
#print axioms outstanding
#print axioms disjoint
#print axioms Bridge.sendEffect
#print axioms Bridge.writeOne
#print axioms Bridge.noEarlyCredit
#print axioms Bridge.action
#print axioms Bridge.trace
#print axioms Bridge.receiptOrigin
end BurnFlow.Flow.Blackhole.LaneQueue
