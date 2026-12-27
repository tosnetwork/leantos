import BurnTransactions

namespace BurnFlow.Flow.Blackhole.Transit
open Source (Address)
open Accounts.Transactions

-- A single outstanding message between two distinct masterchain accounts.
-- The label identifies the message cell. Routing can change the remaining
-- fee but preserves the cell, including its forwarding fee ceiling.
structure Envelope where
  label : Nat
  src : Address
  dst : Address
  value : Coin
  ceiling : Coin
  remaining : Coin
  created : Nat
  bounce : Bool
  bounced : Bool
  deriving DecidableEq

structure State where
  position : Bool → Nat
  pending : Option Envelope
  txFees : Nat
  routing : Nat
  burned : Nat

structure Delivery where
  side : Bool
  input : Envelope
  collected : Coin
  tx : Decoded
  output : Option Envelope

def held : Option Envelope → Nat
  | none => 0
  | some m => m.value.toNat + m.remaining.toNat

def backs : Option Envelope → List Outgoing → Bool
  | none, [] => true
  | some m, [x] => decide (m.value = x.value ∧ m.remaining = x.forwarding)
  | _, _ => false

theorem backed (t : Decoded) (o : Option Envelope) (h : backs o t.outgoing = true) :
    exported t = held o := by
  unfold exported
  cases o <;> cases e : t.outgoing with
  | nil => simp [backs,held,e] at *
  | cons x xs =>
    cases xs <;> simp [backs,held,e] at * <;> simp_all

def routed (sender dest : Address) (prev : Envelope) (time : Nat) : Option Envelope → Bool
  | none => true
  | some m => decide (m.src = sender ∧ m.dst = dest ∧ m.created = time+1 ∧
      m.remaining.toNat ≤ m.ceiling.toNat ∧
      (m.bounced = true → prev.bounce = true ∧ prev.bounced = false ∧ m.bounce = false))

variable (v : Nat) (target : Option Address) (bal : Nat → Coin) (who : Bool → Address)

def total (s : State) :=
  (bal (s.position false)).toNat + (bal (s.position true)).toNat +
    held s.pending + s.txFees + s.routing + s.burned

def matchesInput (s : State) (d : Delivery) : Bool :=
  let m := d.input
  let t := d.tx
  decide (s.pending = some m ∧ who false ≠ who true ∧ m.src = who (!d.side) ∧
    m.dst = who d.side ∧ m.remaining.toNat ≤ m.ceiling.toNat ∧
    d.collected = m.remaining ∧ t.owner = m.dst ∧ t.before = s.position d.side ∧
    t.message.value = m.value ∧ t.message.destination = m.dst ∧ t.time > m.created)

def deliver (s : State) (d : Delivery) : Option State :=
  if matchesInput who s d && backs d.output d.tx.outgoing &&
    routed d.input.dst d.input.src d.input d.tx.time d.output &&
    localCheck v target bal d.tx then
    some ⟨fun i => if i = d.side then d.tx.after else s.position i,
      d.output,s.txFees + d.tx.fee.toNat,s.routing + d.collected.toNat,
      s.burned + (receipt v target bal d.tx).burned.toNat⟩
  else none

theorem binding {s u : State} {d : Delivery} (h : deliver v target bal who s d = some u) :
    s.pending = some d.input ∧ d.tx.before = s.position d.side ∧
    u.position d.side = d.tx.after ∧ u.position (!d.side) = s.position (!d.side) ∧
    u.pending = d.output ∧ d.collected = d.input.remaining ∧
    d.tx.message.value = d.input.value ∧ u.txFees = s.txFees + d.tx.fee.toNat ∧
    u.routing = s.routing + d.collected.toNat := by
  unfold deliver at h
  split at h
  · rename_i ok
    cases h
    simp only [Bool.and_eq_true,matchesInput,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨a,_,_,_,_,b,_,c,dv,_⟩,_⟩,_⟩,_⟩ := ok
    exact ⟨a,c,by simp,by cases d.side <;> simp,rfl,b,dv,rfl,rfl⟩
  · contradiction

theorem conserved {s u : State} {d : Delivery} (h : deliver v target bal who s d = some u) :
    total bal u = total bal s := by
  obtain ⟨a,b,_,_,_,c,dv,_⟩ := binding v target bal who h
  unfold deliver at h
  split at h
  · rename_i ok
    cases h
    simp only [Bool.and_eq_true] at ok
    have eq := (source v target bal ok.2).2.2.2.2
    rw [backed _ _ ok.1.1.2,b,dv] at eq
    cases e : d.side <;> simp only [total,a,held,c,e,Bool.false_eq_true,Bool.true_eq_false,
      ite_false,ite_true] at * <;> omega
  · contradiction

theorem returned {s u : State} {d : Delivery} {m : Envelope}
    (h : deliver v target bal who s d = some u) (out : d.output = some m)
    (bounce : m.bounced = true) :
    m.src = d.input.dst ∧ m.dst = d.input.src ∧ m.created = d.tx.time+1 ∧
    d.input.bounce = true ∧ d.input.bounced = false ∧ m.bounce = false := by
  unfold deliver at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true,out,routed,decide_eq_true_eq] at ok
    obtain ⟨a,b,c,_,f⟩ := ok.1.2
    exact ⟨a,b,c,f bounce⟩
  · contradiction

def hop (s : State) (m : Envelope) (fee rest : Coin) : Option State :=
  if s.pending = some m ∧ m.remaining.toNat ≤ m.ceiling.toNat ∧
      rest.toNat + fee.toNat = m.remaining.toNat then
    some {s with pending := some {m with remaining := rest}, routing := s.routing + fee.toNat}
  else none

theorem transit {s u : State} {m : Envelope} {fee rest : Coin}
    (h : hop s m fee rest = some u) :
    s.pending = some m ∧ u.pending = some {m with remaining := rest} ∧
    u.position = s.position ∧ u.routing = s.routing + fee.toNat ∧
    rest.toNat + fee.toNat = m.remaining.toNat ∧ total bal u = total bal s := by
  unfold hop at h
  split at h
  · rename_i ok
    cases h
    refine ⟨ok.1,rfl,rfl,rfl,ok.2.2,?_⟩
    simp only [total,held,ok.1]
    omega
  · contradiction

theorem bridge {s a b u : State} {d e : Delivery} {m : Envelope} {fee rest : Coin}
    (start : deliver v target bal who s d = some a)
    (route : hop a m fee rest = some b)
    (finish : deliver v target bal who b e = some u) :
    d.output = some m ∧ e.input = {m with remaining := rest} ∧
    e.tx.message.value = m.value ∧ e.collected.toNat + fee.toNat = m.remaining.toNat ∧
    u.routing = s.routing + d.collected.toNat + m.remaining.toNat ∧
    u.txFees = s.txFees + d.tx.fee.toNat + e.tx.fee.toNat ∧ total bal u = total bal s := by
  obtain ⟨_,_,_,_,o,_,_,f,r⟩ := binding v target bal who start
  obtain ⟨p,q,_,t,j,l⟩ := transit bal route
  obtain ⟨i,_,_,_,_,z,x,y,w⟩ := binding v target bal who finish
  have eq := Option.some.inj (i.symm.trans q)
  rw [eq] at z x
  refine ⟨o.symm.trans p,eq,x,?_,?_,?_,?_⟩
  · rw [z];exact j
  · rw [w,t,r,z];simp only;omega
  · rw [y,show b.txFees = a.txFees by unfold hop at route;split at route <;> cases route;rfl,f]
  · exact (conserved v target bal who finish).trans (l.trans (conserved v target bal who start))

inductive Action where
  | forward (m : Envelope) (fee rest : Coin)
  | land (d : Delivery)

def applyOne (s : State) : Action → Option State
  | .forward m fee rest => hop s m fee rest
  | .land d => deliver v target bal who s d

def path (s : State) (xs : List Action) := xs.foldlM (applyOne v target bal who) s

theorem chain {s u : State} {xs : List Action} (h : path v target bal who s xs = some u) :
    total bal u = total bal s := by
  unfold path at h
  induction xs generalizing s with
  | nil => cases h;rfl
  | cons x xs ih =>
    cases eq : applyOne v target bal who s x with
    | none => simp [eq] at h
    | some mid =>
      simp [eq] at h
      apply (ih h).trans
      cases x with
      | forward => exact (transit bal eq).2.2.2.2.2
      | land => exact conserved v target bal who eq

theorem settled {s u : State} {xs : List Action} (h : path v target bal who s xs = some u)
    (done : u.pending = none) :
    (bal (u.position false)).toNat + (bal (u.position true)).toNat +
      u.txFees + u.routing + u.burned = total bal s := by
  simpa [total,done,held] using chain v target bal who h

theorem alternating {s a b u : State} {d e : Delivery} {m : Envelope} {fee rest : Coin}
    (start : deliver v target bal who s d = some a)
    (route : hop a m fee rest = some b)
    (finish : deliver v target bal who b e = some u) :
    e.side = !d.side := by
  obtain ⟨out,input,_⟩ := bridge v target bal who start route finish
  unfold deliver at start finish
  split at start <;> try contradiction
  rename_i x
  split at finish <;> try contradiction
  rename_i y
  simp only [Bool.and_eq_true,matchesInput,decide_eq_true_eq,out,routed] at x
  simp only [Bool.and_eq_true,matchesInput,decide_eq_true_eq,input] at y
  obtain ⟨_,diff,src,_⟩ := x.1.1.1
  have eq := y.1.1.1.2.2.2.1.symm.trans (x.1.2.2.1.trans src)
  cases he : e.side <;> cases hd : d.side <;> simp_all

theorem revisit {s a b c d u : State} {send receive refund : Delivery}
    {m r : Envelope} {f g x y : Coin}
    (first : deliver v target bal who s send = some a)
    (there : hop a m f x = some b)
    (second : deliver v target bal who b receive = some c)
    (back : hop c r g y = some d)
    (last : deliver v target bal who d refund = some u)
    (bounce : r.bounced = true) :
    refund.tx.before = send.tx.after ∧ refund.input.bounced = true ∧
    refund.input.dst = receive.input.src ∧ refund.input.src = receive.input.dst ∧
    u.routing = s.routing + send.collected.toNat + m.remaining.toNat + r.remaining.toNat ∧
    total bal u = total bal s := by
  have opp := alternating v target bal who first there second
  have same := alternating v target bal who second back last
  rw [opp,Bool.not_not] at same
  obtain ⟨_,_,firstPost,_⟩ := binding v target bal who first
  obtain ⟨_,_,_,keep,_⟩ := binding v target bal who second
  obtain ⟨_,before,_,_,_,_,_,_,step⟩ := binding v target bal who last
  obtain ⟨_,_,t,_,_,_⟩ := transit bal there
  obtain ⟨_,_,p,q,j,_⟩ := transit bal back
  obtain ⟨_,_,_,_,cost,_,left⟩ := bridge v target bal who first there second
  obtain ⟨out,input,_,collect,_,_,right⟩ := bridge v target bal who second back last
  obtain ⟨sender,dest,_⟩ := returned v target bal who second out bounce
  rw [opp,Bool.not_not] at keep
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [before,same,p,keep,t,firstPost]
  · rw [input];exact bounce
  · rw [input];exact dest
  · rw [input];exact sender
  · omega
  · exact right.trans ((transit bal there).2.2.2.2.2.trans (conserved v target bal who first))

namespace Example
private def start : State := ⟨fun _ => 0,some ⟨1,2,1,20,5,3,1,true,false⟩,0,0,0⟩
private def names (b : Bool) : Address := if b then 2 else 1
private def balance (n : Nat) : Coin := if n = 0 then 100 else if n = 1 then 104
  else if n = 2 then 102 else 108
private def one : Envelope := ⟨2,1,2,11,3,3,3,true,false⟩
private def two : Envelope := ⟨3,2,1,6,2,2,5,false,true⟩
private def send : Delivery := ⟨false,⟨1,2,1,20,5,3,1,true,false⟩,3,
  ⟨1,2,0,0,0,0,1,1,⟨-1,1,20,0⟩,2,1,[⟨11,3⟩]⟩,some one⟩
private def receive : Delivery := ⟨true,{one with remaining := 2},2,
  ⟨2,4,0,0,0,0,2,2,⟨-1,2,11,0⟩,1,1,[⟨6,2⟩]⟩,some two⟩
private def refund : Delivery := ⟨false,{two with remaining := 1},1,
  ⟨1,6,0,2,1,1,3,3,⟨-1,1,6,0⟩,2,0,[]⟩,none⟩

private def trial (f : Coin) (inbound final : Delivery) :=
  (path 12 none balance names start [.land send,.forward one f 2,.land inbound,
    .forward two 1 1,.land final]).map fun s =>
      (s.position false,s.position true,s.txFees,s.routing,s.burned,held s.pending)

#guard trial 1 receive refund = some (3,2,5,8,0,0)
#guard (trial 2 receive refund).isNone
#guard (trial 1 {receive with collected := 1} refund).isNone
#guard (trial 1 {receive with input := {receive.input with label := 3}} refund).isNone
#guard (trial 1 {receive with output := some {two with dst := 2}} refund).isNone
#guard (trial 1 receive {refund with tx := {refund.tx with before := 0}}).isNone
#guard (trial 1 receive {refund with input := {refund.input with bounced := false}}).isNone
#guard (trial 1 receive {refund with tx := {refund.tx with fee := 3}}).isNone

end Example
end BurnFlow.Flow.Blackhole.Transit
#print axioms BurnFlow.Flow.Blackhole.Transit.backed
#print axioms BurnFlow.Flow.Blackhole.Transit.binding
#print axioms BurnFlow.Flow.Blackhole.Transit.conserved
#print axioms BurnFlow.Flow.Blackhole.Transit.returned
#print axioms BurnFlow.Flow.Blackhole.Transit.transit
#print axioms BurnFlow.Flow.Blackhole.Transit.bridge
#print axioms BurnFlow.Flow.Blackhole.Transit.chain
#print axioms BurnFlow.Flow.Blackhole.Transit.settled
#print axioms BurnFlow.Flow.Blackhole.Transit.alternating
#print axioms BurnFlow.Flow.Blackhole.Transit.revisit
