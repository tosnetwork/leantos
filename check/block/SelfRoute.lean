import ReturnPhase

namespace BurnFlow.Flow.Blackhole.SelfRoute
open Transit Accounts.Transactions ReturnPhase

-- The false slot is the only account. The true slot is never read.
variable (v : Nat) (owner : Source.Address) (bal : Nat → Coin)

def funds (s : State) : Nat :=
  (bal (s.position false)).toNat + held s.pending + s.txFees + s.routing + s.burned

-- Send from an already funded account, with the local fee supplied separately.
def send (s : State) (m : Envelope) (time after : Nat) (fee : Coin) : Option State :=
  if s.pending = none ∧ m.src = owner ∧ m.dst = owner ∧ m.created = time + 1 ∧
     m.bounced = false ∧ m.remaining.toNat ≤ m.ceiling.toNat ∧
     (bal (s.position false)).toNat = (bal after).toNat + held (some m) + fee.toNat then
    some {s with position := fun _ => after, pending := some m, txFees := s.txFees + fee.toNat}
  else none

theorem sent {s u : State} {m : Envelope} {time after : Nat} {fee : Coin}
    (h : send owner bal s m time after fee = some u) :
    u.position false = after ∧ u.pending = some m ∧
    u.txFees = s.txFees + fee.toNat ∧ u.routing = s.routing ∧ funds bal u = funds bal s := by
  unfold send at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  simp only [funds,ok.1,held] at *
  omega

theorem forwarded {s u : State} {m : Envelope} {fee rest : Coin}
    (h : hop s m fee rest = some u) :
    u.txFees = s.txFees ∧ funds bal u = funds bal s := by
  obtain ⟨_,_,pos,_,_,eq⟩ := transit bal h
  unfold Transit.total at eq
  rw [pos] at eq
  constructor
  · unfold hop at h
    split at h <;> cases h
    rfl
  · unfold funds
    rw [pos]
    omega

def accepts (s : State) (d : Delivery) : Bool :=
  let m := d.input
  let t := d.tx
  decide (s.pending = some m ∧ d.side = false ∧ m.src = owner ∧ m.dst = owner ∧
    m.remaining.toNat ≤ m.ceiling.toNat ∧ d.collected = m.remaining ∧
    t.owner = owner ∧ t.before = s.position false ∧
    t.message.value = m.value ∧ t.message.destination = owner ∧ t.time > m.created)

def land (s : State) (d : Delivery) : Option State :=
  if accepts owner s d && backs d.output d.tx.outgoing &&
      routed owner owner d.input d.tx.time d.output && localCheck v none bal d.tx then
    some {s with
      position := fun _ => d.tx.after, pending := d.output,
      txFees := s.txFees + d.tx.fee.toNat, routing := s.routing + d.collected.toNat,
      burned := s.burned + (receipt v none bal d.tx).burned.toNat}
  else none

theorem landed {s u : State} {d : Delivery} (h : land v owner bal s d = some u) :
    s.pending = some d.input ∧ d.input.src = owner ∧ d.input.dst = owner ∧
    d.tx.before = s.position false ∧ u.position false = d.tx.after ∧
    u.pending = d.output ∧ d.collected = d.input.remaining ∧
    u.txFees = s.txFees + d.tx.fee.toNat ∧ u.routing = s.routing + d.collected.toNat ∧
    funds bal u = funds bal s := by
  unfold land at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  simp only [Bool.and_eq_true,accepts,decide_eq_true_eq] at ok
  obtain ⟨pending,_,src,dst,_,fee,_,before,value,_⟩ := ok.1.1.1
  have eq := (source v none bal ok.2).2.2.2.2
  rw [backed _ _ ok.1.1.2,before,value] at eq
  refine ⟨pending,src,dst,before,rfl,rfl,fee,rfl,rfl,?_⟩
  simp only [funds,pending,held,fee] at *
  omega

theorem bridge {s b u : State} {m : Envelope} {fee rest : Coin} {d : Delivery}
    (route : hop s m fee rest = some b)
    (finish : land v owner bal b d = some u) :
    d.input = {m with remaining := rest} ∧ d.tx.before = s.position false ∧
    u.routing = s.routing + m.remaining.toNat ∧
    u.txFees = s.txFees + d.tx.fee.toNat ∧ funds bal u = funds bal s := by
  obtain ⟨_,q,pos,routing,sum,_⟩ := transit bal route
  obtain ⟨start,_,_,before,_,_,collected,tx,rt,eq⟩ := landed v owner bal finish
  have input := Option.some.inj (start.symm.trans q)
  obtain ⟨tx0,f⟩ := forwarded bal route
  rw [input] at collected
  refine ⟨input,by rw [before,pos],?_,by rw [tx,tx0],eq.trans f⟩
  rw [rt,routing,collected]
  simp only
  omega

theorem refund_ready {s : State} {p : Phase} {q : Prices} {m : Envelope}
    {label time after : Nat} (modern : 14 ≤ v)
    (pending : s.pending = some m) (src : m.src = owner) (dst : m.dst = owner)
    (fresh : m.bounced = false) (later : time > m.created)
    (ceiling : m.remaining.toNat ≤ m.ceiling.toNat)
    (restore : bal after = bal (s.position false))
    (safe : (bal (s.position false)).toNat + m.value.toNat < 2^120)
    (enabled : m.bounce = true) (request : wants p = true)
    (enough : fine p + gas p + q.full ≤ m.value.toNat) :
    (land v owner bal s (build p q m false label time (s.position false) after)).isSome = true := by
  have h := (eligible p q m).mpr ⟨enabled,request,enough⟩
  have check := economic v bal p q m false label time (s.position false) after modern h restore safe
  rw [land]
  simp only [check]
  simp [accepts,backs,build,routed,reply,src,dst,enabled,fresh,ceiling,later,pending]

theorem roundtrip {s a b c d u : State} {m r : Envelope} {time after : Nat}
    {localFee f x g y : Coin} {receive refund : Delivery}
    (first : send owner bal s m time after localFee = some a)
    (there : hop a m f x = some b)
    (second : land v owner bal b receive = some c)
    (back : hop c r g y = some d)
    (last : land v owner bal d refund = some u)
    (bounce : r.bounced = true) (done : refund.output = none) :
    receive.tx.before = after ∧ refund.tx.before = receive.tx.after ∧
    receive.output = some r ∧ refund.input.bounced = true ∧
    u.position false = refund.tx.after ∧ u.pending = none ∧
    u.routing = s.routing + m.remaining.toNat + r.remaining.toNat ∧
    u.txFees = s.txFees + localFee.toNat + receive.tx.fee.toNat + refund.tx.fee.toNat ∧
    funds bal u = funds bal s := by
  obtain ⟨post,_,tx0,r0,h0⟩ := sent owner bal first
  obtain ⟨_,before,r1,tx1,h1⟩ := bridge v owner bal there second
  obtain ⟨_,_,_,_,post1,out,_⟩ := landed v owner bal second
  obtain ⟨pending,_⟩ := transit bal back
  obtain ⟨input,prior,r2,tx2,h2⟩ := bridge v owner bal back last
  obtain ⟨_,_,_,_,post2,out2,_⟩ := landed v owner bal last
  exact ⟨before.trans post,prior.trans post1,out.symm.trans pending,by rw [input];exact bounce,
    post2,out2.trans done,by rw [r2,r1,r0],by rw [tx2,tx1,tx0],h2.trans (h1.trans h0)⟩

inductive Event where
  | emit (m : Envelope) (time after : Nat) (fee : Coin)
  | forward (m : Envelope) (fee rest : Coin)
  | receive (d : Delivery)

def runOne (s : State) : Event → Option State
  | .emit m time after fee => send owner bal s m time after fee
  | .forward m fee rest => hop s m fee rest
  | .receive d => land v owner bal s d

def run (s : State) (xs : List Event) := xs.foldlM (runOne v owner bal) s

theorem chain {s u : State} {xs : List Event} (h : run v owner bal s xs = some u) :
    funds bal u = funds bal s := by
  unfold run at h
  induction xs generalizing s with
  | nil => cases h;rfl
  | cons x xs ih =>
    cases eq : runOne v owner bal s x with
    | none => simp [eq] at h
    | some mid =>
      simp [eq] at h
      apply (ih h).trans
      cases x with
      | emit => exact (sent owner bal eq).2.2.2.2
      | forward => exact (forwarded bal eq).2
      | receive => exact (landed v owner bal eq).2.2.2.2.2.2.2.2.2

theorem settled {s u : State} {xs : List Event} (h : run v owner bal s xs = some u)
    (done : u.pending = none) :
    (bal (u.position false)).toNat + u.txFees + u.routing + u.burned = funds bal s := by
  simpa [funds,done,held] using chain v owner bal h

namespace Example
private def balAt (i : Nat) : Coin := if i = 0 then 100 else if i = 3 then 88 else 70
private def initial : State := ⟨fun _ => 0,none,0,0,0⟩
private def m : Envelope := ⟨1,8,8,25,3,3,2,true,false⟩
private def receive := build (.failed 2) ⟨5,32768⟩ m false 2 3 1 2
private def r := reply (.failed 2) ⟨5,32768⟩ m 2 3
private def refund : Delivery :=
  ⟨false,r,3,⟨8,5,0,0,0,2,3,0,⟨-1,8,18,0⟩,0,0,[]⟩,none⟩
private def trial (out : Envelope) (inbound final : Delivery) :=
  (run 17 8 balAt initial [.emit out 1 1 2,.forward m 0 3,.receive inbound,
    .forward r 0 3,.receive final]).map fun s =>
      (s.position false,s.txFees,s.routing,s.burned,held s.pending,funds balAt s)
#guard trial m receive refund = some (3,6,6,0,0,100)
#guard (trial {m with dst := 9} receive refund).isNone
#guard (trial m {receive with side := true} refund).isNone
#guard (trial m {receive with collected := 2} refund).isNone
#guard (trial m {receive with tx := {receive.tx with before := 2}} refund).isNone
#guard (trial m receive {refund with tx := {refund.tx with before := 1}}).isNone
#guard (trial m receive {refund with input := {r with bounced := false}}).isNone
#guard (trial m receive {refund with tx := {refund.tx with fee := 1}}).isNone
end Example
end BurnFlow.Flow.Blackhole.SelfRoute
#print axioms BurnFlow.Flow.Blackhole.SelfRoute.sent
#print axioms BurnFlow.Flow.Blackhole.SelfRoute.forwarded
#print axioms BurnFlow.Flow.Blackhole.SelfRoute.landed
#print axioms BurnFlow.Flow.Blackhole.SelfRoute.bridge
#print axioms BurnFlow.Flow.Blackhole.SelfRoute.refund_ready
#print axioms BurnFlow.Flow.Blackhole.SelfRoute.roundtrip
#print axioms BurnFlow.Flow.Blackhole.SelfRoute.chain
#print axioms BurnFlow.Flow.Blackhole.SelfRoute.settled
