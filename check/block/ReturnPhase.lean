import Transit

namespace BurnFlow.Flow.Blackhole.ReturnPhase
open Transit Accounts.Transactions

-- Internal, non-burning credit with no rent or other deductions.
-- For a failed action at version 14 or later, the message balance is
-- restored before the fine is charged. The fine is capped by available funds.
inductive Phase where
  | skipped
  | failed (gas : Nat)
  | acted (gas : Nat) (success request : Bool) (fine available : Nat)

def gas : Phase → Nat
  | .skipped => 0
  | .failed g | .acted g .. => g

def fine : Phase → Nat
  | .acted _ false _ f a => min f a
  | _ => 0

def wants : Phase → Bool
  | .acted _ success request .. => !success && request
  | _ => true

structure Prices where
  full : Nat
  fraction : Fin 65536

def mine (q : Prices) := q.full * q.fraction.val / 65536

theorem bounded (q : Prices) : mine q ≤ q.full := by
  have h := Nat.mul_le_mul_left q.full (Nat.le_of_lt q.fraction.isLt)
  unfold mine
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by decide)]
  omega

inductive Decision where
  | disabled
  | noFunds
  | sent
  deriving DecidableEq

def decideReturn (p : Phase) (q : Prices) (m : Envelope) : Decision :=
  if m.bounce && wants p then
    if fine p > m.value.toNat ∨ m.value.toNat - fine p < q.full + gas p then .noFunds
    else .sent
  else .disabled

theorem eligible (p : Phase) (q : Prices) (m : Envelope) :
    decideReturn p q m = .sent ↔ m.bounce = true ∧ wants p = true ∧
      fine p + gas p + q.full ≤ m.value.toNat := by
  unfold decideReturn
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    split <;> simp [h] <;> omega
  · rename_i h
    simp only [Bool.and_eq_true] at h
    simp;intro a b;exact False.elim (h ⟨a,b⟩)

theorem insufficient (p : Phase) (q : Prices) (m : Envelope) :
    decideReturn p q m = .noFunds ↔ m.bounce = true ∧ wants p = true ∧
      m.value.toNat < fine p + gas p + q.full := by
  unfold decideReturn
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    split <;> simp [h] <;> omega
  · rename_i h
    simp only [Bool.and_eq_true] at h
    simp;intro a b;exact False.elim (h ⟨a,b⟩)

theorem disabled (p : Phase) (q : Prices) (m : Envelope) :
    decideReturn p q m = .disabled ↔ m.bounce = false ∨ wants p = false := by
  cases h : m.bounce <;> cases a : wants p <;> simp [decideReturn,h,a]
  split <;> simp

def paid (p : Phase) (q : Prices) := gas p + fine p + mine q

def reply (p : Phase) (q : Prices) (m : Envelope) (label time : Nat) : Envelope :=
  let rest := amount (q.full - mine q)
  ⟨label,m.dst,m.src,amount (m.value.toNat - fine p - gas p - q.full),
    rest,rest,time+1,false,true⟩

theorem exact (p : Phase) (q : Prices) (m : Envelope) (label time : Nat)
    (h : decideReturn p q m = .sent) :
    let r := reply p q m label time
    r.value.toNat + fine p + gas p + q.full = m.value.toNat ∧
    r.remaining.toNat + mine q = q.full ∧
    held (some r) + (amount (paid p q)).toNat = m.value.toNat ∧
    (amount (paid p q)).toNat = paid p q := by
  have bound := m.value.isLt
  have le := bounded q
  have ok := ((eligible p q m).mp h).2.2
  have small (n : Nat) (hn : n ≤ m.value.toNat) : (amount n).toNat = n :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hn bound))
  simp only [reply,held,paid]
  rw [small _ (by omega),small _ (by omega),small _ (by omega)]
  omega

def build (p : Phase) (q : Prices) (m : Envelope) (side : Bool)
    (label time before after : Nat) : Delivery :=
  let r := reply p q m label time
  let tx : Decoded := ⟨m.dst,time,0,0,0,before,after,0,⟨-1,m.dst,m.value,0⟩,
    amount (paid p q),1,[⟨r.value,r.remaining⟩]⟩
  ⟨side,m,m.remaining,tx,some r⟩

variable (v : Nat) (bal : Nat → Coin) (who : Bool → Source.Address)
    (p : Phase) (q : Prices) (m : Envelope) (side : Bool) (label time before after : Nat)

theorem economic (modern : 14 ≤ v) (h : decideReturn p q m = .sent)
    (restore : bal after = bal before)
    (safe : (bal before).toNat + m.value.toNat < 2^120) :
    localCheck v none bal (build p q m side label time before after).tx = true := by
  let t := (build p q m side label time before after).tx
  let r := receipt v none bal t
  have gate : 12 ≤ v := by omega
  have e : exported t + t.fee.toNat = m.value.toNat := by
    exact (exact p q m label time h).2.2.1
  have small : exported t < 2^120 := by omega
  have exp : r.exported.toNat = exported t :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt small)
  have noBurn : r.burned = 0 := by
    simp [r,receipt,Source.pair,Source.selected]
  have prep : Source.execute v (some none) r.message = some (0,m.value) := by
    simp [Source.execute,Source.prepare,Source.take,r,receipt,t,build,gate]
  have left : Settlement.funds (bal before) r = (bal before).toNat + m.value.toNat := rfl
  have right : Settlement.debits r = (bal before).toNat + m.value.toNat := by
    unfold Settlement.debits
    rw [noBurn,exp]
    change (bal after).toNat + exported t + t.fee.toNat + (0 : Coin).toNat = _
    rw [restore,Nat.add_assoc _ (exported t),e]
    simp
  have l : Settlement.funds (bal before) r < 2^120 := by rwa [left]
  have a : Settlement.debits r < 2^120 := by rwa [right]
  have pass := (Settlement.checkIff (bal before) r l a).mpr (left.trans right.symm)
  apply (localIff _ _ _ _).mpr
  refine ⟨⟨rfl,by change 1 < 2^15;decide,small⟩,?_⟩
  change Settlement.step v none m.dst (bal before) r = some r.balance
  have ch : r.message.chain = -1 := rfl
  have dest : r.message.destination = m.dst := rfl
  simp [Settlement.step,prep,gate,ch,dest,noBurn,l,a,pass]

def attempt (s : State) : Option State :=
  if 14 ≤ v ∧ decideReturn p q m = .sent then
    deliver v none bal who s (build p q m side label time before after)
  else none

theorem ready (s : State) (modern : 14 ≤ v)
    (restore : bal after = bal before) (safe : (bal before).toNat + m.value.toNat < 2^120)
    (pending : s.pending = some m) (distinct : who false ≠ who true)
    (src : m.src = who (!side)) (dst : m.dst = who side)
    (ceiling : m.remaining.toNat ≤ m.ceiling.toNat) (fresh : m.bounced = false)
    (position : before = s.position side) (later : time > m.created) :
    (attempt v bal who p q m side label time before after s).isSome = true ↔
      m.bounce = true ∧ wants p = true ∧ fine p + gas p + q.full ≤ m.value.toNat := by
  rw [← eligible,attempt]
  split
  · rename_i h
    obtain ⟨_,h⟩ := h
    have check := economic v bal p q m side label time before after modern h restore safe
    have enabled := ((eligible p q m).mp h).1
    let d := build p q m side label time before after
    have a : matchesInput who s d = true := by
      simp [matchesInput,d,build,pending,distinct,src,dst,ceiling,position,later]
    have b : backs d.output d.tx.outgoing = true := by simp [d,build,backs]
    have c : routed d.input.dst d.input.src d.input d.tx.time d.output = true := by
      simp [d,build,routed,reply,enabled,fresh]
    change (deliver v none bal who s d).isSome = true ↔ _
    change localCheck v none bal d.tx = true at check
    simp [deliver,a,b,c,check,h]
  · rename_i h
    simp;exact fun e => h ⟨modern,e⟩

theorem handoff {s u : State}
    (h : attempt v bal who p q m side label time before after s = some u) :
    u.pending = some (reply p q m label time) ∧ u.txFees = s.txFees + paid p q ∧
    u.routing = s.routing + m.remaining.toNat ∧ u.position side = after ∧
    Transit.total bal u = Transit.total bal s := by
  unfold attempt at h
  split at h
  · rename_i enabled
    obtain ⟨_,_,state,_,out,_,_,fees,route⟩ := binding v none bal who h
    refine ⟨out,?_,route,state,conserved v none bal who h⟩
    exact fees.trans (congrArg (s.txFees + ·) (exact p q m label time enabled.2).2.2.2)
  · contradiction

theorem roundTrip {s a b c d u : State} {send refund : Delivery}
    {initial : Envelope} {f g x y : Coin}
    (sent : deliver v none bal who s send = some a)
    (there : hop a initial f x = some b)
    (generated : attempt v bal who p q m side label time before after b = some c)
    (back : hop c (reply p q m label time) g y = some d)
    (last : deliver v none bal who d refund = some u) :
    refund.tx.before = send.tx.after ∧ refund.input.bounced = true ∧
    refund.input.dst = m.src ∧ refund.input.src = m.dst ∧
    refund.tx.message.value.toNat + fine p + gas p + q.full = m.value.toNat ∧
    Transit.total bal u = Transit.total bal s := by
  unfold attempt at generated
  split at generated
  · rename_i enabled
    obtain ⟨same,flag,dest,sender,_,cost⟩ := revisit v none bal who sent there generated back last rfl
    obtain ⟨_,_,value,_⟩ := bridge v none bal who generated back last
    exact ⟨same,flag,dest,sender,by rw [value];exact (exact p q m label time enabled.2).1,cost⟩
  · contradiction

namespace Example

private def input (n : Nat) : Envelope := ⟨1,2,1,amount n,5,3,1,true,false⟩
private def quote : Prices := ⟨8,32768⟩
private def refused := Phase.acted 2 false true 3 100
private def sample (n : Nat) (phase : Phase) :=
  let s : State := ⟨fun _ => 0,some (input n),0,0,0⟩
  (attempt 14 (fun _ => 100) (fun b => if b then 2 else 1)
    phase quote (input n) false 2 2 0 1 s).map fun u =>
    (u.txFees,u.routing,held u.pending,u.position false)

#guard decideReturn refused quote (input 12) = .noFunds
#guard decideReturn refused quote (input 13) = .sent
#guard decideReturn (.acted 0 false true 1 4) ⟨0,0⟩ (input 0) = .noFunds
#guard decideReturn (.acted 0 false true 1 0) ⟨0,0⟩ (input 0) = .sent
#guard decideReturn (.acted 1 false false 1 4) quote (input 12) = .disabled
#guard decideReturn (.acted 1 true true 1 4) quote (input 12) = .disabled
#guard decideReturn .skipped quote {input 12 with bounce := false} = .disabled
#guard sample 13 refused = some (9,3,4,1)
#guard sample 20 (.failed 2) = some (6,3,14,1)
#guard sample 20 .skipped = some (4,3,16,1)
#guard (sample 12 refused).isNone

end Example
end BurnFlow.Flow.Blackhole.ReturnPhase
#print axioms BurnFlow.Flow.Blackhole.ReturnPhase.bounded
#print axioms BurnFlow.Flow.Blackhole.ReturnPhase.eligible
#print axioms BurnFlow.Flow.Blackhole.ReturnPhase.insufficient
#print axioms BurnFlow.Flow.Blackhole.ReturnPhase.disabled
#print axioms BurnFlow.Flow.Blackhole.ReturnPhase.exact
#print axioms BurnFlow.Flow.Blackhole.ReturnPhase.economic
#print axioms BurnFlow.Flow.Blackhole.ReturnPhase.ready
#print axioms BurnFlow.Flow.Blackhole.ReturnPhase.handoff
#print axioms BurnFlow.Flow.Blackhole.ReturnPhase.roundTrip

namespace BurnFlow.Flow.Blackhole.ReturnPhase
open Transit

-- Every hop supplies its own charge and the remaining fee on the wire.
def forward (s : State) : List (Coin × Coin) → Option State
  | [] => some s
  | (fee,rest) :: xs => do
    let m ← s.pending
    let u ← hop s m fee rest
    forward u xs

def charges (xs : List (Coin × Coin)) := (xs.map fun x => x.1.toNat).sum

theorem trace {s u : State} {m : Envelope} {xs : List (Coin × Coin)}
    (pending : s.pending = some m) (ok : forward s xs = some u) :
    ∃ rest : Coin, u.pending = some {m with remaining := rest} ∧
      rest.toNat + charges xs = m.remaining.toNat ∧
      u.routing = s.routing + charges xs ∧ u.txFees = s.txFees ∧
      u.position = s.position ∧ u.burned = s.burned := by
  induction xs generalizing s m with
  | nil =>
    simp [forward] at ok
    subst u
    exact ⟨m.remaining,by simp [pending,charges]⟩
  | cons x xs ih =>
    obtain ⟨fee,rest⟩ := x
    simp only [forward,pending,Option.bind_some,Option.bind_eq_bind] at ok
    cases h : hop s m fee rest with
    | none => simp [h] at ok
    | some a =>
      have tail : forward a xs = some u := by simpa [h] using ok
      unfold hop at h
      split at h
      · rename_i cond
        cases h
        obtain ⟨r,wire,cost,route,paid,pos,burn⟩ := ih (m := {m with remaining := rest}) rfl tail
        refine ⟨r,wire,?_,?_,paid,pos,burn⟩
        · change r.toNat + charges xs = rest.toNat at cost
          have := cond.2.2
          simp [charges] at cost ⊢
          omega
        · simp [charges,Nat.add_assoc] at route ⊢
          exact route
      · contradiction

variable (v : Nat) (bal : Nat → Coin) (who : Bool → Source.Address)
    (p : Phase) (q : Prices) (m : Envelope) (side : Bool) (label time before after : Nat)

theorem refundTrace {s a b u : State} {xs : List (Coin × Coin)} {refund : Delivery}
    (generated : attempt v bal who p q m side label time before after s = some a)
    (path : forward a xs = some b)
    (last : deliver v none bal who b refund = some u) :
    refund.input = {reply p q m label time with remaining := refund.collected} ∧
    refund.tx.message.value.toNat + fine p + gas p + q.full = m.value.toNat ∧
    mine q + charges xs + refund.collected.toNat = q.full ∧
    u.routing = s.routing + m.remaining.toNat + (q.full - mine q) ∧
    u.txFees = s.txFees + paid p q + refund.tx.fee.toNat := by
  obtain ⟨out,fees,route,_,_⟩ := handoff v bal who p q m side label time before after generated
  obtain ⟨rest,wire,cost,steps,tx,_,_⟩ := trace out path
  obtain ⟨inp,_,_,_,_,got,val,paidTx,paidRoute⟩ := binding v none bal who last
  have eq := Option.some.inj (inp.symm.trans wire)
  rw [eq] at got val
  unfold attempt at generated
  split at generated
  · rename_i enabled
    obtain ⟨value,splitFee,_⟩ := exact p q m label time enabled.2
    change refund.collected = rest at got
    refine ⟨by rw [got,eq],by rw [val]; exact value,?_,?_,by rw [paidTx,tx,fees]⟩
    · rw [got]; omega
    · rw [paidRoute,steps,route,got]; omega
  · contradiction

#print axioms trace
def consistent (start : Coin) : List (Coin × Coin) → Prop
  | [] => True
  | (fee,rest) :: xs => rest.toNat + fee.toNat = start.toNat ∧ consistent rest xs

theorem forwardIff {s : State} {m : Envelope} (xs : List (Coin × Coin))
    (pending : s.pending = some m) (cap : m.remaining.toNat ≤ m.ceiling.toNat) :
    (forward s xs).isSome = true ↔ consistent m.remaining xs := by
  induction xs generalizing s m with
  | nil => simp [forward,consistent]
  | cons x xs ih =>
    obtain ⟨fee,rest⟩ := x
    by_cases h : rest.toNat + fee.toNat = m.remaining.toNat
    · let a := {s with pending := some {m with remaining := rest}, routing := s.routing + fee.toNat}
      have next : hop s m fee rest = some a := by simp [hop,pending,cap,h,a]
      have bound : rest.toNat ≤ m.ceiling.toNat := by omega
      simpa [forward,pending,next,consistent,h] using
        ih (s := a) (m := {m with remaining := rest}) rfl bound
    · simp [forward,pending,hop,consistent,h]

private def routeExample : State :=
  ⟨fun _ => 0,some ⟨7,1,2,10,5,5,1,false,true⟩,0,0,0⟩

#guard (forward routeExample [(2,3),(1,2),(2,0)]).map State.routing = some 5
#guard (forward routeExample [(2,3),(1,1),(2,0)]).isNone
#guard (forward routeExample []).map State.routing = some 0

#print axioms forwardIff
#print axioms refundTrace
end BurnFlow.Flow.Blackhole.ReturnPhase

namespace BurnFlow.Flow.Blackhole.ReturnPhase
open Transit

theorem collapse {s u : State} {m : Envelope} {xs : List (Coin × Coin)}
    (pending : s.pending = some m) (cap : m.remaining.toNat ≤ m.ceiling.toNat)
    (ok : forward s xs = some u) :
    (amount (charges xs)).toNat = charges xs ∧
    ∃ rest, hop s m (amount (charges xs)) rest = some u := by
  obtain ⟨r,wire,cost,route,fees,pos,burn⟩ := trace pending ok
  have fit : charges xs < 2^120 := Nat.lt_of_le_of_lt (by omega) m.remaining.isLt
  have eq : (amount (charges xs)).toNat = charges xs :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt fit)
  refine ⟨eq,r,?_⟩
  simp only [hop,pending,cap,eq,cost,and_self,ite_true]
  cases u
  simp_all

variable (v : Nat) (bal : Nat → Coin) (who : Bool → Source.Address)
    (p : Phase) (q : Prices) (m : Envelope) (side : Bool) (label time before after : Nat)

theorem emittedCap {s a : State} {send : Delivery} {initial : Envelope}
    (sent : deliver v none bal who s send = some a) (out : send.output = some initial) :
    a.pending = some initial ∧ initial.remaining.toNat ≤ initial.ceiling.toNat := by
  have wire := (binding v none bal who sent).2.2.2.2.1.trans out
  unfold deliver at sent
  split at sent
  · rename_i ok
    simp only [Bool.and_eq_true,out,routed,decide_eq_true_eq] at ok
    exact ⟨wire,ok.1.2.2.2.2.1⟩
  · contradiction

theorem routedRoundTrip {s a b c d u : State} {send refund : Delivery}
    {initial : Envelope} {there back : List (Coin × Coin)}
    (sent : deliver v none bal who s send = some a)
    (out : send.output = some initial)
    (outbound : forward a there = some b)
    (generated : attempt v bal who p q m side label time before after b = some c)
    (inbound : forward c back = some d)
    (last : deliver v none bal who d refund = some u) :
    m = {initial with remaining := m.remaining} ∧
    refund.tx.before = send.tx.after ∧
    refund.input = {reply p q m label time with remaining := refund.collected} ∧
    refund.tx.message.value.toNat + fine p + gas p + q.full = initial.value.toNat ∧
    charges there + m.remaining.toNat = initial.remaining.toNat ∧
    mine q + charges back + refund.collected.toNat = q.full ∧
    u.routing = s.routing + send.collected.toNat + initial.remaining.toNat + (q.full - mine q) ∧
    u.txFees = s.txFees + send.tx.fee.toNat + paid p q + refund.tx.fee.toNat ∧
    Transit.total bal u = Transit.total bal s := by
  obtain ⟨wire,cap⟩ := emittedCap v bal who sent out
  obtain ⟨_,x,hx⟩ := collapse wire cap outbound
  obtain ⟨pending,_,_,_,_⟩ := handoff v bal who p q m side label time before after generated
  obtain ⟨_,y,hy⟩ := collapse pending (by exact Nat.le_refl _) inbound
  obtain ⟨same,_,_,_,value,total⟩ :=
    roundTrip v bal who p q m side label time before after sent hx generated hy last
  obtain ⟨input,_,splitFee,route,fees⟩ :=
    refundTrace v bal who p q m side label time before after generated inbound last
  obtain ⟨r,received,cost,steps,tx,_,_⟩ := trace wire outbound
  obtain ⟨_,_,_,_,_,_,_,sentFee,sentRoute⟩ := binding v none bal who sent
  have eq : m = {initial with remaining := r} := by
    unfold attempt at generated
    split at generated
    · exact Option.some.inj ((binding v none bal who generated).1.symm.trans received)
    · contradiction
  have left : m.remaining = r := congrArg Envelope.remaining eq
  have ident : m.value = initial.value := by rw [eq]
  refine ⟨by rw [left];exact eq,same,input,by rw [← ident];exact value,?_,splitFee,?_,?_,total⟩
  · rw [left,Nat.add_comm];exact cost
  · rw [route,steps,sentRoute,left];omega
  · rw [fees,tx,sentFee]

namespace RouteExample

private def trial (there back : List (Coin × Coin)) (label before : Nat) := do
  let names := fun b : Bool => if b then (2 : Source.Address) else 1
  let balance := fun n : Nat => if n = 0 then (100 : Coin) else if n = 1 then 104 else 108
  let start : Envelope := ⟨1,2,1,20,5,3,1,true,false⟩
  let initial : Envelope := ⟨2,1,2,11,3,3,3,true,false⟩
  let send : Delivery := ⟨false,start,3,
    ⟨1,2,0,0,0,0,1,1,⟨-1,1,20,0⟩,2,1,[⟨11,3⟩]⟩,some initial⟩
  let refund : Delivery := ⟨false,⟨label,2,1,6,2,0,5,false,true⟩,0,
    ⟨1,6,0,2,1,before,3,3,⟨-1,1,6,0⟩,2,0,[]⟩,none⟩
  let s : State := ⟨fun _ => 0,some start,0,0,0⟩
  let a ← deliver 14 none balance names s send
  let b ← forward a there
  let c ← attempt 14 balance names (.failed 3) ⟨2,0⟩
    {initial with remaining := 1} true 3 4 0 0 b
  let d ← forward c back
  let u ← deliver 14 none balance names d refund
  pure (u.txFees,u.routing,held u.pending,Transit.total balance u)

#guard trial [(1,2),(1,1)] [(1,1),(1,0)] 3 1 = some (7,8,0,223)
#guard (trial [(1,2),(1,1)] [(1,1),(1,0)] 4 1).isNone
#guard (trial [(1,2),(1,1)] [(1,1),(1,0)] 3 0).isNone
#guard (trial [(1,2),(1,1)] [(1,0),(1,0)] 3 1).isNone

end RouteExample

#print axioms collapse
#print axioms emittedCap
#print axioms routedRoundTrip
end BurnFlow.Flow.Blackhole.ReturnPhase
