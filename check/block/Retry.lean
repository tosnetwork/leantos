import SelfRoute

namespace BurnFlow.Flow.Blackhole.SelfRoute
open Transit

variable (owner : Source.Address) (bal : Nat → Coin)

-- Only a single eligible, zero-fine mode-1 send. No ignore-errors bit.
abbrev eligibleSelf (s : State) (m : Envelope) (time : Nat) : Prop :=
  s.pending = none ∧ m.src = owner ∧ m.dst = owner ∧ m.created = time + 1 ∧
    m.bounced = false ∧ m.remaining.toNat ≤ m.ceiling.toNat

def attempt (s : State) (m : Envelope) (time after : Nat) (fee : Coin) :
    Option (Nat × State) :=
  if eligibleSelf owner s m time then
    if (bal (s.position false)).toNat < held (some m) + fee.toNat then
      some (37,s)
    else
      (send owner bal s m time after fee).map (fun u => (0,u))
  else none

variable {s a b u : State} {m r : Envelope} {time after : Nat} {fee : Coin}

theorem refused (valid : eligibleSelf owner s m time)
    (short : (bal (s.position false)).toNat < held (some m) + fee.toNat) :
    attempt owner bal s m time after fee = some (37,s) ∧
    send owner bal s m time after fee = none := by
  refine ⟨by simp [attempt,valid,short], ?_⟩
  unfold send
  split
  · rename_i h
    omega
  · rfl

theorem charged (valid : eligibleSelf owner s m time)
    (cost : (bal (s.position false)).toNat =
      (bal after).toNat + held (some m) + fee.toNat) :
    attempt owner bal s m time after fee =
      some (0,{s with position := fun _ => after, pending := some m, txFees := s.txFees + fee.toNat}) := by
  rcases valid with ⟨p,x,y,t,f,h⟩
  simp [attempt,eligibleSelf,send,p,x,y,t,f,h,cost]

theorem refusal_iff :
    attempt owner bal s m time after fee = some (37,a) ↔
      eligibleSelf owner s m time ∧
      (bal (s.position false)).toNat < held (some m) + fee.toNat ∧ a = s := by
  constructor
  · intro h
    unfold attempt at h
    split at h <;> try contradiction
    rename_i valid
    split at h
    · rename_i short
      exact ⟨valid,short,congrArg Prod.snd (Option.some.inj h).symm⟩
    · obtain ⟨_,_,hx⟩ := Option.map_eq_some_iff.mp h
      simp at hx
  · rintro ⟨valid,short,rfl⟩
    exact (refused owner bal valid short).1

theorem retry_credit {v t i : Nat} {f : Coin} {d : Delivery}
    (first : attempt owner bal s r t i f = some (37,a))
    (second : attempt owner bal a m time after fee = some (0,b))
    (credit : land v owner bal b d = some u) (done : d.output = none) :
    a = s ∧ d.input = m ∧ d.tx.before = after ∧ u.pending = none ∧
    u.position false = d.tx.after ∧ u.routing = s.routing + m.remaining.toNat ∧
    u.txFees = s.txFees + fee.toNat + d.tx.fee.toNat ∧ funds bal u = funds bal s := by
  have eq := ((refusal_iff owner bal).mp first).2.2
  subst a
  unfold attempt at second
  split at second <;> try contradiction
  split at second
  · simp at second
  obtain ⟨b',sentEq,h⟩ := Option.map_eq_some_iff.mp second
  have hb : b' = b := congrArg Prod.snd h
  subst b'
  obtain ⟨pos,pending,fees,rt,budget⟩ := sent owner bal sentEq
  obtain ⟨msg,_,_,before,last,empty,collected,paid,route,total⟩ := landed v owner bal credit
  have same := Option.some.inj (msg.symm.trans pending)
  exact ⟨rfl,same,before.trans pos,empty.trans done,last,by rw [route,rt,collected,same],
    by rw [paid,fees],total.trans budget⟩

#print axioms refused
#print axioms refusal_iff
#print axioms charged
#print axioms retry_credit
end BurnFlow.Flow.Blackhole.SelfRoute

namespace BurnFlow.Flow.Blackhole.SelfRoute.RetryExamples
open Transit
private def balanceAt (i : Nat) : Coin := if i = 0 then 100 else if i = 1 then 0 else 95
private def start : State := ⟨fun _ => 0,none,0,0,0⟩
private def paid : Envelope := ⟨1,8,8,95,3,3,4,false,false⟩
private def over := { paid with value := 96, created := 2 }
private def probe (m : Envelope) (time after : Nat) :=
  (attempt 8 balanceAt start m time after 2).map fun (code,s) =>
    (code,s.position false,held s.pending,s.txFees,funds balanceAt s)
private def retry (input : Envelope) (before : Nat) : Option (Nat × Bool × Nat × Nat × Nat) := do
  let some (37,a) := attempt 8 balanceAt start over 1 1 2 | none
  let some (0,b) := attempt 8 balanceAt a paid 3 1 2 | none
  let d : Delivery := ⟨false,input,3,
    ⟨8,5,77,0,0,before,2,0,⟨-1,8,95,0⟩,0,0,[]⟩,none⟩
  let u ← land 17 8 balanceAt b d
  return (u.position false,u.pending.isNone,u.txFees,u.routing,funds balanceAt u)

#guard probe over 1 1 = some (37,0,0,0,100)
#guard probe paid 3 1 = some (0,1,98,2,100)
#guard (probe paid 3 2).isNone
#guard (probe {over with bounced := true} 1 1).isNone
#guard (probe {over with ceiling := 2} 1 1).isNone
#guard (probe over 2 1).isNone
#guard retry paid 1 = some (2,true,2,3,100)
#guard (retry paid 0).isNone
#guard (retry over 1).isNone
end BurnFlow.Flow.Blackhole.SelfRoute.RetryExamples
