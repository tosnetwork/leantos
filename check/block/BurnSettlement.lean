import BurnSource

namespace BurnFlow.Flow.Blackhole.Settlement

open Source (Message Address)

-- A completed ordinary transaction. The credit is observed at execution,
-- not recovered from a serialized transaction.
structure Receipt where
  message : Message
  balance : Coin
  exported : Coin
  fee : Coin
  burned : Coin

def amounts (field : Receipt → Coin) (xs : List Receipt) :=
  (xs.map (fun x => (field x).toNat)).sum

def incoming (t : Receipt) := t.message.value
def debits (t : Receipt) := t.balance.toNat + t.exported.toNat + t.fee.toNat + t.burned.toNat
def funds (old : Coin) (t : Receipt) := old.toNat + (incoming t).toNat

-- A bounded projection of the final validator balance check.
def check (old : Coin) (t : Receipt) : Bool :=
  let left := checkedTotal old.toNat (incoming t).toNat
  let right := checkedTotal t.balance.toNat t.exported.toNat
  let right := checkedTotal right t.fee.toNat
  left == checkedTotal right t.burned.toNat

theorem checkIff (old : Coin) (t : Receipt)
    (l : funds old t < 2^120) (r : debits t < 2^120) :
    check old t = true ↔ funds old t = debits t := by
  unfold funds at l ⊢
  unfold debits at r ⊢
  have x : t.balance.toNat + t.exported.toNat < 2^120 := by omega
  have y : t.balance.toNat + t.exported.toNat + t.fee.toNat < 2^120 := by omega
  simp only [check,checkedTotal,l,r,x,y,ite_true,beq_iff_eq]

variable (v : Nat) (target : Option Address) (account : Address)

-- Recompute the amount and compare it with
-- the transaction's contribution. Version 12+ treats extra as flags.
def step (old : Coin) (t : Receipt) : Option Coin := do
  let result ← Source.execute v (some target) t.message
  if 12 ≤ v ∧ t.message.chain = -1 ∧ t.message.destination = account ∧
      result.1 = t.burned ∧ funds old t < 2^120 ∧ debits t < 2^120 ∧ check old t then
    some t.balance
  else none

def run (old : Coin) (xs : List Receipt) := xs.foldlM (step v target account) old

theorem accepted {old next : Coin} {t : Receipt}
    (ok : step v target account old t = some next) :
    next = t.balance ∧ funds old t = debits t ∧
    t.burned = (Source.pair v (some target) t.message).1 ∧
    (incoming t).toNat = Source.valueIn v t.message := by
  cases e : Source.execute v (some target) t.message with
  | none => simp [step,e] at ok
  | some p =>
    simp only [step,e,Option.bind_eq_bind,Option.bind_some] at ok
    split at ok
    · next good =>
      obtain ⟨modern,_,_,burn,l,r,pass⟩ := good
      have ready : Source.admitted v t.message := by
        apply (Source.precheck v t.message).mp
        unfold Source.execute at e
        cases q : Source.prepare v t.message <;> simp [q] at e ⊢
      rw [Source.source v _ _ ready] at e
      exact ⟨(Option.some.inj ok).symm,(checkIff old t l r).mp pass,
        by rw [Option.some.inj e];exact burn.symm,
        by simp [incoming,Source.valueIn,Nat.not_lt.mpr modern]⟩
    · contradiction

theorem path {old next : Coin} {xs : List Receipt}
    (ok : run v target account old xs = some next) :
    xs.map Receipt.burned = Source.credits v (some target) (xs.map Receipt.message) ∧
    old.toNat + amounts incoming xs = next.toNat + amounts Receipt.exported xs +
      amounts Receipt.fee xs + total (xs.map Receipt.burned) := by
  induction xs generalizing old with
  | nil =>
    have e : old = next := Option.some.inj ok
    simp [e,Source.credits,amounts,total]
  | cons t ts ih =>
    cases h : step v target account old t with
    | none => simp [run,List.foldlM_cons,h] at ok
    | some mid =>
      have more : run v target account mid ts = some next := by
        simpa [run,List.foldlM_cons,h] using ok
      obtain ⟨rfl,eq,b,_⟩ := accepted v target account h
      obtain ⟨rest,bal⟩ := ih more
      constructor
      · rw [List.map_cons,b,rest];rfl
      · unfold funds debits at eq
        simp only [amounts,total,List.map_cons,List.sum_cons] at bal ⊢
        omega

def sameKeys (xs ys : List Nat) :=
  decide xs.Nodup && decide ys.Nodup && xs.all ys.contains && ys.all xs.contains

theorem schedule {xs ys : List Nat} (same : sameKeys xs ys = true) :
    xs.Perm ys := by
  simp only [sameKeys,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at same
  obtain ⟨⟨⟨u,w⟩,f⟩,g⟩ := same
  exact (List.perm_ext_iff_of_nodup u w).mpr fun i => ⟨f i, g i⟩

theorem failed {old : Coin} {xs : List Receipt} (bad : run v target account old xs = none)
    (more : List Receipt) : run v target account old (xs ++ more) = none := by
  simp [run,List.foldlM_append] at bad ⊢
  rw [bad]
  simp

-- One account supplies all transaction fees and blackhole amounts here.
-- A common catalog binds both visits to the same successful executions.
theorem handoff (book : Nat → Receipt) (xs ys : List Nat)
    (same : sameKeys xs ys = true) (old next : Coin)
    (ok : run v target account old (xs.map book) = some next)
    (n d : BitVec 32) (b f c reward : Coin)
    (pos : 0 < d.toNat) (half : 2*n.toNat ≤ d.toNat) (small : n.toNat ≤ 256)
    (gross : amounts Receipt.fee (xs.map book) + f.toNat + reward.toNat + b.toNat < 2^120)
    (sub : c.toNat ≤ f.toNat)
    (room : feeLoss n d (amount (amounts Receipt.fee (xs.map book))) b f c +
      total ((xs.map book).map Receipt.burned) < 2^120) :
    let tx := xs.map book
    let a := amount (amounts Receipt.fee tx)
    let observed := Source.credits v (some target) ((ys.map book).map Receipt.message)
    ∃ loss keep,
      builder n d a b f c reward (tx.map Receipt.burned) = some (loss,keep) ∧
      validator n d a b f c reward observed = some (loss,keep) ∧
      loss < 2^120 ∧ keep < 2^120 ∧
      old.toNat + amounts incoming tx + f.toNat + reward.toNat + b.toNat =
        next.toNat + amounts Receipt.exported tx + keep + loss := by
  obtain ⟨origin,balance⟩ := path v target account ok
  have perm : ((xs.map book).map Receipt.burned).Perm
      (Source.credits v (some target) ((ys.map book).map Receipt.message)) := by
    rw [origin]
    exact (((schedule same).map book).map Receipt.message).map _
  have width : (amount (amounts Receipt.fee (xs.map book))).toNat =
      amounts Receipt.fee (xs.map book) :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
  obtain ⟨loss,keep,_,build,validate,l,k,sum⟩ := netCredits n d _ b f c reward pos half small
    (by rw [width];exact gross) sub _ _ perm room
  exact ⟨_,_,build,validate,l,k,by omega⟩

private def paid : Receipt := ⟨⟨-1,7,5,0⟩,amount 9,0,1,5⟩
private def more : Receipt := ⟨⟨-1,7,2,1⟩,amount 7,0,2,2⟩

#guard run 12 (some 7) 7 10 [paid,more] == some 7
#guard (run 12 (some 7) 7 10 [more,paid]).isNone
#guard (run 12 (some 7) 7 10 [paid,{more with balance := 8}]).isNone
#guard (run 12 (some 7) 7 10 [{paid with burned := 0, balance := 14}]).isNone
#guard run 12 (some 8) 7 10 [{paid with burned := 0, balance := 12, exported := 2}] == some 12
#guard sameKeys [1,2,3] [3,1,2]
#guard !(sameKeys [1,2,3] [1,2,2,3])
#guard !(sameKeys [1,2,3] [1,2,4])

end BurnFlow.Flow.Blackhole.Settlement
#print axioms BurnFlow.Flow.Blackhole.Settlement.checkIff
#print axioms BurnFlow.Flow.Blackhole.Settlement.accepted
#print axioms BurnFlow.Flow.Blackhole.Settlement.path
#print axioms BurnFlow.Flow.Blackhole.Settlement.schedule
#print axioms BurnFlow.Flow.Blackhole.Settlement.failed
#print axioms BurnFlow.Flow.Blackhole.Settlement.handoff
