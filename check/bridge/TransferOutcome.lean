-- Appended after the shared decisions by check/decision_map.py.
-- Natural-number projection of the six transfer functions and their nine result fields.
section

namespace TransferBody
def fund (b : Nat) (credit : Nat) (cost : Nat) (due : Nat) («protected» : Bool) : Nat × Nat × Nat :=
  (let base := (b - cost); (let available := (if «protected» then base else (base + credit)); (let paid := (if (decide (available < due)) then available else due); (((base + credit) - paid), paid, (due - paid)))))
def fine (each : Nat) (cells : Nat) (funds : Nat) : Nat :=
  (if (decide (each = 0)) then 0 else (let limit := (funds / each); (let n := (if (decide (limit < cells)) then limit else cells); (n * each))))
def send (b : Nat) (value : Nat) (fee : Nat) (mine : Nat) (penalty : Nat) (pay : Bool) (ignore : Bool) : Nat × Nat × Nat × Nat × Nat :=
  (let debit := (if pay then (value + fee) else value); (if ((decide (b < debit)) || (decide (debit < fee))) then (let code := (if ignore then 2 else 3); (code, (b - penalty), penalty, 0, 0)) else (1, (b - debit), mine, (debit - fee), (fee - mine))))
def back (b : Nat) (credit : Nat) (gas : Nat) (fee : Nat) (mine : Nat) : Nat × Nat × Nat × Nat × Nat :=
  (if ((decide (credit < gas)) || (decide ((credit - gas) < fee))) then (5, (b - gas), 0, 0, 0) else (4, (b - credit), mine, ((credit - gas) - fee), (fee - mine)))
def process (mode : Nat) (kind : Nat) (b : Nat) (credit : Nat) (cost : Nat) (due : Nat) (gas : Nat) (value : Nat) (fee : Nat) (mine : Nat) (cell_price : Nat) (cells : Nat) (pay : Bool) (ignore : Bool) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (if (((decide (kind = 0)) || (((decide (mode = 0)) && (decide (kind = 1))))) || (decide (b < cost))) then (0, b, 0, 0, 0, 0, 0, 0, 0) else (let (available,paid,owed) := (fund b credit cost due (decide (mode = 1))); (if (decide (gas > available)) then (0, b, 0, 0, 0, 0, 0, 0, 0) else (let left := (available - gas); (let (status,balance,charge,out,carry) := (if (decide (kind = 4)) then (let funds := (if (pay || (decide (left < value))) then left else value); (let penalty := (fine (cell_price / 262144) cells funds); (send left value fee mine penalty pay ignore))) else (if ((decide (mode = 1)) && (decide (kind ≤ 2))) then (back available credit gas fee mine) else (6, left, 0, 0, 0))); (status, balance, owed, cost, paid, gas, charge, out, carry))))))
def book (pool : Nat) (arrived : Nat) (cost : Nat) (paid : Nat) (gas : Nat) (charge : Nat) : Nat × Nat :=
  (let fees := (((cost + paid)) + ((gas + charge))); (fees, ((pool + fees) + arrived)))
end TransferBody

namespace TransferOutcome
open Transfer
variable {A : Type}
def held (m : Option (Msg A)) : Nat × Nat :=
  match m with
  | none => (0,0)
  | some x => (x.value,x.fwdFee)

def status (a : Action) (b : Bounce) : Nat :=
  match a,b with
  | .sent,_ => 1
  | .ignored,_ => 2
  | .noFunds,_ => 3
  | .none,.sent => 4
  | .none,.noFunds => 5
  | .none,.none => 6

theorem lowerMin (m n : Nat) : (if m < n then m else n) = min n m := by split <;> omega

theorem fine (q : MsgPrices) (sz : Size) (amount : Nat) :
    TransferBody.fine (q.cell / 262144) sz.cells amount = q.fine sz amount := by
  simp only [TransferBody.fine,MsgPrices.fine,decide_eq_true_eq,Nat.div_div_eq_div_mul,lowerMin]
  rw [show (65536:Nat) * 4 = 262144 from rfl]
  split
  · rename_i e; rw [e,Nat.zero_mul]
  · exact Nat.mul_comm _ _

def posting (p : Prices A) (b : Nat) (s : Send A) :=
  let q := p.route s.dst
  let fee := q.forward s.size
  let amount := if s.payFees || decide (b < s.value) then b else s.value
  let fine := TransferBody.fine (q.cell / 262144) s.size.cells amount
  TransferBody.send b s.value fee (q.first fee) fine s.payFees s.ignoreErrors

theorem sendAll (p : Prices A) (self : A) (b : Nat) (s : Send A) :
    let r := send p self b s
    posting p b s = (status r.2.2.1 .none,r.1,r.2.1,held r.2.2.2) := by
  have no : ∀ x y : Nat, ¬ x+y < y := by intros;omega
  cases pay : s.payFees <;> cases ig : s.ignoreErrors <;>
    simp [posting,fine,TransferBody.send,send,pay,ig,lowerMin,Nat.min_comm,or_comm,no] <;>
    split <;> simp_all [status,held]

theorem backAll (p : Prices A) (self : A) (b gas : Nat) (m : Msg A) (sz : Size) :
    let q := p.route m.src
    let fee := q.forward sz
    let r := sendBack p self (b-gas) m.value gas m sz
    TransferBody.back b m.value gas fee (q.first fee) = (status .none r.2.2.1,r.1,r.2.1,held r.2.2.2) := by
  have test : ∀ f : Nat, (m.value < gas ∨ m.value - gas < f) ↔ m.value < gas + f := by intro;omega
  simp [TransferBody.back,sendBack,test]
  split <;> simp [status,held] <;> omega

theorem book (r : Outcome A) (pool arrived : Nat) :
    TransferBody.book pool arrived r.importFee r.rentFee r.gasFee r.sendFee =
      (r.fees,pool+arrived+r.fees) := by
  simp only [TransferBody.book,Outcome.fees,Prod.mk.injEq]
  omega
end TransferOutcome

namespace TransferOutcome
open Transfer
variable {A : Type}
abbrev Result := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

def observe (b : Nat) : Option (Outcome A) → Result
  | none => (0,b,0,0,0,0,0,0,0)
  | some r => (status r.action r.bounce,r.balance,r.owed,r.importFee,r.rentFee,r.gasFee,r.sendFee,held r.out)

def lower (p : Prices A) (b : Nat) (msg : Inbound A) (o : Observed A) :=
  let (mode,cost,route) := match msg with
    | .external sz => (0,p.msg.forward sz,p.msg)
    | .internal m => (if m.bounce then 1 else 2,0,p.route m.src)
  let (kind,gas,value,q,sz,pay,ig) := match o.compute with
    | .refused => (0,0,0,route,o.bounceSize,false,false)
    | .skipped => (1,0,0,route,o.bounceSize,false,false)
    | .failed g => (2,p.gas.fee g,0,route,o.bounceSize,false,false)
    | .done g none => (3,p.gas.fee g,0,route,o.bounceSize,false,false)
    | .done g (some s) => (4,p.gas.fee g,s.value,p.route s.dst,s.size,s.payFees,s.ignoreErrors)
  let fee := q.forward sz
  TransferBody.process mode kind b msg.credit cost o.rent gas value fee (q.first fee) q.cell sz.cells pay ig

theorem baseEq (b rent credit : Nat) :
    b + credit - min rent b = b - min rent b + credit := by omega

theorem funding (p : Prices A) (b rent : Nat) (msg : Inbound A) :
    let (cost,guarded) := match msg with
      | .external sz => (p.msg.forward sz,false)
      | .internal m => (0,m.bounce)
    (fund p b rent msg).map (fun x => (x.balance,x.rentFee,x.owed)) =
      if b < cost then none else some (TransferBody.fund b msg.credit cost rent guarded) := by
  cases msg with
  | external sz =>
    simp [fund,TransferBody.fund,lowerMin,Inbound.credit]
    split <;> simp
  | internal m =>
    cases e : m.bounce <;> simp [fund,TransferBody.fund,lowerMin,Inbound.credit,e,baseEq]

set_option maxHeartbeats 900000 in
theorem process (p : Prices A) (self : A) (b : Nat) (msg : Inbound A) (o : Observed A) :
    lower p b msg o = observe b (run p self b msg o) := by
  have snd := sendAll p self
  unfold posting at snd
  simp only [Bool.or_eq_true,decide_eq_true_eq] at snd
  have back := backAll p self
  dsimp only at back
  obtain ⟨due,comp,sz⟩ := o
  cases comp <;> try (rename_i opt; guard_hyp opt : Option (Send A); cases opt)
  all_goals
    cases msg <;> first
      | (rename_i m; guard_hyp m : Msg A; cases hb : m.bounce)
      | (rename_i s; by_cases cost : b < p.msg.forward s)
  all_goals
    as_aux_lemma =>
      simp [lower,TransferBody.process,TransferBody.fund,lowerMin,baseEq,run,fund,Inbound.credit,
      *,gt_iff_lt,observe]
      <;> (try split) <;> simp [status,held]
end TransferOutcome

namespace TransferOutcome
open Transfer
variable {A : Type}

def finish (pool arrived : Nat) (result : Result) :=
  let (code,bal,_,imp,rent,g,a,out,carry) := result
  if code = 0 then (bal,0,0,pool,arrived) else
    let pair := TransferBody.book pool arrived imp rent g a
    (bal,out,carry,pair.2,0)

theorem zero (a : Action) (b : Bounce) : status a b ≠ 0 := by cases a <;> cases b <;> decide

theorem refused (p : Prices A) (self : A) (b : Nat) (msg : Inbound A) (o : Observed A) :
    (lower p b msg o).1 = 0 ↔ run p self b msg o = none := by
  rw [process p self]
  cases run p self b msg o <;> simp [observe,zero]

theorem accepted {p : Prices A} {self : A} {b : Nat} {msg : Inbound A} {o : Observed A}
    {r : Outcome A} (ok : run p self b msg o = some r) (pool arrived : Nat) :
    finish pool arrived (lower p b msg o) =
      (r.balance,(held r.out).1,(held r.out).2,pool+arrived+r.fees,0) := by
  rw [process p self,ok]
  simp [finish,observe,zero,book]

theorem conserved {p : Prices A} (hp : p.Sane) (self : A) (b : Nat) (msg : Inbound A)
    (o : Observed A) (pool arrived : Nat) :
    let (bal,value,carry,collected,unspent) := finish pool arrived (lower p b msg o)
    let pending := if (lower p b msg o).1 = 0 then msg.credit else 0
    b + msg.credit + pool + arrived = bal + value + carry + collected + unspent + pending := by
  cases e : run p self b msg o with
  | none =>
    rw [process p self,e]
    simp [finish,observe]
    omega
  | some r =>
    have paid := run_conserves hp e
    have parts : (held r.out).1 + (held r.out).2 = heldBy r.out := by
      cases r.out <;> rfl
    have ne : (lower p b msg o).1 ≠ 0 := by rw [Ne,refused p self,e];simp
    rw [accepted e]
    simp only [ne,ite_false]
    omega
end TransferOutcome
end

#print axioms TransferOutcome.lowerMin
#print axioms TransferOutcome.fine
#print axioms TransferOutcome.sendAll
#print axioms TransferOutcome.backAll
#print axioms TransferOutcome.book
#print axioms TransferOutcome.baseEq
#print axioms TransferOutcome.funding
#print axioms TransferOutcome.process
#print axioms TransferOutcome.zero
#print axioms TransferOutcome.refused
#print axioms TransferOutcome.accepted
#print axioms TransferOutcome.conserved
