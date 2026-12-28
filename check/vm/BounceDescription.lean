import BounceDecision

namespace Machine.BounceDescription
open Machine.AddressStore Machine.BounceDecision
open BurnFlow.Flow.Blackhole.ReturnPhase

abbrev Bits := List Bool

def takeWord (n : Nat) (xs : Bits) : Option (Nat × Bits) :=
  if n ≤ xs.length then some (wireNat (xs.take n),xs.drop n) else none

def variableWord (n limit : Nat) (xs : Bits) : Option (Nat × Bits) := do
  let (bytes,rest) ← takeWord n xs
  guard (bytes < limit)
  let (v,tail) ← takeWord (8*bytes) rest
  guard (bytes = 0 ∨ 2^(8*(bytes-1)) ≤ v)
  return (v,tail)

def maybeWord (parse : Bits → Option (Nat × Bits)) : Bits → Option (Nat × Bits)
  | [] => none
  | false::xs => some (0,xs)
  | true::xs => parse xs

def counters (xs : Bits) : Option (Int × Compute) := do
  let (gas,a) ← variableWord 3 7 xs
  let (_,b) ← variableWord 3 7 a
  let (_,c) ← maybeWord (variableWord 2 3) b
  let (_,d) ← takeWord 8 c
  let (code,e) ← takeWord 32 d
  let (_,f) ← maybeWord (takeWord 32) e
  let (steps,g) ← takeWord 32 f
  guard (g.length = 512)
  return (exitInt code,gas,steps)

def actionResult (xs : Bits) : Option (Int × Nat) := do
  let false::_::_::false::a := xs | none
  let (_,b) ← maybeWord (variableWord 4 16) a
  let (fine,c) ← maybeWord (variableWord 4 16) b
  let (code,d) ← takeWord 32 c
  let (_,e) ← maybeWord (takeWord 32) d
  let (_,f) ← takeWord (64+256) e
  let (_,g) ← variableWord 3 7 f
  let (_,[]) ← variableWord 3 7 g | none
  return (exitInt code,fine)

def skip : Bits → Option (Nat × Bits)
  | false::false::xs => some (1,xs)
  | false::true::xs => some (2,xs)
  | true::false::xs => some (3,xs)
  | true::true::false::xs => some (4,xs)
  | _ => none

structure Receipt where
  outcome : BounceDecision.Outcome
  failure : Failure
  credit : Nat
  cells : Nat
  bits : Nat
  localFee : Nat
  forward : Nat

-- Ordinary aborted transaction with no rent or due fees, no extra
-- currencies, unchanged storage status and a successful bounce.
def finish (amount : Nat) (x : BounceDecision.Outcome) (failure : Failure) (xs : Bits) : Option Receipt := do
  let true::true::true::a := xs | none
  let (cells,b) ← variableWord 3 7 a
  let (bits,c) ← variableWord 3 7 b
  let (localFee,d) ← variableWord 4 16 c
  let (forward,[false]) ← variableWord 4 16 d | none
  return ⟨x,failure,amount,cells,bits,localFee,forward⟩

def parse (limit requested : Bool) (root : Bits) (children : List Bits) : Option Receipt := do
  -- 0000 ordinary, credit_first false, storage present.
  -- Then zero collected, no due, unchanged, credit present, no due collected.
  let (1,a) ← takeWord 6 root | none
  let (2,b) ← takeWord 8 a | none
  let (amount,false::c) ← variableWord 4 16 b | none
  match c,children with
  | false::rest,[] =>
    let (reason,false::tail) ← skip rest | none
    finish amount .skipped (.skipped reason) tail
  | true::false::_::_::rest,[vm] =>
    let (charge,false::tail) ← variableWord 4 16 rest | none
    let (code,stats) ← counters vm
    finish amount (.failed charge) (.compute code stats) tail
  | true::true::_::_::rest,[vm,action] =>
    let (charge,true::tail) ← variableWord 4 16 rest | none
    let (_,stats) ← counters vm
    let (code,penalty) ← actionResult action
    finish amount (.action charge false limit requested penalty penalty) (.action code stats) tail
  | _,_ => none

def agrees (r : Receipt) (i m : Internal) (keys : List Nat) (db : Table) (t : Tariff) :=
  let q := prices t r.bits r.cells
  r.credit == i.value.value && r.cells == keys.length &&
  r.bits == (keys.map (BounceDecision.width db)).sum && r.localFee == mine q &&
  r.forward == m.fee.value && r.forward + r.localFee == q.full &&
  m.value.value + cost r.outcome q == r.credit

def verify (read : Nat → Option Payload) (steps : Nat) (t : Tariff)
    (clock : Clock) (first last : Payload) (r : Receipt) : Option Bool := do
  let valid ← checkTrace read steps t r.outcome clock r.failure first last
  let i ← getInternal first
  let m ← getInternal last
  let body ← resolveBody read m.body
  let b ← getBounce body
  let keys ← walk (storageView read) steps [b.original,b.info] []
  return valid && agrees r i m keys (storageView read) t

variable (r : Receipt) (i m : Internal) (keys : List Nat) (db : Table) (t : Tariff)

theorem exactFields :
    agrees r i m keys db t = true ↔
      r.credit = i.value.value ∧ r.cells = keys.length ∧ r.bits = (keys.map (BounceDecision.width db)).sum ∧
      r.localFee = mine (prices t r.bits r.cells) ∧ r.forward = m.fee.value ∧
      r.forward + r.localFee = (prices t r.bits r.cells).full ∧
      m.value.value + cost r.outcome (prices t r.bits r.cells) = r.credit := by
  simp [agrees,and_assoc]

theorem conservedCredit (ok : agrees r i m keys db t = true) :
    m.value.value + m.fee.value + r.localFee + BurnFlow.Flow.Blackhole.ReturnPhase.gas (phase r.outcome) +
      fine (phase r.outcome) = i.value.value := by
  obtain ⟨credit,_,_,_,remaining,split,value⟩ := (exactFields r i m keys db t).mp ok
  unfold cost at value
  omega

theorem measuredPrice (ok : agrees r i m keys db t = true) :
    r.localFee + r.forward = (prices t (keys.map (BounceDecision.width db)).sum keys.length).full := by
  obtain ⟨_,c,b,_,_,split,_⟩ := (exactFields r i m keys db t).mp ok
  rw [← c,← b,Nat.add_comm,split]

theorem takeRound (n v : Nat) (tail : Bits) (fits : v < 2^n) :
    takeWord n (wireBits n v ++ tail) = some (v,tail) := by
  simp [takeWord,wireLength,wireRound n v fits]

theorem skipRound (tail : Bits) :
    skip (false::false::tail) = some (1,tail) ∧
    skip (false::true::tail) = some (2,tail) ∧
    skip (true::false::tail) = some (3,tail) ∧
    skip (true::true::false::tail) = some (4,tail) ∧
    skip (true::true::true::tail) = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem verified (read : Nat → Option Payload) (steps : Nat) (clock : Clock)
    (first last : Payload) (ok : verify read steps t clock first last r = some true) :
    checkTrace read steps t r.outcome clock r.failure first last = some true ∧
    ∃ input output body b visited,
      getInternal first = some input ∧ getInternal last = some output ∧
      resolveBody read output.body = some body ∧ getBounce body = some b ∧
      walk (storageView read) steps [b.original,b.info] [] = some visited ∧
      agrees r input output visited (storageView read) t = true := by
  unfold verify at ok
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Bool.and_eq_true] at ok
  obtain ⟨valid,hv,input,hi,output,ho,body,hb,b,hh,visited,hw,h,a⟩ := ok
  exact ⟨h ▸ hv,input,output,body,b,visited,hi,ho,hb,hh,hw,a⟩

#guard variableWord 3 7 [true,true,true] == none
#guard variableWord 3 7 (wireBits 3 1 ++ wireBits 8 0) == none
#guard variableWord 3 7 (wireBits 3 1 ++ wireBits 8 1) == some (1,[])
#guard (parse false true [] []).isNone

#print axioms exactFields
#print axioms conservedCredit
#print axioms measuredPrice
#print axioms takeRound
#print axioms skipRound
#print axioms verified
end Machine.BounceDescription
