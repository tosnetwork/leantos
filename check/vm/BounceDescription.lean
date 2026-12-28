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

def encodeWord (n bytes value : Nat) := wireBits n bytes ++ wireBits (8*bytes) value

theorem variableRound (n limit bytes value : Nat) (tail : Bits)
    (size : bytes < limit) (width : limit ≤ 2^n)
    (fits : value < 2^(8*bytes)) (canonical : bytes = 0 ∨ 2^(8*(bytes-1)) ≤ value) :
    variableWord n limit (encodeWord n bytes value ++ tail) = some (value,tail) := by
  have small := Nat.lt_of_lt_of_le size width
  simp [variableWord,encodeWord,List.append_assoc,takeRound n bytes _ small,
    takeRound _ _ _ fits,canonical,size,guard]

theorem variableUpper (n limit : Nat) (xs : Bits) (value : Nat) (tail : Bits)
    (ok : variableWord n limit xs = some (value,tail)) :
    ∃ bytes, bytes < limit ∧ xs.length = n + 8*bytes + tail.length := by
  unfold variableWord at ok
  cases h : takeWord n xs with
  | none => simp [h] at ok
  | some p =>
    obtain ⟨bytes,rest⟩ := p
    by_cases size : bytes < limit
    · cases g : takeWord (8*bytes) rest with
      | none => simp [h,size,guard,g] at ok
      | some p =>
        obtain ⟨v,t⟩ := p
        simp [h,size,guard,g] at ok
        unfold takeWord at h g
        split at h <;> simp_all
        split at ok <;> simp [failure] at ok
        refine ⟨bytes,size,?_⟩
        rw [← ok.2,← g.2.2,← h.2]
        rw [← h.2,List.length_drop] at g
        simp only [List.length_drop]
        omega
    · simp [h,size,guard,failure] at ok

theorem amountWord (a : Amount) (tail : Bits) (valid : a.valid) :
    variableWord 4 16 (putAmount a ++ tail) = some (a.value,tail) := by
  exact variableRound 4 16 a.width a.value tail valid.1 (by decide) valid.2.1 valid.2.2

theorem missingByte (n limit bytes : Nat) (bits : Bits)
    (fits : bytes < 2^n) (short : bits.length < 8*bytes) :
    variableWord n limit (wireBits n bytes ++ bits) = none := by
  have truncated : takeWord (8*bytes) bits = none := by simp [takeWord,show ¬8*bytes ≤ bits.length by omega]
  by_cases h : bytes < limit <;>
    simp [variableWord,takeRound n bytes bits fits,h,guard,failure,truncated]

-- A single outgoing message has dictionary key zero. All three label
-- forms encode the entire 15-bit key in one edge.
def zeroKey (xs : Bits) : Bool :=
  xs == [true,true,false,true,true,true,true] ||
  xs == [true,false,true,true,true,true] ++ List.replicate 15 false ||
  xs == [false] ++ List.replicate 15 true ++ List.replicate 16 false

structure Header where
  account : Bits
  clock : Clock
  total : Nat
  messages : Nat
  update : Nat
  description : Nat

def header (root : Payload) : Option Header := do
  let [messages,update,description] := root.2 | none
  let (7,a) ← takeWord 4 root.1 | none
  guard (256 ≤ a.length)
  let (lt,b) ← takeWord 64 (a.drop 256)
  let (_,c) ← takeWord 320 b
  let (now,d) ← takeWord 32 c
  let (1,e) ← takeWord 15 d | none
  let (_,f) ← takeWord 4 e
  let (total,[false]) ← variableWord 4 16 f | none
  return ⟨a.take 256,⟨lt,0,now⟩,total,messages,update,description⟩

abbrev Read := Nat → Option Payload

def messages (read : Read) (id : Nat) : Option (Payload × Payload) := do
  let ([true,true],[src,dict]) ← read id | none
  let (label,[dst]) ← read dict | none
  guard (zeroKey label)
  let input ← read src
  let output ← read dst
  return (input,output)

def leaf (read : Read) (id : Nat) : Option Bits := do
  let (xs,[]) ← read id | none
  return xs

def receipt (read : Read) (limit requested : Bool) (id : Nat) : Option Receipt := do
  let (root,refs) ← read id
  guard (refs.length ≤ 2)
  let children ← refs.mapM (leaf read)
  parse limit requested root children

def fees (r : Receipt) :=
  r.localFee + BurnFlow.Flow.Blackhole.ReturnPhase.gas (phase r.outcome) + fine (phase r.outcome)

def transaction (read : Read) (steps : Nat) (tariff : Tariff)
    (limit requested : Bool) (root : Payload) : Option Bool := do
  let h ← header root
  let (first,last) ← messages read h.messages
  let r ← receipt read limit requested h.description
  let input ← getInternal first
  let valid ← verify read steps tariff h.clock first last r
  return valid && h.total == fees r && h.account == input.dst.drop 8

variable (read : Read) (steps : Nat) (limit requested : Bool) (root : Payload)

theorem transactionFields (ok : transaction read steps t limit requested root = some true) :
    ∃ h first last recd input,
      header root = some h ∧ messages read h.messages = some (first,last) ∧
      receipt read limit requested h.description = some recd ∧ getInternal first = some input ∧
      verify read steps t h.clock first last recd = some true ∧
      h.total = fees recd ∧ h.account = input.dst.drop 8 := by
  unfold transaction at ok
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Bool.and_eq_true,
    beq_iff_eq] at ok
  obtain ⟨h,hh,⟨first,last⟩,hm,recd,hr,input,hi,valid,hv,⟨v,total⟩,addr⟩ := ok
  exact ⟨h,first,last,recd,input,hh,hm,hr,hi,v ▸ hv,total,addr⟩

theorem transactionConservation (ok : transaction read steps t limit requested root = some true) :
    ∃ h first last input output,
      header root = some h ∧ messages read h.messages = some (first,last) ∧
      getInternal first = some input ∧ getInternal last = some output ∧
      h.account = input.dst.drop 8 ∧
      output.value.value + output.fee.value + h.total = input.value.value := by
  obtain ⟨h,first,last,recd,input,hh,hm,_,hi,hv,total,addr⟩ :=
    transactionFields t read steps limit requested root ok
  obtain ⟨_,i',output,_,_,visited,hi',ho,_,_,_,ha⟩ :=
    verified recd t read steps h.clock first last hv
  rw [hi] at hi'
  cases hi'
  refine ⟨h,first,last,input,output,hh,hm,hi,ho,addr,?_⟩
  have credit := conservedCredit recd input output visited (storageView read) t ha
  rw [total]
  unfold fees
  omega

theorem missingPair (h : Header) (decoded : header root = some h)
    (absent : read h.messages = none) :
    transaction read steps t limit requested root = none := by
  simp [transaction,decoded,messages,absent]

theorem missingDescription (h : Header) (decoded : header root = some h)
    (absent : read h.description = none) :
    transaction read steps t limit requested root = none := by
  simp [transaction,decoded,receipt,absent]

#guard zeroKey [true,true,false,true,true,true,true]
#guard !zeroKey [true,true,true,true,true,true,true]
#guard zeroKey ([true,false,true,true,true,true] ++ List.replicate 15 false)
#guard zeroKey ([false] ++ List.replicate 15 true ++ List.replicate 16 false)
#guard !zeroKey ([false] ++ List.replicate 15 true ++ List.replicate 15 false)

-- The two account identifiers are supplied by the state reader.
def updateBits (old new : Nat) : Bits :=
  wireBits 8 0x72 ++ (wireBits 256 old ++ wireBits 256 new)

def updateFields (bits : Bits) : Option (Nat × Nat) := do
  let (0x72,a) ← takeWord 8 bits | none
  let (old,b) ← takeWord 256 a
  let (new,[]) ← takeWord 256 b | none
  return (old,new)

def checkUpdate (read : Read) (steps : Nat) (t : Tariff) (limit requested : Bool)
    (root : Payload) (old new : Nat) : Option Bool := do
  let h ← header root
  let xs ← leaf read h.update
  let actual ← updateFields xs
  let valid ← transaction read steps t limit requested root
  return valid && actual == (old,new)

theorem updateRound (old new : Nat) (lo : old < 2^256) (hi : new < 2^256) :
    updateFields (updateBits old new) = some (old,new) := by
  have last := takeRound 256 new [] hi
  rw [List.append_nil] at last
  simp only [updateFields,updateBits,takeRound 8 0x72 _ (by decide)]
  simp [takeRound 256 old _ lo,last]

theorem checkedUpdate (old new : Nat)
    (ok : checkUpdate read steps t limit requested root old new = some true) :
    transaction read steps t limit requested root = some true ∧
    ∃ h xs, header root = some h ∧ leaf read h.update = some xs ∧
      updateFields xs = some (old,new) := by
  unfold checkUpdate at ok
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Bool.and_eq_true,
    beq_iff_eq] at ok
  obtain ⟨h,hh,xs,hx,actual,ha,valid,hv,v,e⟩ := ok
  exact ⟨v ▸ hv,h,xs,hh,hx,e ▸ ha⟩

theorem uniqueUpdate (a b c d : Nat)
    (left : checkUpdate read steps t limit requested root a b = some true)
    (right : checkUpdate read steps t limit requested root c d = some true) :
    a = c ∧ b = d := by
  obtain ⟨_,h,xs,hh,hx,ha⟩ := checkedUpdate t read steps limit requested root a b left
  obtain ⟨_,j,ys,hj,hy,hc⟩ := checkedUpdate t read steps limit requested root c d right
  rw [hh] at hj
  cases hj
  rw [hx] at hy
  cases hy
  rw [ha] at hc
  simpa using hc

theorem updateRequired (old new : Nat) (h : Header) (decoded : header root = some h)
    (absent : read h.update = none) :
    checkUpdate read steps t limit requested root old new = none := by
  simp [checkUpdate,decoded,leaf,absent]

#guard updateFields (updateBits 1 2) == some (1,2)
#guard updateFields (updateBits 0 0 ++ [false]) == none
#guard updateFields ((updateBits 1 2).take 519) == none
#guard updateFields (List.replicate 520 false) == none

#print axioms updateRound
#print axioms checkedUpdate
#print axioms uniqueUpdate
#print axioms updateRequired
#print axioms transactionFields
#print axioms transactionConservation
#print axioms missingPair
#print axioms missingDescription
#print axioms variableRound
#print axioms variableUpper
#print axioms amountWord
#print axioms missingByte
#print axioms exactFields
#print axioms conservedCredit
#print axioms measuredPrice
#print axioms takeRound
#print axioms skipRound
#print axioms verified
end Machine.BounceDescription
