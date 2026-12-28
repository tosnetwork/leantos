import BounceDescription

namespace Machine.BounceAccount
open Machine.AddressStore Machine.BounceDecision Machine.BounceDescription

inductive Account where
  | absent
  | active (address : Bits) (paidThrough endTime balance : Nat)
  deriving DecidableEq

def Account.balance : Account → Nat
  | .absent => 0
  | .active _ _ _ amount => amount

def Account.status : Account → Bits
  | .absent => [true,true]
  | .active .. => [true,false]

def Account.atAddress (address : Bits) : Account → Bool
  | .absent => true
  | .active addr .. => addr == address

def extra : Bits → Option Bits
  | false::false::false::tail => some tail
  | false::false::true::tail => (takeWord 256 tail).map Prod.snd
  | _ => none

def optional (n : Nat) : Bits → Option Bits
  | [] => none
  | false::tail => some tail
  | true::tail => (takeWord n tail).map Prod.snd

def activeLayout (xs : Bits) (refs : List Nat) : Option Unit := do
  let tail ← optional 5 xs
  let [code,data,library] ← optional 2 tail | none
  guard (refs.length = code.toNat + data.toNat + library.toNat)

def decode (p : Payload) : Option Account := do
  match p with
  | ([false],[]) => return .absent
  | (true::xs,refs) =>
    let (addr,a) ← getEndpoint xs
    let (_,b) ← variableWord 3 7 a
    let (_,c) ← variableWord 3 7 b
    let d ← extra c
    let (paid,false::e) ← takeWord 32 d | none
    let (lt,f) ← takeWord 64 e
    let (amount,false::true::state) ← variableWord 4 16 f | none
    activeLayout state refs
    return .active addr paid lt amount
  | _ => none

def fromShard (read : Read) (wrapper : Payload) : Option Account := do
  let s ← shard wrapper
  let cell ← read s.accountKey
  decode cell

def Account.current (clock : Clock) : Account → Bool
  | .absent => true
  | .active _ paid lt _ => paid == clock.now && lt == clock.start + 2

def verifyAccounts (read : Read) (steps : Nat) (t : Tariff) (limit requested : Bool)
    (id : Nat) (pre post : Payload) : Option Bool := do
  let valid ← checkedStep read steps t limit requested id pre post
  let tx ← read id
  let h ← header tx
  let (first,_) ← messages read h.messages
  let input ← getInternal first
  let a ← fromShard read pre
  let b ← fromShard read post
  let funds ← withBalance read steps t limit requested tx a.balance b.balance
  return valid && funds && b.current h.clock && a.atAddress input.dst && b.atAddress input.dst &&
    (tx.1.drop 691).take 4 == a.status ++ b.status

variable (read : Read) (steps : Nat) (t : Tariff) (limit requested : Bool)
  (id : Nat) (pre post : Payload)

theorem accepted (ok : verifyAccounts read steps t limit requested id pre post = some true) :
    checkedStep read steps t limit requested id pre post = some true ∧
    ∃ tx h first last input a b,
      read id = some tx ∧ header tx = some h ∧ messages read h.messages = some (first,last) ∧
      getInternal first = some input ∧ fromShard read pre = some a ∧ fromShard read post = some b ∧
      withBalance read steps t limit requested tx a.balance b.balance = some true ∧
      b.current h.clock = true ∧ a.atAddress input.dst = true ∧ b.atAddress input.dst = true ∧
      (tx.1.drop 691).take 4 = a.status ++ b.status := by
  unfold verifyAccounts at ok
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Bool.and_eq_true,
    beq_iff_eq,and_assoc] at ok
  obtain ⟨v,hv,tx,ht,h,hh,⟨first,last⟩,hm,input,hi,a,ha,b,hb,f,hf,e,g,rest⟩ := ok
  exact ⟨e ▸ hv,tx,h,first,last,input,a,b,ht,hh,hm,hi,ha,hb,g ▸ hf,rest⟩

theorem conserved (ok : verifyAccounts read steps t limit requested id pre post = some true) :
    ∃ tx h first last input output a b,
      read id = some tx ∧ header tx = some h ∧ messages read h.messages = some (first,last) ∧
      getInternal first = some input ∧ getInternal last = some output ∧
      fromShard read pre = some a ∧ fromShard read post = some b ∧
      a.balance + input.value.value =
        b.balance + output.value.value + output.fee.value + h.total := by
  obtain ⟨_,tx,_,_,_,_,a,b,ht,_,_,_,ha,hb,ok' ,_⟩ :=
    accepted read steps t limit requested id pre post ok
  obtain ⟨h,first,last,input,output,hh,hm,hi,ho,eq⟩ :=
    balanceConservation t read steps limit requested tx _ _ ok'
  exact ⟨tx,h,first,last,input,output,a,b,ht,hh,hm,hi,ho,ha,hb,eq⟩

theorem missing (s : Shard) (decoded : shard pre = some s) (absent : read s.accountKey = none) :
    fromShard read pre = none := by
  simp [fromShard,decoded,absent]

theorem absentIff (bits : Bits) (refs : List Nat) :
    decode (false::bits,refs) = some .absent ↔ bits = [] ∧ refs = [] := by
  cases bits <;> cases refs <;> simp [decode]

#guard decode ([false],[]) == some .absent
#guard decode ([false],[0]) == none
#guard decode ([true],[]) == none

#print axioms accepted
#print axioms conserved
#print axioms missing
#print axioms absentIff
end Machine.BounceAccount
