import Retry

namespace BurnFlow.Flow.Blackhole.SelfRoute.RetryTrace
open Transit
variable (v : Nat) (owner : Source.Address) (bal : Nat → Coin)

inductive Record where
  | ok (e : Event)
  | short (m : Envelope) (time after : Nat) (fee : Coin)

def erase : List Record → List Event
  | [] => []
  | .ok e :: xs => e :: erase xs
  | .short .. :: xs => erase xs

def check : State → List Record → Option State
  | s, [] => some s
  | s, .ok e :: xs => (runOne v owner bal s e).bind fun u => check u xs
  | s, .short m t i f :: xs =>
    match attempt owner bal s m t i f with
    | some (37,u) => check u xs
    | _ => none

-- The shortfall must hold at the state reached by this particular prefix.
def valid : State → List Record → Prop
  | _, [] => True
  | s, .ok e :: xs => ∀ u, runOne v owner bal s e = some u → valid u xs
  | s, .short m t _ f :: xs =>
    eligibleSelf owner s m t ∧ (bal (s.position false)).toNat < held (some m) + f.toNat ∧ valid s xs

theorem exactTrace {s u : State} {xs : List Record} :
    check v owner bal s xs = some u ↔
      valid v owner bal s xs ∧ run v owner bal s (erase xs) = some u := by
  induction xs generalizing s with
  | nil => simp [check,valid,run,erase]
  | cons x xs ih =>
    cases x with
    | ok e =>
      cases eq : runOne v owner bal s e with
      | none => simp [check,eq,erase,run]
      | some a => simpa [check,valid,eq,erase,run] using (ih (s := a))
    | short m t i f =>
      rw [check,valid,erase]
      constructor
      · intro h
        split at h <;> try contradiction
        rename_i a ha
        obtain ⟨elig,lt,rfl⟩ := (refusal_iff owner bal).mp ha
        exact ⟨⟨elig,lt,((ih (s := a)).mp h).1⟩,((ih (s := a)).mp h).2⟩
      · rintro ⟨⟨elig,lt,rest⟩,fin⟩
        rw [(refused owner bal (after := i) elig lt).1]
        exact (ih (s := s)).mpr ⟨rest,fin⟩

theorem conservation {s u : State} {xs : List Record} (h : check v owner bal s xs = some u) :
    funds bal u = funds bal s :=
  chain v owner bal ((exactTrace v owner bal).mp h).2

theorem splice {s : State} {xs ys : List Record} :
    check v owner bal s (xs ++ ys) =
      (check v owner bal s xs).bind fun a => check v owner bal a ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | ok e =>
      cases eq : runOne v owner bal s e <;> simp [check,eq,ih]
    | short m t i f =>
      rw [List.cons_append,check,check]
      split <;> simp [ih]

#print axioms exactTrace
#print axioms conservation
#print axioms splice
end BurnFlow.Flow.Blackhole.SelfRoute.RetryTrace

namespace BurnFlow.Flow.Blackhole.SelfRoute.RetryTrace.Example
open Transit ReturnPhase
private def balAt (i : Nat) : Coin := if i = 0 then 100 else if i = 3 then 88 else 70
private def initial : State := ⟨fun _ => 0,none,0,0,0⟩
private def m : Envelope := ⟨1,8,8,25,3,3,2,true,false⟩
private def receive := build (.failed 2) ⟨5,32768⟩ m false 2 3 1 2
private def r := reply (.failed 2) ⟨5,32768⟩ m 2 3
private def refund : Delivery :=
  ⟨false,r,3,⟨8,5,0,0,0,2,3,0,⟨-1,8,18,0⟩,0,0,[]⟩,none⟩
private def short (n : Coin) := Record.short {m with value := n} 1 1 2
private def sendOne := Record.ok (.emit m 1 1 2)
private def route : List Record := [sendOne,.ok (.forward m 0 3),.ok (.receive receive),
    .ok (.forward r 0 3),.ok (.receive refund)]
private def trial (xs : List Record) :=
  (check 17 8 balAt initial xs).map fun s =>
      (s.position false,s.txFees,s.routing,s.burned,held s.pending,funds balAt s)
#guard trial [short 96] = some (0,0,0,0,0,100)
#guard (trial [short 95]).isNone
#guard (trial [short 84]).isNone
#guard (trial [sendOne,short 96]).isNone
#guard trial ([short 96, short 97] ++ route ++ [short 84]) = some (3,6,6,0,0,100)
#guard (trial (route ++ [short 83])).isNone
#guard (trial [.short {m with value := 96, dst := 9} 1 1 2]).isNone
end BurnFlow.Flow.Blackhole.SelfRoute.RetryTrace.Example
