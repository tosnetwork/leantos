import AddressStore
import ReturnPhase

namespace Machine.BounceDecision
open Machine.AddressStore BurnFlow.Flow BurnFlow.Flow.Blackhole
open Transit ReturnPhase

-- The caller supplies the execution outcome. A failed action requests
-- return through either state-limit failure or the action bounce bit.
inductive Outcome where
  | skipped
  | failed (gasCost : Nat)
  | action (gasCost : Nat) (success stateLimit requested : Bool) (penalty available : Nat)

def phase : Outcome → Phase
  | .skipped => .skipped
  | .failed g => .failed g
  | .action g ok limit req f a => .acted g ok (limit || req) f a

def triggers : Outcome → Bool
  | .skipped | .failed _ => true
  | .action _ ok limit req _ _ => !ok && (limit || req)

theorem triggerEq (x : Outcome) : wants (phase x) = triggers x := by
  cases x <;> rfl

-- Only the bounce flag and incoming value are read by decideReturn.
def matchesInput (m : Internal) (e : Envelope) :=
  m.bounce = e.bounce ∧ m.value.value = e.value.toNat

def cost (x : Outcome) (q : Prices) := fine (phase x) + ReturnPhase.gas (phase x) + q.full

def resolve (x : Outcome) (q : Prices) (m : Internal) : Decision :=
  if m.bounce && triggers x then
    if cost x q ≤ m.value.value then .sent else .noFunds
  else .disabled

theorem agrees (x : Outcome) (q : Prices) (m : Internal) (e : Envelope)
    (h : matchesInput m e) : resolve x q m = decideReturn (phase x) q e := by
  unfold resolve decideReturn cost
  rw [h.1,h.2,triggerEq]
  split
  · split <;> split <;> first | rfl | omega
  · rfl

def evaluate (lookup : Nat → Option Payload) (root : Payload) (x : Outcome) (q : Prices) :=
  (openMessage lookup root).map fun (_,_,m) => resolve x q m

variable (lookup : Nat → Option Payload) (a : PathFields) (v : EnvelopeTail)
  (m : Internal) (e : Envelope) (x : Outcome) (q : Prices)
  (ha : a.valid) (hv : tailValid v) (hm : m.valid)
  (link : lookup v.1 = some (putInternal m))

include ha hv hm link in
theorem linkedDecision (h : matchesInput m e) :
    evaluate lookup (putEnvelope a v) x q = some (decideReturn (phase x) q e) := by
  simp [evaluate,linkedRound lookup a v m ha hv hm link,agrees x q m e h]

theorem sentIff :
    resolve x q m = .sent ↔ m.bounce = true ∧ triggers x = true ∧ cost x q ≤ m.value.value := by
  unfold resolve
  split <;> simp_all
  all_goals split <;> simp_all

theorem conserved (label time : Nat) (h : matchesInput m e) (ok : resolve x q m = .sent) :
    let r := reply (phase x) q e label time
    r.value.toNat + r.remaining.toNat + paid (phase x) q = m.value.value ∧
    r.src = e.dst ∧ r.dst = e.src ∧ r.bounced = true ∧ r.bounce = false := by
  rw [agrees x q m e h] at ok
  have z := ReturnPhase.exact (phase x) q e label time ok
  dsimp only
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  rw [h.2]
  unfold paid
  omega

theorem insufficientIff :
    resolve x q m = .noFunds ↔ m.bounce = true ∧ triggers x = true ∧ m.value.value < cost x q := by
  unfold resolve
  split <;> simp_all
  all_goals split <;> simp_all

theorem disabledIff :
    resolve x q m = .disabled ↔ (m.bounce && triggers x) = false := by
  unfold resolve
  split <;> simp_all
  all_goals split <;> simp_all

theorem zeroReply (label time : Nat) (h : matchesInput m e)
    (ok : resolve x q m = .sent) (edge : cost x q = m.value.value) :
    (reply (phase x) q e label time).value.toNat = 0 := by
  rw [agrees x q m e h] at ok
  have z := (ReturnPhase.exact (phase x) q e label time ok).1
  unfold cost at edge
  rw [h.2] at edge
  omega

#guard triggers (.action 5 false true false 0 0)
#guard triggers (.action 5 false false true 0 0)
#guard !triggers (.action 5 false false false 0 0)

#print axioms triggerEq
#print axioms agrees
#print axioms linkedDecision
#print axioms sentIff
#print axioms conserved
#print axioms insufficientIff
#print axioms disabledIff
#print axioms zeroReply
end Machine.BounceDecision
