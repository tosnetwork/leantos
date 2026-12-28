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

structure Tariff where
  lump : Nat
  perBit : Nat
  perCell : Nat
  first : Fin 65536

def weight (t : Tariff) (bits cells : Nat) := t.perBit * bits + t.perCell * cells

def prices (t : Tariff) (bits cells : Nat) : Prices :=
  ⟨t.lump + ConfigQuery.rounded (weight t bits cells), t.first⟩

-- Unsigned addition in the wide accumulator, then low word extraction
-- and the final unsigned addition. Inputs represent already loaded words.
def wordFee (t : Tariff) (bits cells : Nat) :=
  (t.lump + (((weight t bits cells + 65535) % 2^128 / 65536) % 2^64)) % 2^64

variable (t : Tariff) (bits cells : Nat)

theorem wordExact (fits : (prices t bits cells).full < 2^64) :
    wordFee t bits cells = (prices t bits cells).full := by
  simp only [wordFee,prices,ConfigQuery.rounded] at *
  rw [Nat.mod_eq_of_lt (by omega : weight t bits cells + 65535 < 2^128)]
  rw [Nat.mod_eq_of_lt (by omega : (weight t bits cells + 65535) / 65536 < 2^64)]
  exact Nat.mod_eq_of_lt fits

theorem covers (budget : Nat) :
    (prices t bits cells).full ≤ budget ↔
      t.lump * 65536 + weight t bits cells ≤ budget * 65536 := by
  simp only [prices,ConfigQuery.rounded]
  omega

theorem pricedSent :
    resolve x (prices t bits cells) m = .sent ↔
      m.bounce = true ∧ triggers x = true ∧
      (fine (phase x) + ReturnPhase.gas (phase x) + t.lump) * 65536 +
        weight t bits cells ≤ m.value.value * 65536 := by
  rw [sentIff]
  simp only [cost,prices,ConfigQuery.rounded]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  omega

theorem pricedLink (h : matchesInput m e)
    (valid : a.valid) (tail : tailValid v) (msg : m.valid)
    (child : lookup v.1 = some (putInternal m))
    (fits : (prices t bits cells).full < 2^64) :
    evaluate lookup (putEnvelope a v) x (prices t bits cells) =
      some (decideReturn (phase x) ⟨wordFee t bits cells,t.first⟩ e) := by
  rw [wordExact t bits cells fits]
  exact linkedDecision lookup a v m e x (prices t bits cells) valid tail msg child h

#guard (prices ⟨5,1,1,0⟩ 1 1).full == 6
#guard (prices ⟨5,1,1,0⟩ 65535 1).full == 6
#guard (prices ⟨5,1,1,0⟩ 65536 1).full == 7
#guard wordFee ⟨2^64-1,1,0,0⟩ 1 0 == 0

theorem splitExact (fits : (prices t bits cells).full < 2^64) :
    let q := prices t bits cells
    mine q * 65536 ≤ q.full * t.first.val ∧
    q.full * t.first.val < (mine q + 1) * 65536 ∧
    mine q + (reply (phase x) q e 0 0).remaining.toNat = q.full := by
  have h := bounded (prices t bits cells)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp only [mine,prices]; omega
  · simp only [mine,prices]; omega
  · simp only [reply,amount,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : (prices t bits cells).full - mine (prices t bits cells) < 2^120)]
    omega

#print axioms splitExact
#print axioms triggerEq
#print axioms agrees
#print axioms linkedDecision
#print axioms sentIff
#print axioms conserved
#print axioms insufficientIff
#print axioms disabledIff
#print axioms zeroReply
#print axioms wordExact
#print axioms covers
#print axioms pricedSent
#print axioms pricedLink
end Machine.BounceDecision
