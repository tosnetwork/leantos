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

-- Keys stand for cell identities supplied by the caller. Both references
-- share one visited set. The body root is not part of the initial worklist.
structure StorageCell where
  bits : Nat
  refs : List Nat

abbrev Table := Nat → Option StorageCell

def walk (db : Table) : Nat → List Nat → List Nat → Option (List Nat)
  | _, [], seen => some seen
  | 0, _::_, _ => none
  | n+1, k::ks, seen =>
    if k ∈ seen then walk db n ks seen
    else do
      let c ← db k
      walk db n (c.refs ++ ks) (k::seen)

def width (db : Table) (k : Nat) := ((db k).map StorageCell.bits).getD 0

def storagePrices (db : Table) (fuel original info : Nat) (tariff : Tariff) :=
  (walk db fuel [original,info] []).map fun keys =>
    prices tariff (keys.map (width db)).sum keys.length

variable (db : Table) (fuel : Nat) (todo seen result : List Nat)

theorem distinctKeys (unique : seen.Nodup) (ok : walk db fuel todo seen = some result) :
    result.Nodup := by
  induction fuel generalizing todo seen with
  | zero => cases todo <;> simp_all [walk]
  | succ n ih =>
    cases todo with
    | nil => simp_all [walk]
    | cons k ks =>
      simp only [walk] at ok
      split at ok
      · exact ih _ _ unique ok
      · cases h : db k with
        | none => simp [h] at ok
        | some c =>
          simp [h] at ok
          exact ih _ _ (by simp_all) ok

def ClosedAt (table : Table) (keys : List Nat) (k : Nat) :=
  ∃ c, table k = some c ∧ ∀ j ∈ c.refs, j ∈ keys

theorem walkSpec (ok : walk db fuel todo seen = some result) :
    (∀ k ∈ seen, k ∈ result) ∧ (∀ k ∈ todo, k ∈ result) ∧
    (∀ k ∈ result, k ∈ seen ∨ ClosedAt db result k) := by
  induction fuel generalizing todo seen with
  | zero => cases todo <;> simp_all [walk]
  | succ n ih =>
    cases todo with
    | nil => simp_all [walk]
    | cons k ks =>
      simp only [walk] at ok
      split at ok
      · rename_i h
        obtain ⟨old,rest,cl⟩ := ih _ _ ok
        exact ⟨old,by simp [old k h]; exact rest,cl⟩
      · cases h : db k with
        | none => simp [h] at ok
        | some c =>
          simp [h] at ok
          obtain ⟨old,rest,cl⟩ := ih _ _ ok
          have hk := old k (by simp)
          have ck : ClosedAt db result k :=
            ⟨c,h,fun j hj => rest j (by simp [hj])⟩
          refine ⟨fun j hj => old j (by simp [hj]),?_,?_⟩
          · intro j hj
            rcases List.mem_cons.mp hj with rfl|h'
            · exact hk
            · exact rest j (by simp [h'])
          · intro j hj
            rcases cl j hj with h'|h'
            · rcases List.mem_cons.mp h' with rfl|hs
              · exact .inr ck
              · exact .inl hs
            · exact .inr h'

theorem minimal (ok : walk db fuel todo seen = some result)
    (keep : Nat → Prop) (old : ∀ k ∈ seen, keep k) (roots : ∀ k ∈ todo, keep k)
    (step : ∀ k c, keep k → db k = some c → ∀ j ∈ c.refs, keep j) :
    ∀ k ∈ result, keep k := by
  induction fuel generalizing todo seen with
  | zero => cases todo <;> simp_all [walk]
  | succ n ih =>
    cases todo with
    | nil => simp_all [walk]
    | cons k ks =>
      simp only [walk] at ok
      have hk := roots k (by simp)
      have tail : ∀ j ∈ ks, keep j := fun j hj => roots j (by simp [hj])
      split at ok
      · exact ih _ _ ok old tail
      · cases h : db k with
        | none => simp [h] at ok
        | some c =>
          simp [h] at ok
          apply ih _ _ ok
          · simp [hk]; exact old
          · intro j hj
            rcases List.mem_append.mp hj with h'|h'
            · exact step k c hk h j h'
            · exact tail j h'

inductive Reach (table : Table) (roots : List Nat) : Nat → Prop where
  | root (k) : k ∈ roots → Reach table roots k
  | child (k c j) : Reach table roots k → table k = some c → j ∈ c.refs → Reach table roots j

theorem reachableOnce (ok : walk db fuel todo [] = some result) :
    result.Nodup ∧ ∀ k, k ∈ result ↔ Reach db todo k := by
  obtain ⟨_,roots,cl⟩ := walkSpec db fuel todo [] result ok
  refine ⟨distinctKeys db fuel todo [] result (by simp) ok,fun k => ⟨?_,?_⟩⟩
  · exact minimal db fuel todo [] result ok (Reach db todo) (by simp) Reach.root
      (fun i c hi hc j hj => Reach.child i c j hi hc hj) k
  · intro h
    induction h with
    | root i hi => exact roots i hi
    | child i c j _ hc hj ih =>
      obtain ⟨d,hd,links⟩ := (cl i ih).resolve_left (by simp)
      rw [hc] at hd
      cases hd
      exact links j hj

private def shared : Table
  | 1 => some ⟨7,[2,2]⟩
  | 2 => some ⟨3,[]⟩
  | _ => none

#guard walk shared 4 [1,2] [] == some [2,1]
#guard walk shared 3 [1,2] [] == none
#guard walk shared 5 [1,3] [] == none
#guard ((storagePrices shared 4 1 2 ⟨0,65536,65536,0⟩).map Prices.full) == some 12

-- Each fresh key adds at most four references. Every step consumes
-- one work item, including duplicate references.
def Complete (table : Table) (domain : List Nat) :=
  ∀ k ∈ domain, ∃ c, table k = some c ∧ c.refs.length ≤ 4 ∧ c.refs ⊆ domain

variable (domain : List Nat)

theorem enough (full : Complete db domain) (pending : todo ⊆ domain)
    (inside : seen ⊆ domain) (unique : seen.Nodup)
    (budget : todo.length + 4 * domain.length ≤ fuel + 4 * seen.length) :
    ∃ keys, walk db fuel todo seen = some keys := by
  induction fuel generalizing todo seen with
  | zero =>
    have bound := unique.length_le_of_subset inside
    have empty : todo.length = 0 := by omega
    simp [List.eq_nil_of_length_eq_zero empty,walk]
  | succ n ih =>
    cases todo with
    | nil => simp [walk]
    | cons k ks =>
      have member : k ∈ domain := pending (by simp)
      have tail : ks ⊆ domain := fun _ h => pending (by simp [h])
      simp only [List.length_cons] at budget
      simp only [walk]
      split
      · exact ih ks seen tail inside unique (by omega)
      · obtain ⟨c,h,arity,refs⟩ := full k member
        rw [h]
        apply ih (c.refs ++ ks) (k::seen)
        · intro i hi
          exact (List.mem_append.mp hi).elim (fun r => refs r) (fun r => tail r)
        · intro i hi
          rcases List.mem_cons.mp hi with rfl|old
          · exact member
          · exact inside old
        · simp_all
        · simp only [List.length_append,List.length_cons]
          omega

theorem boundedQuote (full : Complete db domain) (a b : Nat)
    (ha : a ∈ domain) (hb : b ∈ domain) :
    ∃ keys : List Nat, keys.Nodup ∧ (∀ k, k ∈ keys ↔ Reach db [a,b] k) ∧
      storagePrices db (2 + 4 * domain.length) a b t =
        some (prices t (keys.map (width db)).sum keys.length) := by
  obtain ⟨keys,h⟩ := enough db (2 + 4 * domain.length) [a,b] [] domain full
    (by simp [ha,hb]) (by simp) (by simp) (by simp)
  obtain ⟨nd,exactKeys⟩ := reachableOnce db _ _ _ h
  exact ⟨keys,nd,exactKeys,by simp [storagePrices,h]⟩

theorem moreFuel (extra : Nat) (ok : walk db fuel todo seen = some result) :
    walk db (fuel + extra) todo seen = some result := by
  induction fuel generalizing todo seen with
  | zero => cases todo <;> simp_all [walk]
  | succ n ih =>
    cases todo with
    | nil => simp_all [walk]
    | cons k ks =>
      rw [Nat.succ_add]
      simp only [walk] at ok ⊢
      split
      · rename_i h
        rw [ite_eq_left h] at ok
        exact ih _ _ ok
      · rename_i h
        rw [ite_eq_right h] at ok
        cases hd : db k with
        | none => simp [hd] at ok
        | some c =>
          rw [hd] at ok
          exact ih (c.refs ++ ks) (k::seen) ok

def evaluateGraph (table : Table) (steps original info : Nat) (tariff : Tariff)
    (read : Nat → Option Payload) (root : Payload) (outcome : Outcome) :=
  (storagePrices table steps original info tariff).bind fun q => evaluate read root outcome q

include ha hv hm link in
theorem graphDecision (full : Complete db domain) (i j extra : Nat)
    (hi : i ∈ domain) (hj : j ∈ domain) (matchFields : matchesInput m e) :
    ∃ keys : List Nat, keys.Nodup ∧ (∀ k, k ∈ keys ↔ Reach db [i,j] k) ∧
      evaluateGraph db (2 + 4 * domain.length + extra) i j t lookup (putEnvelope a v) x =
        some (decideReturn (phase x) (prices t (keys.map (width db)).sum keys.length) e) := by
  obtain ⟨keys,h⟩ := enough db (2 + 4 * domain.length) [i,j] [] domain full
    (by simp [hi,hj]) (by simp) (by simp) (by simp)
  obtain ⟨nd,coverage⟩ := reachableOnce db _ _ _ h
  refine ⟨keys,nd,coverage,?_⟩
  unfold evaluateGraph storagePrices
  rw [moreFuel db _ _ _ _ extra h]
  exact linkedDecision lookup a v m e x _ ha hv hm link matchFields

private def four : Table := fun _ => some ⟨1,[1,1,1,1]⟩
#guard walk four 5 [1,1] [] == none
#guard walk four 6 [1,1] [] == some [1]
#guard walk four 20 [1,1] [] == some [1]

-- The same lookup supplies the payloads for decoding and for counting.
def storageView (read : Nat → Option Payload) : Table :=
  fun k => (read k).map fun p => ⟨p.1.length,p.2⟩

def priceBody (read : Nat → Option Payload) (steps : Nat) (tariff : Tariff)
    (body : Payload) : Option (Origin × Prices) := do
  let b ← getBounce body
  let info ← read b.info
  let origin ← getOrigin info
  let fee ← storagePrices (storageView read) steps b.original b.info tariff
  return (origin,fee)

def priceEnvelope (read : Nat → Option Payload) (steps : Nat) (tariff : Tariff)
    (root : Payload) : Option (Origin × Prices) := do
  let (_,_,msg) ← openMessage read root
  guard msg.bounced
  let p ← resolveBody read msg.body
  priceBody read steps tariff p

variable (b : Bounce) (o : Origin) (hb : b.valid) (ho : o.valid)
  (info : lookup b.info = some (putOrigin o))

include hb ho info in
theorem decodedPrice :
    priceBody lookup fuel t (putBounce b) =
      (storagePrices (storageView lookup) fuel b.original b.info t).map (o,·) := by
  simp [priceBody,bounceRound b hb,info,originRound o ho]
  cases storagePrices (storageView lookup) fuel b.original b.info t <;> rfl

include ha hv hm link in
theorem decodedEnvelope (flag : m.bounced = true)
    (body : resolveBody lookup m.body = some (putBounce b)) :
    priceEnvelope lookup fuel t (putEnvelope a v) = priceBody lookup fuel t (putBounce b) := by
  simp [priceEnvelope,linkedRound lookup a v m ha hv hm link,flag,guard,body]

include hb ho info in
theorem completeBody (full : Complete (storageView lookup) domain)
    (orig : b.original ∈ domain) (inDomain : b.info ∈ domain) :
    ∃ keys : List Nat, keys.Nodup ∧
      (∀ k, k ∈ keys ↔ Reach (storageView lookup) [b.original,b.info] k) ∧
      priceBody lookup (2+4*domain.length) t (putBounce b) =
        some (o,prices t (keys.map (width (storageView lookup))).sum keys.length) := by
  obtain ⟨keys,nd,cover,priced⟩ := boundedQuote t (storageView lookup) domain full
    b.original b.info orig inDomain
  refine ⟨keys,nd,cover,?_⟩
  rw [decodedPrice lookup t _ b o hb ho info,priced]
  rfl

theorem noInfo (p : Payload) (decoded : getBounce p = some b) (missing : lookup b.info = none) :
    priceBody lookup fuel t p = none := by
  simp [priceBody,decoded,missing]

include ha hv hm link in
theorem notBounced (flag : m.bounced = false) :
    priceEnvelope lookup fuel t (putEnvelope a v) = none := by
  simp [priceEnvelope,linkedRound lookup a v m ha hv hm link,flag,guard]

include hb ho info in
theorem missingOriginal (missing : lookup b.original = none) :
    priceBody lookup fuel t (putBounce b) = none := by
  rw [decodedPrice lookup t _ b o hb ho info]
  cases fuel <;> simp [storagePrices,walk,storageView,missing]

-- Check a delivered reply against a supplied execution outcome.
-- This checks its own accounting, not the provenance of the input fields.
def balanced (msg : Internal) (origin : Origin) (fee : Prices) (outcome : Outcome) : Bool :=
  msg.bounced && !msg.bounce && triggers outcome &&
  msg.value.value + cost outcome fee == origin.value.value &&
  msg.fee.value + mine fee == fee.full

def checkReply (read : Nat → Option Payload) (steps : Nat) (tariff : Tariff)
    (outcome : Outcome) (cell : Payload) : Option Bool := do
  let msg ← getInternal cell
  let body ← resolveBody read msg.body
  let (origin,fee) ← priceBody read steps tariff body
  return balanced msg origin fee outcome

theorem balancedIff :
    balanced m o q x = true ↔
      m.bounced = true ∧ m.bounce = false ∧ triggers x = true ∧
      m.value.value + cost x q = o.value.value ∧ m.fee.value + mine q = q.full := by
  simp [balanced,and_assoc]

theorem accounted (ok : balanced m o q x = true) :
    m.value.value + m.fee.value + paid (phase x) q = o.value.value := by
  obtain ⟨_,_,_,v,w⟩ := (balancedIff m x q o).mp ok
  unfold cost at v
  unfold paid
  omega

theorem acceptedSent (incoming : Internal) (enabled : incoming.bounce = true)
    (same : incoming.value.value = o.value.value) (ok : balanced m o q x = true) :
    resolve x q incoming = .sent := by
  obtain ⟨_,_,tr,v,_⟩ := (balancedIff m x q o).mp ok
  exact (sentIff incoming x q).mpr ⟨enabled,tr,by omega⟩

theorem checkDecoded (cell body : Payload) (decoded : getInternal cell = some m)
    (found : resolveBody lookup m.body = some body)
    (priced : priceBody lookup fuel t body = some (o,q)) :
    checkReply lookup fuel t x cell = some true ↔
      m.bounced = true ∧ m.bounce = false ∧ triggers x = true ∧
      m.value.value + cost x q = o.value.value ∧ m.fee.value + mine q = q.full := by
  simp [checkReply,decoded,found,priced,balancedIff]
structure Clock where
  start : Nat
  prior : Nat
  now : Nat

def Clock.logical (clock : Clock) := clock.start + 1 + clock.prior

def stamp (lt sec : Nat) := wireBits 64 lt ++ wireBits 32 sec

def phaseNumber : Outcome → Nat
  | .skipped => 0
  | .failed _ => 1
  | .action .. => 2

-- Full-body new-format replies with standard addresses unchanged by
-- destination rewriting. Compare payloads including reference order.
def paired (input output : Internal) (origin : Origin) (fee : Prices)
    (outcome : Outcome) (clock : Clock) : Bool :=
  input.bounce && output.ihrDisabled &&
  input.flags.value % 4 == 3 && output.flags.value == 3 &&
  output.src == input.dst && output.dst == input.src &&
  input.value == origin.value && input.created == stamp origin.lt origin.atSec &&
  decide (clock.logical < 2^64) && decide (clock.now < 2^32) &&
  output.created == stamp clock.logical clock.now &&
  balanced output origin fee outcome

def checkPair (read : Nat → Option Payload) (steps : Nat) (tariff : Tariff)
    (outcome : Outcome) (clock : Clock) (first last : Payload) : Option Bool := do
  let input ← getInternal first
  let output ← getInternal last
  let body ← resolveBody read output.body
  let header ← getBounce body
  let original ← read header.original
  let source ← resolveBody read input.body
  let (origin,fee) ← priceBody read steps tariff body
  return original == source && header.phase == phaseNumber outcome &&
    paired input output origin fee outcome clock

variable (input output : Internal) (clock : Clock)

theorem pairedIff :
    paired input output o q x clock = true ↔
    input.bounce = true ∧ output.ihrDisabled = true ∧
    input.flags.value % 4 = 3 ∧ output.flags.value = 3 ∧
    output.src = input.dst ∧ output.dst = input.src ∧
    input.value = o.value ∧ input.created = stamp o.lt o.atSec ∧
    clock.logical < 2^64 ∧ clock.now < 2^32 ∧
    output.created = stamp clock.logical clock.now ∧ balanced output o q x = true := by
  simp [paired,and_assoc]

theorem pairedAccounting (ok : paired input output o q x clock = true) :
    resolve x q input = .sent ∧
    output.value.value + output.fee.value + paid (phase x) q = input.value.value := by
  obtain ⟨en,_,_,_,_,_,same,_,_,_,_,bal⟩ := (pairedIff x q o input output clock).mp ok
  rw [same]
  exact ⟨acceptedSent output x q o input en (by rw [same]) bal,accounted output x q o bal⟩

theorem pairedTime (ok : paired input output o q x clock = true) :
    wireNat (output.created.take 64) = clock.logical ∧
    wireNat (output.created.drop 64) = clock.now := by
  obtain ⟨_,_,_,_,_,_,_,_,lt,sec,time,_⟩ := (pairedIff x q o input output clock).mp ok
  rw [time]
  simp only [stamp,wireTake,wireDrop,wireRound _ _ lt,wireRound _ _ sec,and_self]

theorem checkedPair (first last : Payload)
    (ok : checkPair lookup fuel t x clock first last = some true) :
    ∃ i r body header original origin fee,
      getInternal first = some i ∧ getInternal last = some r ∧
      resolveBody lookup r.body = some body ∧ getBounce body = some header ∧
      lookup header.original = some original ∧ resolveBody lookup i.body = some original ∧
      header.phase = phaseNumber x ∧ priceBody lookup fuel t body = some (origin,fee) ∧
      paired i r origin fee x clock = true := by
  unfold checkPair at ok
  cases hi : getInternal first with
  | none => simp [hi] at ok
  | some i =>
    cases hr : getInternal last with
    | none => simp [hi,hr] at ok
    | some r =>
      cases hb : resolveBody lookup r.body with
      | none => simp [hi,hr,hb] at ok
      | some body =>
        cases hh : getBounce body with
        | none => simp [hi,hr,hb,hh] at ok
        | some header =>
          cases hs : lookup header.original with
          | none => simp [hi,hr,hb,hh,hs] at ok
          | some original =>
            cases hp : resolveBody lookup i.body with
            | none => simp [hi,hr,hb,hh,hs,hp] at ok
            | some source =>
              cases hq : priceBody lookup fuel t body with
              | none => simp [hi,hr,hb,hh,hq] at ok
              | some pair =>
                obtain ⟨origin,fee⟩ := pair
                simp [hi,hr,hb,hh,hs,hp,hq] at ok
                exact ⟨i,r,body,header,original,origin,fee,rfl,rfl,hb,hh,hs,
                  by rw [ok.1.1,hp],ok.1.2,hq,ok.2⟩

-- Phase fields read from the transaction description. The gas counter
-- is distinct from the monetary gas charge in Outcome.
inductive Failure where
  | skipped (reason : Nat)
  | compute (exitCode : Int) (counters : Compute)
  | action (resultCode : Int) (counters : Compute)

def Failure.header (original info : Nat) : Failure → Bounce
  | .skipped reason => ⟨original,info,0,-(reason : Int),none⟩
  | .compute code counters => ⟨original,info,1,code,some counters⟩
  | .action code counters => ⟨original,info,2,code,some counters⟩

def matchesFailure (failure : Failure) (header : Bounce) (outcome : Outcome) :=
  header == failure.header header.original header.info &&
  header.phase == phaseNumber outcome

def checkTrace (read : Nat → Option Payload) (steps : Nat) (tariff : Tariff)
    (outcome : Outcome) (clock : Clock) (failure : Failure) (first last : Payload) :
    Option Bool := do
  let valid ← checkPair read steps tariff outcome clock first last
  let output ← getInternal last
  let body ← resolveBody read output.body
  let header ← getBounce body
  return valid && matchesFailure failure header outcome

variable (failure : Failure)

theorem skippedIff (reason : Nat) :
    matchesFailure (.skipped reason) b .skipped = true ↔
      b.phase = 0 ∧ b.code = -(reason : Int) ∧ b.compute = none := by
  cases b
  simp [matchesFailure,Failure.header,phaseNumber,and_comm,and_left_comm]

theorem computeIff (code : Int) (counters : Compute) (charge : Nat) :
    matchesFailure (.compute code counters) b (.failed charge) = true ↔
      b.phase = 1 ∧ b.code = code ∧ b.compute = some counters := by
  cases b
  simp [matchesFailure,Failure.header,phaseNumber,and_comm,and_left_comm]

theorem actionIff (code : Int) (counters : Compute) (charge f a : Nat)
    (limit requested : Bool) :
    matchesFailure (.action code counters) b (.action charge false limit requested f a) = true ↔
      b.phase = 2 ∧ b.code = code ∧ b.compute = some counters := by
  cases b
  simp [matchesFailure,Failure.header,phaseNumber,and_comm,and_left_comm]

theorem traced (first last : Payload)
    (ok : checkTrace lookup fuel t x clock failure first last = some true) :
    checkPair lookup fuel t x clock first last = some true ∧
    ∃ msg body header, getInternal last = some msg ∧
      resolveBody lookup msg.body = some body ∧ getBounce body = some header ∧
      header = failure.header header.original header.info ∧ header.phase = phaseNumber x := by
  unfold checkTrace at ok
  cases hp : checkPair lookup fuel t x clock first last with
  | none => simp [hp] at ok
  | some valid =>
    cases hm : getInternal last with
    | none => simp [hm] at ok
    | some msg =>
      cases hb : resolveBody lookup msg.body with
      | none => simp [hm,hb] at ok
      | some body =>
        cases hh : getBounce body with
        | none => simp [hm,hb,hh] at ok
        | some header =>
          simp [hp,hm,hb,hh,matchesFailure] at ok
          exact ⟨by rw [ok.1],msg,body,header,rfl,hb,hh,ok.2⟩

#print axioms skippedIff
#print axioms computeIff
#print axioms actionIff
#print axioms traced
#print axioms pairedIff
#print axioms pairedAccounting
#print axioms pairedTime
#print axioms checkedPair
#print axioms balancedIff
#print axioms accounted
#print axioms acceptedSent
#print axioms checkDecoded
#print axioms decodedPrice
#print axioms decodedEnvelope
#print axioms completeBody
#print axioms noInfo
#print axioms notBounced
#print axioms missingOriginal
#print axioms enough
#print axioms boundedQuote
#print axioms moreFuel
#print axioms graphDecision
#print axioms distinctKeys
#print axioms walkSpec
#print axioms minimal
#print axioms reachableOnce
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
