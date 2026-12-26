import Block
import Transfer.Rules
import Std

/- A width-ten two-source example with a soft LT bound of ten.
The trace starts at block three. Block.Intake.Service states what the collator
must observe at each wait. A worker log precedes publication and a caller log
precedes its peak load. Neither marker substitutes for the corresponding event.
The queue shape, waves after the old intake and metering values are inputs
to this model. See BLOCKS.md for the correspondence boundary. -/
namespace Block.Intake

-- Opening ten positions are already submitted when the first wait occurs.
-- The mixed queue then contains only jobs to the shared recipient.
structure Work where
  cap : Nat
  other : Nat
  terminal : Bool

def third : Work := ⟨28,5,false⟩
def fourth (a : Nat) : Work := ⟨29-a,0,true⟩

-- s is the number of consecutive shared-job publications visible to a
-- finalization load. Other jobs stay below the threshold. During admission
-- the final refusal, if present, has not been issued yet.
def valid (w : Work) (k s : Nat) : Bool :=
  decide (k+1 ≤ s+w.other ∧ s+w.other ≤ 10+k)

def endOffset (w : Work) (s : Nat) :=
  1+s+(if w.terminal && s+1 == w.cap then 1 else 0)

-- A trace may end as soon as the old-message decision is fixed.
-- No ordering constraint between unrelated workers is needed for the bound.
def takeOld (w : Work) (k : Nat) (xs : List Nat) : Option Nat :=
  if w.cap ≤ 10+k then some w.cap else
  match xs with
  | [] => none
  | s::rest =>
    if valid w k s then
      if 10 ≤ endOffset w s then some (10+k)
      else takeOld w (k+1) rest
    else none

theorem bounds {w : Work} {xs : List Nat} {k n : Nat}
    (prev : k ≤ 8 + w.other) (h : takeOld w k xs = some n) :
    min w.cap (10+k) ≤ n ∧ n ≤ w.cap ∧ n ≤ 18+w.other ∧
    (n=w.cap ∨ 14 ≤ n ∨ w.other ≠ 5) := by
  induction xs generalizing k with
  | nil =>
    rw [takeOld] at h
    split at h <;> simp_all <;> omega
  | cons s xs ih =>
    rw [takeOld] at h
    split at h
    · simp at h
      omega
    split at h
    next v =>
      simp [valid] at v
      split at h
      next stop =>
        simp at h
        unfold endOffset at stop
        split at stop <;> simp_all <;> omega
      next below =>
        unfold endOffset at below
        have hk : k+1 ≤ 8+w.other := by omega
        have result := ih hk h
        omega
    next => contradiction

def pair (a b : Nat) := 14 ≤ a ∧ a ≤ 23 ∧ min 10 (29-a) ≤ b ∧ b ≤ 29-a

theorem cover {x y : List Nat} {a b : Nat} (h : takeOld third 0 x = some a)
    (g : takeOld (fourth a) 0 y = some b) : pair a b := by
  have hx := bounds (by omega) h
  have hy := bounds (by omega) g
  simp [third, fourth] at hx hy
  unfold pair
  omega

-- Build legal visible cuts at each wait. The first k waits see just
-- enough FIFO publications, then a full visible prefix at the stopping wait.
def sample (w : Work) (n : Nat) : List Nat :=
  ((List.range (n-10)).map fun i => i+1-w.other) ++ [n-w.other]

def pairs : List (Nat × Nat) :=
  (List.range 24).flatMap fun a => ((List.range 16).map fun b => (a,b)).filter fun p =>
    decide (14 ≤ p.1 ∧ p.1 ≤ 23 ∧ min 10 (29-p.1) ≤ p.2 ∧ p.2 ≤ 29-p.1)

theorem member {a b : Nat} : (a,b) ∈ pairs ↔ pair a b := by
  simp [pairs, pair]
  constructor
  · rintro ⟨_,_,_,h⟩; exact h
  · intro h; exact ⟨a,by omega,⟨by omega,rfl⟩,h⟩

theorem size : pairs.length = 25 := by decide +kernel

def witness : List (Nat × Nat) :=
  [(14, 10), (14, 11), (14, 12), (14, 13), (14, 14), (14, 15),
   (15, 10), (15, 11), (15, 12), (15, 13), (15, 14),
   (16, 10), (16, 11), (16, 12), (16, 13),
   (17, 10), (17, 11), (17, 12),
   (18, 10), (18, 11),
   (19, 10),
   (20, 9),
   (21, 8),
   (22, 7),
   (23, 6)]

theorem complete : pairs = witness := by decide +kernel

theorem countWitness {a b : Nat} (h : pair a b) :
    takeOld third 0 (sample third a) = some a ∧
    takeOld (fourth a) 0 (sample (fourth a) b) = some b := by
  have all : (witness.all fun p => decide (
      takeOld third 0 (sample third p.1) = some p.1 ∧
      takeOld (fourth p.1) 0 (sample (fourth p.1) p.2) = some p.2)) = true := by decide +kernel
  have hh := member.mpr h
  rw [complete] at hh
  exact of_decide_eq_true (List.all_eq_true.mp all (a,b) hh)

inductive Event where
  | worker | commit | publishPeak | load
  deriving DecidableEq
open Event

def log : List Event → List Event := List.filter (fun e => e == worker || e == commit)

def visible (count : Nat) : List Event → List Nat
  | [] => []
  | publishPeak::xs => visible (count+1) xs
  | load::xs => count :: visible count xs
  | _::xs => visible count xs

def erased : List Event → List Event := List.filter (fun e => e == publishPeak || e == load)

theorem noLogInput (xs : List Event) (s : Nat) : visible s (erased xs) = visible s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [erased,visible] at * <;> exact ih _

theorem underdetermined :
    let early := [worker,commit,publishPeak,load,commit,load]
    let late := [worker,commit,load,publishPeak,commit,load]
    let priorReads := [1,2,3,4]
    log early = log late ∧
    takeOld third 0 (priorReads ++ visible 8 early) = some 14 ∧
    takeOld third 0 (priorReads ++ visible 8 late) = some 15 := by decide +kernel

-- Shared FIFO observations and the number of completed responses consumed
-- by the collator. Counts are relative to this old-message phase.
structure Cut (w : Work) (k s peak : Nat) : Prop where
  waiting : 10+k < w.cap
  evidence : ∃ releasedShared releasedOther elsewhere,
    releasedShared+releasedOther=k+1 ∧ releasedShared ≤ s ∧ releasedOther ≤ w.other ∧
    s ≤ (10+k)-w.other ∧ w.other ≤ 10+k ∧ elsewhere < 10 ∧
    peak = max elsewhere (endOffset w s)

theorem projection {w : Work} {k s peak : Nat} (c : Cut w k s peak) :
    valid w k s = true ∧ (10 ≤ peak ↔ 10 ≤ endOffset w s) := by
  rcases c.evidence with ⟨r,o,t,h⟩
  simp only [valid,decide_eq_true_eq]
  omega

inductive Service (w : Work) : Nat → List Nat → Nat → Prop where
  | empty {k rest} : w.cap ≤ 10+k → Service w k rest w.cap
  | stop {k s peak rest} : Cut w k s peak → 10 ≤ peak → Service w k (s::rest) (10+k)
  | next {k s peak rest n} : Cut w k s peak → peak < 10 →
      Service w (k+1) rest n → Service w k (s::rest) n

theorem serviceIntake {w : Work} {k n : Nat} {xs : List Nat} (run : Service w k xs n) :
    takeOld w k xs = some n := by
  induction run with
  | empty e => rw [takeOld.eq_def,ite_eq_left e]
  | stop cut h =>
    rw [takeOld,ite_eq_right (Nat.not_le.mpr cut.waiting)]
    simp only [(projection cut).1, ↓reduceIte,(projection cut).2.mp h]
  | next cut h _ ih =>
    rw [takeOld,ite_eq_right (Nat.not_le.mpr cut.waiting)]
    have low := mt (projection cut).2.mpr (Nat.not_le.mpr h)
    simp only [(projection cut).1, ↓reduceIte,low,ih]

-- Stage-local clock. The last shared job emits the withdrawal and the
-- refusal emits the return. A new wave sees the maximum finish of its parent wave.
structure Result where
  fifth : Nat
  block : Nat
  recovery : Nat
  withdrawal : Nat
  deriving DecidableEq, Repr

def sameWave (count blk t : Nat) (tie : Bool) : Result :=
  let taggedReturn := 2
  let taggedWithdraw := count+1
  let start := max (taggedReturn+1) (taggedWithdraw+1)
  if taggedReturn < taggedWithdraw ∨ (taggedReturn = taggedWithdraw ∧ tie) then
    ⟨t,blk,start,start+1⟩
  else
    ⟨t,blk,start+2,start⟩

def tail (a b : Nat) (tie : Bool) : Result :=
  let shared := 28-a
  if b < shared then
    -- Both triggers arrive in block five.
    sameWave (shared-b) 5 (shared-b+1) tie
  else if b = shared then
    -- Withdrawal already queued, refusal still pending.
    ⟨2,5,3,1⟩
  else if 10 ≤ shared+2 then
    -- Both are queued, return has the smaller emitted LT.
    ⟨2,5,1,2⟩
  else
    -- Joint new wave in block four, then one deferred payout.
    sameWave shared 4 1 tie


-- CP21 gas and CP25 forwarding in the v17 example. Paid size excludes the root.
def gas (units : Nat) := Transfer.GasPrices.fee ⟨100,667,436907⟩ units

def forward (cells bits : Nat) :=
  Transfer.MsgPrices.forward ⟨66667,4369067,436906667,21845⟩ ⟨cells,bits⟩

def measured (r : Result) (early late : Nat × Nat) (cells bits : Nat) :=
  let pair := if r.recovery < r.withdrawal then early else late
  gas pair.1 + gas pair.2 + forward cells bits

theorem tariff : gas 168244 = 1121628 ∧ gas 1061953 = 7079693 ∧
    gas 167387 = 1115915 ∧ gas 1062785 = 7085240 ∧ forward 13 10984 = 885601 := by
  decide +kernel

-- The ordered pairs give (return, withdrawal) units in each execution order.
def charges (r : Result) := measured r (168244,1061953) (167387,1062785) 13 10984

theorem rates (r : Result) :
    charges r = if r.recovery < r.withdrawal then 9086922 else 9086756 := by
  unfold charges measured
  split <;> decide +kernel

theorem schedule {a b : Nat} {x y : List Nat} {tie : Bool}
    (thirdReads : takeOld third 0 x = some a)
    (fourthReads : takeOld (fourth a) 0 y = some b)
    (returnFirstOnTie : a+b = 27 → tie = true) :
    let r := tail a b tie
    r.fifth = (if a ≥ 21 then 1 else max 2 (29-a-b)) ∧
    r.block = (if a ≥ 21 then 4 else 5) ∧
    (r.recovery < r.withdrawal ↔ a+b ≠ 28) ∧
    (r.withdrawal < r.recovery ↔ a+b = 28) ∧
    charges r + (if a+b = 28 then 166 else 0) = 9086922 := by
  have h := cover thirdReads fourthReads
  unfold pair at h
  simp only [tail, sameWave]
  split
  · split
    · simp only [rates]
      repeat' first | omega | split
    · exfalso
      have hs : a+b = 27 := by omega
      rename_i hbad
      exact hbad (.inr ⟨by omega,returnFirstOnTie hs⟩)
  · split
    · simp only [rates]
      repeat' first | omega | split
    · split
      · simp only [rates]
        repeat' first | omega | split
      · split
        · simp only [rates]
          repeat' first | omega | split
        · omega

theorem tieMatters : charges (tail 14 13 false) = 9086756 ∧
    charges (tail 14 13 true) = 9086922 := by decide +kernel

theorem meteredOrder {x y : List Nat} {a b : Nat} {tie : Bool}
    (h : takeOld third 0 x = some a)
    (g : takeOld (fourth a) 0 y = some b)
    (order : a+b=27 → tie = true)
    (early late : Nat × Nat) (cells bits : Nat) :
    measured (tail a b tie) early late cells bits =
      (if a+b=28 then gas late.1 + gas late.2 else gas early.1 + gas early.2) +
      forward cells bits := by
  have ord := (schedule h g order).2.2.1
  unfold measured
  simp only [ord]
  by_cases h28 : a+b=28 <;> simp [h28]

theorem combine {x y : List Event} {a b : Nat} {tie : Bool}
    (h : Service third 0 (visible 0 x) a)
    (g : Service (fourth a) 0 (visible 0 y) b)
    (order : a+b=27 → tie = true) :
    (a,b) ∈ pairs ∧
    (tail a b tie).fifth = (if 21 ≤ a then 1 else max 2 (29-a-b)) ∧
    charges (tail a b tie)
      + (if a+b=28 then 166 else 0) = 9086922 := by
  exact ⟨member.mpr (cover (serviceIntake h) (serviceIntake g)),
    (schedule (serviceIntake h) (serviceIntake g) order).1,
    (schedule (serviceIntake h) (serviceIntake g) order).2.2.2.2⟩

-- Two consecutive receipts for one account. A replay supplies the original
-- transaction fees, which need not equal gas plus all forwarding charges.
theorem settle (s : State) (p q : Tx)
    (ok : s.code = 0) (first : linked p (s.last p.account))
    (account : q.account = p.account) (state : q.before = p.after)
    (prior : q.prior = p.hash) (time : p.lt < q.lt) :
    let final := step (step s p) q
    final.code = 0 ∧ final.last q.account = some q ∧
    final.fees = s.fees + p.fee + q.fee ∧
    final.sent = s.sent ++ p.outputs ++ q.outputs := by
  have h : (step s p).code = 0 := by simp [step,ok,first]
  obtain ⟨_,_,last,fees,sent⟩ := applied s p h
  have link : linked q ((step s p).last q.account) = true := by
    rw [account,last]
    simp [linked,state,prior,time]
  have k : (step (step s p) q).code = 0 := by
    rw [step]
    simp [h,link]
  obtain ⟨_,_,final,fees',sent'⟩ := applied _ _ k
  exact ⟨k,final,by rw [fees',fees],by rw [sent',sent]⟩

theorem stale (s : State) (p q : Tx)
    (ok : s.code = 0) (first : linked p (s.last p.account))
    (account : q.account = p.account)
    (bad : q.before ≠ p.after ∨ q.prior ≠ p.hash ∨ q.lt ≤ p.lt) (old post : Nat) :
    publish old post (step (step s p) q) = (old,0,0,[]) := by
  have h : (step s p).code = 0 := by simp [step,ok,first]
  have last : (step s p).last q.account = some p := by
    rw [account]
    exact (applied s p h).2.2.1
  exact rollback _ _ _ (by rw [broken _ _ _ h last bad]; decide)


-- Connect the intake result to the linked-receipt checker. The receipt
-- projection is local to the pool account. Intervening unrelated transactions
-- do not occur in this two-element projection.
theorem receipts {x y : List Event} {a b : Nat} {tie : Bool}
    (h : Service third 0 (visible 0 x) a)
    (g : Service (fourth a) 0 (visible 0 y) b)
    (order : a+b=27 → tie = true)
    (s : State) (p q : Tx) (start : Nat)
    (times : (p.lt,q.lt) =
      let r := tail a b tie
      if a+b=28 then (start+r.withdrawal,start+r.recovery)
      else (start+r.recovery,start+r.withdrawal))
    (ok : s.code = 0) (first : linked p (s.last p.account))
    (account : q.account = p.account) (state : q.before = p.after)
    (prior : q.prior = p.hash) (old post : Nat) :
    let final := step (step s p) q
    publish old post final =
      (post,s.fees + p.fee + q.fee,final.received,s.sent ++ p.outputs ++ q.outputs) ∧
    charges (tail a b tie) + (if a+b=28 then 166 else 0) = 9086922 := by
  have sched := schedule (serviceIntake h) (serviceIntake g) order
  obtain ⟨_,_,early,late,cost⟩ := sched
  have lt : p.lt < q.lt := by
    split at times
    · obtain ⟨eq1,eq2⟩ := Prod.mk.inj times
      rw [eq1,eq2]
      exact Nat.add_lt_add_left (late.mpr ‹a+b=28›) _
    · obtain ⟨eq1,eq2⟩ := Prod.mk.inj times
      rw [eq1,eq2]
      exact Nat.add_lt_add_left (early.mpr ‹¬a+b=28›) _
  obtain ⟨code,_,fees,sent⟩ := settle s p q ok first account state prior lt
  exact ⟨by simp [publish,code,fees,sent],cost⟩

#print axioms bounds
#print axioms cover
#print axioms member
#print axioms size
#print axioms complete
#print axioms countWitness
#print axioms noLogInput
#print axioms underdetermined
#print axioms projection
#print axioms serviceIntake
#print axioms tariff
#print axioms rates
#print axioms schedule
#print axioms tieMatters
#print axioms meteredOrder
#print axioms combine
#print axioms settle
#print axioms stale
#print axioms receipts

namespace Native

-- Completeness only for the service relation. This supplies witnesses to
-- its existential count checks, without identifying the actual atomic read.
theorem liftCounts {w : Work} {k n : Nat} {xs : List Nat} (few : w.other ≤ 10)
    (h : takeOld w k xs = some n) : Service w k xs n := by
  induction xs generalizing k with
  | nil =>
    rw [takeOld] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst n
      exact .empty (by omega)
    · contradiction
  | cons s rest ih =>
    rw [takeOld] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst n
      exact .empty (by omega)
    split at h
    next validRead =>
      simp [valid] at validRead
      have c : Cut w k s (endOffset w s) := by
        refine ⟨by omega,min s (k+1),k+1-min s (k+1),0,?_⟩
        omega
      split at h
      · simp only [Option.some.injEq] at h
        subst n
        exact .stop c (by assumption)
      exact .next c (by omega) (ih h)
    next => contradiction

-- Offsets from block four start, including the earlier final wave for 21 through 23.
def returnTag (a b : Nat) := (if a+b=29 then 0 else 1000000) + 2

def sendTag (a b : Nat) :=
  if a+b<28 then 1000000+(28-a-b)+1 else (28-a)+1

def earlier (a b r w : Nat) :=
  decide (returnTag a b < sendTag a b ∨
    (returnTag a b = sendTag a b ∧ r < w))

theorem classify {a b r w : Nat} (h : pair a b)
    (tie : returnTag a b = sendTag a b → r < w) :
    (returnTag a b = sendTag a b ↔ a+b=27) ∧
    (earlier a b r w = true ↔ a+b ≠ 28) := by
  unfold pair at h
  rw [earlier, decide_eq_true_eq]
  simp only [returnTag, sendTag] at *
  split at tie <;> split at tie <;> repeat' first | omega | split

structure Meter where
  units : Nat
  gasPaid : Nat
  cells : Nat
  bits : Nat
  sentFee : Nat
  collected : Nat
  carried : Nat

abbrev firstPart (fee : Nat) := Transfer.MsgPrices.first ⟨66667,4369067,436906667,21845⟩ fee

abbrev priced (t : Tx) (m : Meter) :=
  t.aborted = 0 ∧ t.exit = 0 ∧ t.outputs.length ≤ 1 ∧
  m.gasPaid = gas m.units ∧
  m.sentFee = (if t.outputs.isEmpty then 0 else forward m.cells m.bits) ∧
  m.collected = firstPart m.sentFee ∧ m.carried + m.collected = m.sentFee ∧
  t.fee = m.gasPaid + m.collected

theorem reconcile {p q : Tx} {u v : Meter} (h : priced p u) (g : priced q v) :
    p.fee + q.fee + u.carried + v.carried =
      u.gasPaid + v.gasPaid + u.sentFee + v.sentFee := by
  unfold priced at *
  omega

structure Data where
  a : Nat
  b : Nat
  c : Nat
  x : List Event
  y : List Event
  prev : Tx
  p : Tx
  q : Tx
  u : Meter
  v : Meter
  start : Nat
  rTag : Nat
  wTag : Nat
  rId : Nat
  wId : Nat

def before (d : Data) : State :=
  { empty 0 with last := fun who => if who = d.prev.account then some d.prev else none }

def final (d : Data) := step (step (before d) d.p) d.q

def tie (d : Data) := decide (d.rId < d.wId)

abbrev admissible (d : Data) :=
  takeOld third 0 (visible 0 d.x) = some d.a ∧
  takeOld (fourth d.a) 0 (visible 0 d.y) = some d.b ∧
  d.rTag = returnTag d.a d.b ∧ d.wTag = sendTag d.a d.b ∧
  (d.rTag = d.wTag → d.rId < d.wId) ∧
  (d.p.input,d.q.input) = (if earlier d.a d.b d.rId d.wId then
    (d.rId,d.wId) else (d.wId,d.rId)) ∧
  d.p.account = d.prev.account ∧ linked d.p ((before d).last d.p.account) = true ∧
  d.q.account = d.p.account ∧ d.q.before = d.p.after ∧ d.q.prior = d.p.hash ∧
  (d.p.lt,d.q.lt) =
    (let r := tail d.a d.b (tie d)
     if d.a+d.b=28 then (d.start+r.withdrawal,d.start+r.recovery)
     else (d.start+r.recovery,d.start+r.withdrawal)) ∧
  priced d.p d.u ∧ priced d.q d.v ∧
  d.c = (tail d.a d.b (tie d)).fifth ∧
  (d.p.bounce,d.q.bounce) = (if earlier d.a d.b d.rId d.wId then (1,0) else (0,1)) ∧
  (d.u.units,d.v.units) = (if d.p.bounce=1 then (168244,1061953) else (1062785,167387)) ∧
  (d.u.sentFee,d.v.sentFee) = (if d.p.bounce=1 then (0,885601) else (885601,0))

def settled (d : Data) : Prop :=
  (d.a,d.b) ∈ pairs ∧ d.c = (if 21 ≤ d.a then 1 else max 2 (29-d.a-d.b)) ∧
  (d.p.input,d.q.input) = (if d.a+d.b=28 then (d.wId,d.rId) else (d.rId,d.wId)) ∧
  publish d.p.before d.q.after (final d) =
    (d.q.after,d.p.fee+d.q.fee,(final d).received,d.p.outputs ++ d.q.outputs) ∧
  d.p.fee+d.q.fee+d.u.carried+d.v.carried + (if d.a+d.b=28 then 166 else 0) = 9086922

theorem accepted {d : Data} (h : admissible d) : settled d := by
  obtain ⟨x,y,rTag,wTag,eq,keys,_,link,acct,st,prior,times,hp,hq,ct,roles,units,forwarded⟩ := h
  have hx := liftCounts (w := third) (by decide) x
  have hy := liftCounts (w := fourth d.a) (by simp [fourth]) y
  rw [rTag,wTag] at eq
  obtain ⟨same,first⟩ := classify (cover x y) eq
  simp only [first] at roles keys
  have ord : d.a+d.b=27 → tie d = true := by
    intro hs
    exact decide_eq_true (eq (same.mpr hs))
  have ⟨pair,amount,_⟩ := combine hx hy ord
  obtain ⟨published,cost⟩ := receipts hx hy ord (before d) d.p d.q d.start times
    rfl link acct st prior d.p.before d.q.after
  refine ⟨pair,ct.trans amount,?_,?_,?_⟩
  · by_cases h28 : d.a+d.b=28 <;> simpa [h28] using keys
  · simpa [final,before,empty] using published
  rw [reconcile hp hq,hp.2.2.2.1,hq.2.2.2.1]
  by_cases h28 : d.a+d.b=28 <;> simp only [h28, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] at roles ⊢ <;> obtain ⟨r,s⟩ := Prod.mk.inj roles <;>
    simp [r] at units forwarded <;>
    rw [units.1,units.2,forwarded.1,forwarded.2] <;>
    simp_all only [↓reduceIte] <;> decide +kernel

#print axioms classify
#print axioms liftCounts
#print axioms reconcile
#print axioms accepted
end Native

namespace Gate

-- Logical positions in an order respecting the mutex and program order.
-- These positions are not wall-clock measurements or log line numbers.
structure Window where
  release9 : Nat
  publish9 : Nat
  enter10 : Nat
  read : Nat
  full : Nat
  publish10 : Nat
  worker9 : release9 < publish9
  workerFIFO : publish9 < enter10
  caller : enter10 < read
  observes : read < full
  worker10 : full < publish10

-- Coherence only around the two synchronization cuts.
structure Ordered (w : Window) (seen : Nat → Nat) : Prop where
  before : ∀ t, t < w.publish9 → seen t < 9
  after : ∀ t, w.publish9 < t → 9 ≤ seen t
  upper : ∀ t, t < w.publish10 → seen t < 10

theorem limits {w : Window} {seen : Nat → Nat} (h : Ordered w seen) :
    (∀ t, t < w.release9 → seen t < 9) ∧ seen w.read = 9 := by
  constructor
  · exact fun t ht => h.before t (Nat.lt_trans ht w.worker9)
  · have lo := h.after w.read (Nat.lt_trans w.workerFIFO w.caller)
    have hi := h.upper w.read (Nat.lt_trans w.observes w.worker10)
    omega

-- All other visible counts are unconstrained beyond causal availability.
def prior (job : Work) (w : Window) (seen : Nat → Nat) : Nat → List Nat → Prop
  | _,[] => True
  | k,t::ts => t < w.release9 ∧ valid job k (seen t) = true ∧ prior job w seen (k+1) ts

theorem deterministic {job : Work} {w : Window} {seen : Nat → Nat} {k : Nat}
    {ts : List Nat} (h : Ordered w seen)
    (ready : prior job w seen k ts)
    (room : 10 + (k+ts.length) < job.cap)
    (possible : valid job (k+ts.length) 9 = true) (rest : List Nat) :
    takeOld job k (ts.map seen ++ seen w.read :: rest) = some (10+(k+ts.length)) := by
  induction ts generalizing k with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at *
    have high : 10 ≤ endOffset job 9 := by unfold endOffset; omega
    simp [takeOld,(limits h).2,Nat.not_le.mpr room,possible,high]
  | cons t ts ih =>
    simp only [List.length_cons] at room possible
    rw [prior] at ready
    obtain ⟨early,check,more⟩ := ready
    have low := (limits h).1 t early
    have small : endOffset job (seen t) < 10 := by
      unfold endOffset
      split
      next e =>
        simp at e
        omega
      next => omega
    have result := ih more (by omega) (by rw [show k+1+ts.length=k+(ts.length+1) by omega]; exact possible)
    have gap : ¬ job.cap ≤ 10+k := by omega
    simp only [List.map_cons,List.cons_append,List.length_cons]
    rw [takeOld,ite_eq_right gap]
    simp only [check,↓reduceIte,Nat.not_le.mpr small,result]
    congr 2
    omega

theorem width {w : Window} {seen : Nat → Nat} {ts : List Nat}
    (h : Ordered w seen) (ready : prior third w seen 0 ts)
    (lo : 10 ≤ ts.length) (hi : ts.length ≤ 13) (after : List Nat) :
    Service third 0 (ts.map seen ++ seen w.read :: after) (10+ts.length) := by
  apply Native.liftCounts (by decide)
  simpa using deterministic h ready (by simp [third]; omega)
    (by simp [valid,third]; omega) after

#print axioms limits
#print axioms deterministic
#print axioms width
end Gate


namespace Park
-- A successful task poll executes publication and response before control
-- returns to that same worker's scheduler. No timestamp represents a delay.
structure Order where
  arm : Nat
  fetch : Nat
  respond : Nat
  done : Nat
  callback : Nat
  unlock : Nat
  acquire : Nat
  read : Nat
  armed : arm < fetch
  publish : fetch < respond
  finish : respond < done
  sameWorker : done < callback
  signal : callback < unlock
  mutex : unlock < acquire
  load : acquire < read

theorem happensBefore (o : Order) : o.fetch < o.read ∧ o.respond < o.read := by
  have a := o.publish
  have b := o.finish
  have c := o.sameWorker
  have d := o.signal
  have e := o.mutex
  have f := o.load
  omega

-- The number of visible shared jobs is bounded by submissions. Reading
-- after publication nine must reflect at least that many FIFO publications.
structure Poll (o : Order) (count : Nat) : Prop where
  bounded : count + 5 ≤ 14
  coherent : o.fetch < o.read → 9 ≤ count

theorem exactNine {o : Order} {n : Nat} (p : Poll o n) : n = 9 := by
  have lo := p.coherent (happensBefore o).1
  have hi := p.bounded
  omega

-- With five nonshared jobs already issued, no earlier read can be high
-- enough to stop old admission. Counts need not be derived from a log.
theorem force {o : Order} {n s t u v : Nat} (p : Poll o n)
    (a : s ≤ 5) (b : t ≤ 6) (c : u ≤ 7) (d : v ≤ 8) (xs : List Nat) :
    takeOld third 0 (s::t::u::v::n::xs) = some 14 := by
  have aa : valid third 0 s = true := by simp [valid,third]; omega
  have bb : valid third 1 t = true := by simp [valid,third]; omega
  have cc : valid third 2 u = true := by simp [valid,third]; omega
  have dd : valid third 3 v = true := by simp [valid,third]; omega
  have low : ∀ z ≤ 8, ¬ 10 ≤ endOffset third z := by
    intro z hz
    simp [endOffset,third]
    omega
  rw [exactNine p]
  have high : 10 ≤ endOffset third 9 := by decide
  have last : valid third 4 9 = true := by decide
  have gap : third.cap = 28 := rfl
  simp [takeOld,gap,aa,bb,cc,dd,last,low s (by omega),low t (by omega),
    low u (by omega),low v d,high]

theorem service {o : Order} {n s t u v : Nat} (p : Poll o n)
    (a : s ≤ 5) (b : t ≤ 6) (c : u ≤ 7) (d : v ≤ 8) (xs : List Nat) :
    Service third 0 (s::t::u::v::n::xs) 14 :=
  Native.liftCounts (by decide) (force p a b c d xs)

-- The fifth read may still see eight when a log marker alone precedes it.
theorem markerAlone : takeOld third 0 [5,6,7,8,8,9] = some 15 ∧
    takeOld third 0 [5,6,7,8,9,9] = some 14 := by decide +kernel

#print axioms happensBefore
#print axioms exactNine
#print axioms force
#print axioms service
#print axioms markerAlone

-- The deciding load sees at least the ninth max operation. Every
-- remaining publication before a tenth submission is at most offset ten.
theorem stablePeak (later : List Nat) (prior : Nat) (h : prior ≤ 10)
    (bound : ∀ x ∈ later, x ≤ 10) : later.foldl max (max prior 10) = 10 := by
  rw [Nat.max_eq_right h]
  induction later with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, Nat.max_eq_left (bound x (by simp))]
    exact ih (fun y hy => bound y (by simp [hy]))

-- The peak computation is independent of the publication order of
-- nonshared jobs. Their remaining work is bounded by the same offset.
theorem decision {o : Order} {readCount prior s t u v : Nat} {later : List Nat}
    (causal : o.fetch < o.read → 9 ≤ readCount) (issuance : readCount + 5 ≤ 14)
    (h : prior ≤ 10) (bound : ∀ x ∈ later, x ≤ 10)
    (a : s ≤ 5) (b : t ≤ 6) (c : u ≤ 7) (d : v ≤ 8) (xs : List Nat) :
    later.foldl max (max prior (endOffset third readCount)) = 10 ∧
    Service third 0 (s::t::u::v::readCount::xs) 14 := by
  have hp : Poll o readCount := ⟨issuance,causal⟩
  refine ⟨?_,service hp a b c d xs⟩
  rw [exactNine hp]
  exact stablePeak later prior h bound

#print axioms stablePeak
#print axioms decision
end Park

end Block.Intake
