import Std
namespace Recovery

structure Event where
  pos : Nat
  linked : Bool
  durable : Bool

def advance (size done : Nat) (e : Event) : Nat :=
  if done < size ∧ e.pos = done ∧ e.linked ∧ e.durable then done + 1 else done

def run (size : Nat) := List.foldl (advance size)

theorem single (n d : Nat) (e : Event) :
    advance n d e = d ∨ (advance n d e = d + 1 ∧ d = e.pos ∧ d < n) := by
  unfold advance
  split <;> grind

theorem range {n d : Nat} (h : d ≤ n) (es : List Event) :
    d ≤ run n d es ∧ run n d es ≤ n := by
  induction es generalizing d with
  | nil => exact ⟨Nat.le_refl d, h⟩
  | cons e es ih =>
    change d ≤ run n (advance n d e) es ∧ run n (advance n d e) es ≤ n
    have := single n d e
    have mid := ih (d := advance n d e) (by omega)
    omega

theorem stale {n d : Nat} {e : Event} (h : e.pos < d) :
    advance n d e = d := by simp [advance, Nat.ne_of_lt h]

theorem once {n d : Nat} {e : Event} (h : advance n d e ≠ d)
    (es : List Event) (again : Event) (same : again.pos = e.pos) :
    advance n (run n (advance n d e) es) again = run n (advance n d e) es := by
  have := single n d e
  have mid := range (n := n) (d := advance n d e) (by omega) es
  apply stale
  omega

theorem checkpoint (n d : Nat) (xs ys : List Event) :
    run n d (xs ++ ys) = run n (run n d xs) ys := List.foldl_append

theorem interrupted (n d : Nat) (e : Event) :
    advance n d {e with durable := false} = d := by simp [advance]

-- Each immutable entry contains the entire ordered effect, including fees,
-- output messages and the resulting root. An atomic checkpoint exposes its prefix.
def observe {α β : Type} (chain : List α) (apply : β → α → β) (initial : β) (d : Nat) :=
  (chain.take d).foldl apply initial

theorem complete {α β : Type} (chain : List α) (apply : β → α → β) (initial : β)
    (es : List Event) (h : run chain.length 0 es = chain.length) :
    observe chain apply initial (run chain.length 0 es) = chain.foldl apply initial := by
  simp [observe, h]

theorem reachable : run 2 0 [⟨0,true,false⟩,⟨0,true,true⟩,⟨0,true,true⟩,⟨1,true,true⟩] = 2 := by
  decide

end Recovery
#print axioms Recovery.single
#print axioms Recovery.range
#print axioms Recovery.stale
#print axioms Recovery.once
#print axioms Recovery.checkpoint
#print axioms Recovery.interrupted
#print axioms Recovery.complete
#print axioms Recovery.reachable

namespace Recovery

-- size is the no-effect sentinel, outside the immutable chain.
def emit (size done : Nat) (e : Event) : Nat :=
  if done < size ∧ e.pos = done ∧ e.linked ∧ e.durable then e.pos else size

theorem emission (n d : Nat) (e : Event) :
    emit n d e = if advance n d e = d then n else d := by
  unfold emit advance
  split <;> simp_all

-- Read only the emitted position at each step. In particular an interrupted
-- event contributes no effects, even if its tentative receipt was computed.
def replay {α : Type} (chain : List α) (d : Nat) : List Event → List α
  | [] => []
  | e :: es => chain[emit chain.length d e]?.toList ++
      replay chain (advance chain.length d e) es

theorem stepPrefix {α : Type} (chain : List α) (d : Nat) (e : Event) :
    chain.take d ++ chain[emit chain.length d e]?.toList =
      chain.take (advance chain.length d e) := by
  rw [emission]
  by_cases h : advance chain.length d e = d
  · simp [h]
  · have inc := ((single chain.length d e).resolve_left h).1
    simp [inc, List.take_add_one]

theorem resumed {α : Type} (chain : List α) (d : Nat) (es : List Event) :
    chain.take d ++ replay chain d es = chain.take (run chain.length d es) := by
  induction es generalizing d with
  | nil => simp [replay, run]
  | cons e es ih =>
    rw [replay, ← List.append_assoc, stepPrefix, ih]
    rfl

theorem emittedPrefix {α : Type} (chain : List α) (es : List Event) :
    replay chain 0 es = chain.take (run chain.length 0 es) := by
  simpa using resumed chain 0 es

theorem queue {α : Type} (chain : List α) (es : List Event) :
    replay chain 0 es ++ chain.drop (run chain.length 0 es) = chain := by
  rw [emittedPrefix, List.take_append_drop]

theorem orderedEffects {α β : Type} (chain : List α) (effect : α → List β)
    (es : List Event) :
    (replay chain 0 es).flatMap effect ++
      (chain.drop (run chain.length 0 es)).flatMap effect = chain.flatMap effect := by
  rw [← List.flatMap_append, queue]

theorem noDoubleApply {α β : Type} (chain : List α) (txs : α → List β)
    (es : List Event) (unique : (chain.flatMap txs).Nodup) :
    ((replay chain 0 es).flatMap txs).Nodup ∧
    ∀ t ∈ (replay chain 0 es).flatMap txs,
      t ∉ (chain.drop (run chain.length 0 es)).flatMap txs := by
  rw [← orderedEffects chain txs es, List.nodup_append] at unique
  exact ⟨unique.1, fun t ht hp => unique.2.2 t ht t hp rfl⟩

theorem fees {α : Type} (chain : List α) (charge : α → Nat) (es : List Event) :
    ((replay chain 0 es).map charge).sum +
      ((chain.drop (run chain.length 0 es)).map charge).sum = (chain.map charge).sum := by
  rw [← List.sum_append, ← List.map_append, queue]

theorem resumedState {α β : Type} (chain : List α) (apply : β → α → β)
    (initial : β) (d : Nat) (es : List Event) :
    (replay chain d es).foldl apply (observe chain apply initial d) =
      observe chain apply initial (run chain.length d es) := by
  unfold observe
  rw [← List.foldl_append, resumed]

theorem replayWitness :
    replay [10,20,30] 1 [⟨1,true,false⟩,⟨2,true,true⟩,⟨1,true,true⟩,
      ⟨1,true,true⟩,⟨2,false,true⟩,⟨2,true,true⟩] = [20,30] := by
  decide

end Recovery
#print axioms Recovery.emission
#print axioms Recovery.stepPrefix
#print axioms Recovery.resumed
#print axioms Recovery.emittedPrefix
#print axioms Recovery.queue
#print axioms Recovery.orderedEffects
#print axioms Recovery.noDoubleApply
#print axioms Recovery.fees
#print axioms Recovery.resumedState
#print axioms Recovery.replayWitness

namespace Recovery

-- The output queue grows independently of the acknowledgment cursor.
def acknowledge (sent pos ready msg front : Nat) (durable : Bool) :=
  advance ready sent ⟨pos, msg == front, durable⟩

structure Outbox where
  published : List Nat
  claimed : List Nat
  deriving DecidableEq

inductive Operation where
  | enqueue (out : List Nat)
  | ack (pos msg : Nat) (durable : Bool)

def Outbox.pending (q : Outbox) := q.published.drop q.claimed.length
def Outbox.valid (q : Outbox) := q.claimed ++ q.pending = q.published

def consume (q : Outbox) (pos msg : Nat) (durable : Bool) :=
  acknowledge q.claimed.length pos q.published.length msg
    (q.published[q.claimed.length]?.getD 0) durable

def update (q : Outbox) : Operation → Outbox
  | .enqueue out => {q with published := q.published ++ out}
  | .ack pos msg durable =>
    if consume q pos msg durable = q.claimed.length then q
    else {q with claimed := q.claimed ++ [msg]}

theorem bounded {q : Outbox} (h : q.valid) : q.claimed.length ≤ q.published.length := by
  have := congrArg List.length h
  simp at this
  omega

theorem enqueued {q : Outbox} (h : q.valid) (out : List Nat) :
    (update q (.enqueue out)).pending = q.pending ++ out := by
  exact List.drop_append_of_le_length (bounded h)

theorem claim (q : Outbox) (p m : Nat) (b : Bool) :
    consume q p m b ≠ q.claimed.length ↔
      p = q.claimed.length ∧ q.published[p]? = some m ∧ b := by
  simp only [consume, acknowledge, advance, beq_iff_eq, List.getElem?_eq_some_iff]
  by_cases hp : p = q.claimed.length
  · subst p
    by_cases h : q.claimed.length < q.published.length
    · simp [h]
      grind
    · simp [h]
  · simp [hp]

theorem ackStep (q : Outbox) (p m : Nat) (b : Bool) :
    (update q (.ack p m b)).claimed.length = consume q p m b := by
  simp only [update]
  split
  · exact Eq.symm (by assumption)
  · have hs := single q.published.length q.claimed.length
        ⟨p, m == q.published[q.claimed.length]?.getD 0, b⟩
    simp only [List.length_append, List.length_singleton]
    simp only [consume, acknowledge] at *
    omega

theorem preserved (q : Outbox) (h : q.valid) (op : Operation) : (update q op).valid := by
  cases op with
  | enqueue out =>
    unfold Outbox.valid
    rw [enqueued h, ← List.append_assoc]
    exact congrArg (· ++ out) h
  | ack p m b =>
    simp only [update]
    split
    · exact h
    · obtain ⟨rfl, hm, _⟩ := (claim q p m b).mp (by assumption)
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hm
      unfold Outbox.valid Outbox.pending at *
      rw [List.drop_eq_getElem_cons lt] at h
      simpa using h

theorem fifo (ops : List Operation) (q : Outbox) (h : q.valid) :
    (ops.foldl update q).valid := by
  induction ops generalizing q with
  | nil => exact h
  | cons op ops ih => exact ih _ (preserved q h op)

theorem staleAck (q : Outbox) {p : Nat} (hp : p < q.claimed.length) (m : Nat) (b : Bool) :
    update q (.ack p m b) = q := by
  simp [update, consume, acknowledge, stale (e := ⟨p, _, b⟩) hp]

theorem queueWitness :
    [Operation.enqueue [7,7], .ack 0 7 false, .ack 1 7 true, .ack 0 7 true,
      .enqueue [9], .ack 0 7 true, .ack 1 9 true].foldl update ⟨[],[]⟩ =
      ⟨[7,7,9],[7]⟩ := by decide

end Recovery
#print axioms Recovery.bounded
#print axioms Recovery.enqueued
#print axioms Recovery.claim
#print axioms Recovery.ackStep
#print axioms Recovery.preserved
#print axioms Recovery.fifo
#print axioms Recovery.staleAck
#print axioms Recovery.queueWitness

namespace Recovery

-- A single candidate has a matching journal, signatures, proof with state,
-- and finalized marker. Gaps are refused rather than counted as progress.
def durablePrefix (j s p m : Bool) : Nat :=
  if (s ∧ ¬j) ∨ (p ∧ ¬s) ∨ (m ∧ ¬p) then 5
  else j.toNat + s.toNat + p.toNat + m.toNat

def repair (stage : Nat) (commit : Bool) :=
  if 1 ≤ stage ∧ stage ≤ 3 ∧ commit then stage+1 else stage

theorem gap (j s p m : Bool) :
    durablePrefix j s p m = 5 ↔ (s ∧ ¬j) ∨ (p ∧ ¬s) ∨ (m ∧ ¬p) := by
  cases j <;> cases s <;> cases p <;> cases m <;> decide

theorem finalized (j s p m : Bool) :
    durablePrefix j s p m = 4 ↔ j ∧ s ∧ p ∧ m := by
  cases j <;> cases s <;> cases p <;> cases m <;> decide

theorem hold (a : Nat) (writes : List Bool) (closed : a = 0 ∨ 4 ≤ a) :
    writes.foldl repair a = a := by
  induction writes with
  | nil => rfl
  | cons b rest ih =>
    have hs : repair a b = a := by unfold repair; grind
    rw [List.foldl_cons,hs,ih]

theorem progress (a : Nat) (writes : List Bool) (lo : 1 ≤ a) (hi : a ≤ 4) :
    writes.foldl repair a = min 4 (a + writes.count true) := by
  induction writes generalizing a with
  | nil => simp [Nat.min_eq_right hi]
  | cons b rest ih =>
    have bounds : 1 ≤ repair a b ∧ repair a b ≤ 4 := by unfold repair; grind
    rw [List.foldl_cons,ih _ bounds.1 bounds.2]
    cases b <;> simp [repair,Nat.min_def] <;> grind

theorem settle (a : Nat) (lo : 1 ≤ a) (hi : a ≤ 4) (writes : List Bool)
    (enough : 4 ≤ a + writes.count true) : writes.foldl repair a = 4 := by
  exact (progress a writes lo hi).trans (Nat.min_eq_left enough)

theorem cut (a : Nat) (writes : List Bool) :
    (false :: writes).foldl repair a = writes.foldl repair a := by simp [repair]

-- Marker reuse is only a logical publication if the cursor still points
-- at the linked entry. This is separate from re-executing a client API.
def receipt (pos : Nat) (link : Bool) (phase : Nat) : Event := ⟨pos,link,phase == 4⟩

theorem publication (size done pos phase : Nat) (link : Bool) :
    advance size done (receipt pos link phase) ≠ done ↔
      done < size ∧ pos = done ∧ link ∧ phase = 4 := by
  simp [advance,receipt]

theorem replayOnce (size done pos : Nat) (h : done < size) (atHead : pos = done)
    (middle : List Event) (later : Nat) (link : Bool) :
    let after := run size (advance size done (receipt pos true 4)) middle
    advance size after (receipt pos link later) = after := by
  exact once ((publication ..).mpr ⟨h, atHead, rfl, rfl⟩) middle _ rfl

end Recovery
#print axioms Recovery.gap
#print axioms Recovery.finalized
#print axioms Recovery.hold
#print axioms Recovery.progress
#print axioms Recovery.settle
#print axioms Recovery.cut
#print axioms Recovery.publication
#print axioms Recovery.replayOnce

namespace Recovery

-- Per exact delivery identity. Phase 0 keeps the pending source alone.
-- Phase 1 has a durable delivery and the source. Phase 2 has released the
-- source. A process interruption can occur after either durable operation.
def sourceStage (a : Nat) (same saved : Bool) :=
  if a = 0 ∧ same ∧ saved then 1 else a

def sourceRelease (a : Nat) (same synced : Bool) :=
  if a = 1 ∧ same ∧ synced then 2 else a

structure Attempt where
  same : Bool
  saved : Bool
  synced : Bool

def deliver (a : Nat) (e : Attempt) :=
  sourceRelease (sourceStage a e.same e.saved) e.same e.synced

theorem retainedSource (e : Attempt) (miss : ¬ (e.same ∧ e.saved)) :
    deliver 0 e = 0 := by unfold deliver sourceRelease sourceStage; grind

theorem releasedSource (a : Nat) (e : Attempt) (pending : a < 2) :
    deliver a e = 2 ↔ e.same ∧ (a = 1 ∨ e.saved) ∧ e.synced := by
  unfold deliver sourceRelease sourceStage
  grind

theorem failedSourceAck (e : Attempt) (ok : e.same ∧ e.saved) (cut : ¬ e.synced) :
    deliver 0 e = 1 := by unfold deliver sourceRelease sourceStage; grind

theorem sameSource (a : Nat) (e : Attempt) (other : ¬ e.same) :
    deliver a e = a := by unfold deliver sourceRelease sourceStage; grind

theorem deliverBound (a : Nat) (e : Attempt) (ok : a ≤ 2) :
    a ≤ deliver a e ∧ deliver a e ≤ 2 := by
  unfold deliver sourceRelease sourceStage
  grind

theorem terminalDelivery (es : List Attempt) : es.foldl deliver 2 = 2 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have : deliver 2 e = 2 := by have := deliverBound 2 e (by decide); omega
    rw [List.foldl_cons,this,ih]

-- Count changes to the two durable records, including when both are
-- committed during one attempt. Retries can make calls without a change.
def crossings (phase a : Nat) : List Attempt → Nat
  | [] => 0
  | e :: es =>
    (if a < phase ∧ phase ≤ deliver a e then 1 else 0) +
      crossings phase (deliver a e) es

theorem deliveries (a : Nat) (es : List Attempt) (ok : a ≤ 2) :
    a ≤ es.foldl deliver a ∧ es.foldl deliver a ≤ 2 := by
  induction es generalizing a with
  | nil => simp [ok]
  | cons e es ih =>
    obtain ⟨lo,hi⟩ := deliverBound a e ok
    exact ⟨Nat.le_trans lo (ih _ hi).1,(ih _ hi).2⟩

theorem singleCrossing (phase a : Nat) (es : List Attempt) (ok : a ≤ 2) :
    crossings phase a es = if a < phase ∧ phase ≤ es.foldl deliver a then 1 else 0 := by
  induction es generalizing a with
  | nil => simp only [crossings,List.foldl_nil]; grind
  | cons e es ih =>
    obtain ⟨lo,hi⟩ := deliverBound a e ok
    have := deliveries _ es hi
    rw [crossings,ih _ hi,List.foldl_cons]
    grind

theorem sourceOrder (es : List Attempt) :
    crossings 2 0 es ≤ crossings 1 0 es ∧ crossings 1 0 es ≤ 1 := by
  rw [singleCrossing 2 0 es (by decide),singleCrossing 1 0 es (by decide)]
  grind

theorem retryAfterCut (first retry : Attempt) (ok : first.same ∧ first.saved)
    (cut : ¬ first.synced) (ack : retry.same ∧ retry.synced) (later : List Attempt) :
    (first :: retry :: later).foldl deliver 0 = 2 := by
  have retryOk := (releasedSource 1 retry (by decide)).mpr ⟨ack.1,Or.inl rfl,ack.2⟩
  rw [List.foldl_cons,failedSourceAck first ok cut,List.foldl_cons,retryOk,terminalDelivery]

end Recovery

#print axioms Recovery.retainedSource
#print axioms Recovery.releasedSource
#print axioms Recovery.failedSourceAck
#print axioms Recovery.sameSource
#print axioms Recovery.deliverBound
#print axioms Recovery.terminalDelivery
#print axioms Recovery.deliveries
#print axioms Recovery.singleCrossing
#print axioms Recovery.sourceOrder
#print axioms Recovery.retryAfterCut

namespace Recovery.Archive

-- A published masterchain height authorizes at most that many shard
-- checkpoints. Both cursors count entries after the same immutable origin.
structure State where
  master : Nat
  shard : Nat

structure Attempt where
  client : Bool
  event : Event

def valid (n : Nat) (s : State) := s.shard ≤ s.master ∧ s.master ≤ n

def step (n : Nat) (s : State) (a : Attempt) : State :=
  if a.client then {s with shard := advance s.master s.shard a.event}
  else {s with master := advance n s.master a.event}

def finish (n : Nat) := List.foldl (step n)

-- Emit the applied shard position on a successful client advance. The
-- local cap is a moving value, so the global sentinel must stay distinct.
def receipt (n : Nat) (s : State) (a : Attempt) :=
  if a.client && emit s.master s.shard a.event < s.master then s.shard else n

def applied {α : Type} (chain : List α) (s : State) : List Attempt → List α
  | [] => []
  | a :: rest => chain[receipt chain.length s a]?.toList ++ applied chain (step chain.length s a) rest

theorem safe {n : Nat} {s : State} (ok : valid n s) (a : Attempt) :
    valid n (step n s a) ∧ s.master ≤ (step n s a).master ∧ s.shard ≤ (step n s a).shard := by
  have := single n s.master a.event
  have := single s.master s.shard a.event
  unfold valid at *
  unfold step
  split <;> simp only <;> omega

theorem progress {n : Nat} {s : State} (ok : valid n s) (xs : List Attempt) :
    valid n (finish n s xs) ∧ s.master ≤ (finish n s xs).master ∧ s.shard ≤ (finish n s xs).shard := by
  induction xs generalizing s with
  | nil => exact ⟨ok, Nat.le_refl _, Nat.le_refl _⟩
  | cons a rest ih =>
    obtain ⟨next,m,c⟩ := safe ok a
    obtain ⟨final,m',c'⟩ := ih next
    exact ⟨final, Nat.le_trans m m', Nat.le_trans c c'⟩

theorem checkpoint (n : Nat) (s : State) (left right : List Attempt) :
    finish n s (left ++ right) = finish n (finish n s left) right := List.foldl_append

theorem interrupted (n : Nat) (s : State) (b : Bool) (e : Event) :
    step n s ⟨b,{e with durable := false}⟩ = s := by
  cases b <;> simp [step,advance]

theorem blocked (n : Nat) (s : State) (e : Event) (ahead : s.master ≤ e.pos) :
    step n s ⟨true,e⟩ = s := by
  have unchanged : advance s.master s.shard e = s.shard := by
    unfold advance
    split <;> omega
  simp [step,unchanged]

theorem independent (n : Nat) (s : State) (e : Event) :
    (step n s ⟨false,e⟩).shard = s.shard ∧ (step n s ⟨true,e⟩).master = s.master := by
  simp [step]

theorem receiptIff {n : Nat} {s : State} (a : Attempt) :
    receipt n s a = if (step n s a).shard = s.shard then n else s.shard := by
  have := single s.master s.shard a.event
  simp [receipt,emission,step]
  grind

theorem follow {α : Type} (chain : List α) (s : State) (a : Attempt) :
    chain.take s.shard ++ chain[receipt chain.length s a]?.toList =
      chain.take (step chain.length s a).shard := by
  rw [receiptIff]
  have next : (step chain.length s a).shard = s.shard ∨
      (step chain.length s a).shard = s.shard+1 := by
    have := single s.master s.shard a.event
    unfold step
    split <;> simp only <;> grind
  rcases next with h|h <;> simp [h,List.take_add_one]

theorem resumed {α : Type} (chain : List α) {s : State} (ok : valid chain.length s) (xs : List Attempt) :
    chain.take s.shard ++ applied chain s xs =
      chain.take (finish chain.length s xs).shard := by
  induction xs generalizing s with
  | nil => simp [applied,finish]
  | cons a rest ih =>
    rw [applied, ← List.append_assoc, follow chain s, ih (safe ok a).1]
    rfl

theorem pending {α : Type} (chain : List α) {s : State} (ok : valid chain.length s) (xs : List Attempt) :
    let final := finish chain.length s xs
    chain.take s.shard ++ applied chain s xs ++
        (chain.take final.master).drop final.shard = chain.take final.master := by
  rw [resumed chain ok xs]
  have bounded := (progress ok xs).1.1
  simpa only [List.take_take,Nat.min_eq_left bounded] using
    List.take_append_drop (finish chain.length s xs).shard (chain.take (finish chain.length s xs).master)

theorem complete {α : Type} (chain : List α) {s : State} (ok : valid chain.length s)
    (xs : List Attempt) (done : (finish chain.length s xs).shard = chain.length) :
    chain.take s.shard ++ applied chain s xs = chain := by
  rw [resumed chain ok xs,done,List.take_length]

theorem checkpointEffects {α : Type} (chain : List α) (s : State) (left right : List Attempt) :
    applied chain s (left ++ right) =
      applied chain s left ++ applied chain (finish chain.length s left) right := by
  induction left generalizing s with
  | nil => simp [applied,finish]
  | cons a rest ih =>
    simp only [List.cons_append,applied,ih,List.append_assoc]
    rfl

theorem noDoubleApply {α β : Type} (chain : List α) (txs : α → List β) {s : State}
    (ok : valid chain.length s) (xs : List Attempt) (unique : (chain.flatMap txs).Nodup) :
    let posted := (chain.take s.shard ++ applied chain s xs).flatMap txs
    posted.Nodup ∧ ∀ t ∈ posted, t ∉ (chain.drop (finish chain.length s xs).shard).flatMap txs := by
  have all : (chain.take s.shard ++ applied chain s xs) ++
      chain.drop (finish chain.length s xs).shard = chain := by
    rw [resumed chain ok xs,List.take_append_drop]
  rw [← all,List.flatMap_append,List.nodup_append] at unique
  exact ⟨unique.1,fun t ht hp => unique.2.2 t ht t hp rfl⟩

theorem fees {α : Type} (chain : List α) (charge : α → Nat) {s : State} (ok : valid chain.length s)
    (xs : List Attempt) :
    let final := finish chain.length s xs
    ((chain.take s.shard).map charge).sum + ((applied chain s xs).map charge).sum +
        (((chain.take final.master).drop final.shard).map charge).sum =
      ((chain.take final.master).map charge).sum := by
  simp only
  rw [← List.sum_append,← List.map_append,← List.sum_append,← List.map_append,pending chain ok xs]

theorem gap : finish 4 ⟨4,2⟩ [⟨true,⟨2,true,false⟩⟩,⟨false,⟨2,true,true⟩⟩,
     ⟨true,⟨2,true,true⟩⟩,⟨true,⟨2,true,true⟩⟩] = ⟨4,3⟩ := rfl

end Recovery.Archive
#print axioms Recovery.Archive.safe
#print axioms Recovery.Archive.progress
#print axioms Recovery.Archive.checkpoint
#print axioms Recovery.Archive.interrupted
#print axioms Recovery.Archive.blocked
#print axioms Recovery.Archive.independent
#print axioms Recovery.Archive.receiptIff
#print axioms Recovery.Archive.follow
#print axioms Recovery.Archive.resumed
#print axioms Recovery.Archive.pending
#print axioms Recovery.Archive.complete
#print axioms Recovery.Archive.checkpointEffects
#print axioms Recovery.Archive.noDoubleApply
#print axioms Recovery.Archive.fees
#print axioms Recovery.Archive.gap

namespace Recovery.Joint

-- One atomic block publication appends all of that block's outputs. A claim
-- may interleave with any later publication, including a retry of the block.
structure State where
  done : Nat
  box : Outbox
  deriving DecidableEq

inductive Action where
  | block (e : Event)
  | ack (pos msg : Nat) (durable : Bool)

def empty : State := ⟨0,⟨[],[]⟩⟩
def events (xs : List Action) := xs.filterMap fun
  | .block e => some e
  | .ack _ _ _ => none

variable {α : Type} (chain : List α) (out : α → List Nat)

def step (s : State) : Action → State
  | .block e =>
    let fresh := chain[emit chain.length s.done e]?.toList.flatMap out
    ⟨advance chain.length s.done e, update s.box (.enqueue fresh)⟩
  | .ack p m b => {s with box := update s.box (.ack p m b)}

def finish (s : State) (xs : List Action) := xs.foldl (step chain out) s

def valid (s : State) :=
  s.done ≤ chain.length ∧ s.box.valid ∧
  s.box.published = (chain.take s.done).flatMap out

theorem safeStep (s : State) (h : valid chain out s) (a : Action) :
    valid chain out (step chain out s a) := by
  obtain ⟨bound,box,pub⟩ := h
  cases a with
  | block e =>
    refine ⟨?_,preserved _ box (.enqueue _),?_⟩
    · have := single chain.length s.done e
      simp only [step]
      omega
    · simp only [step,update,pub,← List.flatMap_append,stepPrefix]
  | ack p m b =>
    refine ⟨bound,preserved _ box (.ack p m b),?_⟩
    simp only [step,update]
    split <;> exact pub

theorem safe (s : State) (h : valid chain out s) (xs : List Action) :
    valid chain out (finish chain out s xs) := by
  induction xs generalizing s with
  | nil => exact h
  | cons a xs ih => exact ih _ (safeStep chain out s h a)

theorem start (xs : List Action) : valid chain out (finish chain out empty xs) :=
  safe chain out empty (by simp [valid,empty,Outbox.valid,Outbox.pending]) xs

theorem checkpoint (s : State) (xs ys : List Action) :
    finish chain out s (xs ++ ys) = finish chain out (finish chain out s xs) ys :=
  List.foldl_append

theorem project (s : State) (xs : List Action) :
    (finish chain out s xs).done = run chain.length s.done (events xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    change (finish chain out (step chain out s a) xs).done = _
    rw [ih]
    cases a <;> rfl

theorem published (xs : List Action) :
    (finish chain out empty xs).box.published =
      (replay chain 0 (events xs)).flatMap out := by
  rw [(start chain out xs).2.2,project,emittedPrefix]
  rfl

theorem ordered (xs : List Action) :
    let s := finish chain out empty xs
    s.box.claimed ++ s.box.pending ++ (chain.drop s.done).flatMap out =
      chain.flatMap out := by
  dsimp only
  have h := start chain out xs
  rw [h.2.1,h.2.2,← List.flatMap_append,List.take_append_drop]

theorem distinct (xs : List Action) (unique : (chain.flatMap out).Nodup) :
    let s := finish chain out empty xs
    s.box.claimed.Nodup ∧ ∀ m ∈ s.box.claimed,
      m ∉ s.box.pending ++ (chain.drop s.done).flatMap out := by
  rw [← ordered chain out xs,List.append_assoc,List.nodup_append] at unique
  exact ⟨unique.1,fun m hm hp => unique.2.2 m hm m hp rfl⟩

theorem monotone (s : State) (xs : List Action) :
    s.done ≤ (finish chain out s xs).done ∧
    s.box.claimed.length ≤ (finish chain out s xs).box.claimed.length := by
  induction xs generalizing s with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons a xs ih =>
    change s.done ≤ (finish chain out (step chain out s a) xs).done ∧
      s.box.claimed.length ≤ (finish chain out (step chain out s a) xs).box.claimed.length
    have mid := ih (step chain out s a)
    cases a with
    | block e =>
      have := single chain.length s.done e
      refine ⟨Nat.le_trans ?_ mid.1,mid.2⟩
      change s.done ≤ advance chain.length s.done e
      omega
    | ack p m b =>
      refine ⟨mid.1,Nat.le_trans ?_ mid.2⟩
      simp only [step,ackStep,consume,acknowledge,advance]
      split <;> omega

theorem interrupted (s : State) (p m : Nat) (link : Bool) :
    step chain out s (.block ⟨p,link,false⟩) = s ∧
    step chain out s (.ack p m false) = s := by
  simp [step,update,consume,acknowledge,advance,emit]

theorem complete (xs : List Action) (done : (finish chain out empty xs).done = chain.length)
    (drained : (finish chain out empty xs).box.pending = []) :
    (finish chain out empty xs).box.claimed = chain.flatMap out := by
  simpa [done,drained] using ordered chain out xs

theorem blockOnce (s : State) (e f : Event) (xs : List Action)
    (paid : (step chain out s (.block e)).done ≠ s.done) (same : f.pos = e.pos) :
    let t := finish chain out (step chain out s (.block e)) xs
    step chain out t (.block f) = t := by
  have h := (monotone chain out (step chain out s (.block e)) xs).1
  have inc := (single chain.length s.done e).resolve_left paid
  let t := finish chain out (step chain out s (.block e)) xs
  have past : f.pos < t.done := by
    change advance chain.length s.done e ≤ t.done at h
    omega
  change step chain out t (.block f) = t
  simp [step,update,emission,stale past]

theorem ackOnce (s : State) (p m n : Nat) (b c : Bool) (xs : List Action)
    (paid : (step chain out s (.ack p m b)).box.claimed.length ≠ s.box.claimed.length) :
    let t := finish chain out (step chain out s (.ack p m b)) xs
    step chain out t (.ack p n c) = t := by
  have h := (monotone chain out (step chain out s (.ack p m b)) xs).2
  let t := finish chain out (step chain out s (.ack p m b)) xs
  change (update s.box (.ack p m b)).claimed.length ≤ t.box.claimed.length at h
  simp only [step,ackStep] at paid
  rw [ackStep] at h
  have eq := ((claim s.box p m b).mp paid).1
  have past : p < t.box.claimed.length := by
    simp only [consume,acknowledge,advance] at paid h
    split at paid <;> grind
  change step chain out t (.ack p n c) = t
  simp [step,staleAck t.box past]

theorem resumed {β : Type} (apply : β → α → β) (initial : β) (s : State) (xs : List Action) :
    (replay chain s.done (events xs)).foldl apply (observe chain apply initial s.done) =
      observe chain apply initial (finish chain out s xs).done := by
  rw [project,resumedState]

theorem fees (charge : α → Nat) (xs : List Action) :
    ((replay chain 0 (events xs)).map charge).sum +
    ((chain.drop (finish chain out empty xs).done).map charge).sum = (chain.map charge).sum := by
  rw [project]
  exact Recovery.fees chain charge (events xs)

theorem noDoubleApply {β : Type} (txs : α → List β) (xs : List Action)
    (unique : (chain.flatMap txs).Nodup) :
    ((replay chain 0 (events xs)).flatMap txs).Nodup ∧
    ∀ t ∈ (replay chain 0 (events xs)).flatMap txs,
      t ∉ (chain.drop (finish chain out empty xs).done).flatMap txs := by
  rw [project]
  exact Recovery.noDoubleApply chain txs (events xs) unique

theorem witness :
    finish [[2,2],[3]] id empty [.block ⟨0,true,false⟩,.ack 0 2 true,
      .block ⟨0,true,true⟩,.ack 0 2 true,.ack 1 2 false,.block ⟨0,true,true⟩,
      .block ⟨1,true,true⟩,.ack 0 2 true,.ack 1 2 true,.ack 2 3 false] = ⟨2,⟨[2,2,3],[2,2]⟩⟩ := by decide

end Recovery.Joint
#print axioms Recovery.Joint.safeStep
#print axioms Recovery.Joint.safe
#print axioms Recovery.Joint.start
#print axioms Recovery.Joint.checkpoint
#print axioms Recovery.Joint.project
#print axioms Recovery.Joint.published
#print axioms Recovery.Joint.ordered
#print axioms Recovery.Joint.distinct
#print axioms Recovery.Joint.monotone
#print axioms Recovery.Joint.interrupted
#print axioms Recovery.Joint.complete
#print axioms Recovery.Joint.blockOnce
#print axioms Recovery.Joint.ackOnce
#print axioms Recovery.Joint.resumed
#print axioms Recovery.Joint.fees
#print axioms Recovery.Joint.noDoubleApply
#print axioms Recovery.Joint.witness

namespace Recovery.Close

-- One completed delivery and one immutable close binding. Model the old and
-- new durable outcomes of a write error separately from the writer's view.
structure Row where
  payload : Bool
  offer : Bool
  released : Bool
  journal : Bool
  deriving DecidableEq

structure State where
  disk : Row
  blocked : Bool
  deriving DecidableEq

inductive Result where
  | ok
  | missed
  | stored
  deriving DecidableEq

structure Request where
  pos : Fin 3
  same : Bool
  result : Result

inductive Action where
  | write (r : Request)
  | reopen

def layout (n : Nat) : Row := ⟨decide (n < 2),n == 1,n == 2,n == 3⟩

def phase (d : Row) : Nat :=
  if d.journal then 3 else if d.released then 2 else if d.offer then 1 else 0

def valid (s : State) := s.disk = layout (phase s.disk)
def visible (s : State) := if s.blocked then none else some s.disk

def eligible (d : Row) (p : Fin 3) : Bool :=
  if p.val = 0 then d.payload && !d.offer
  else if p.val = 1 then d.payload && d.offer
  else d.released

def install (d : Row) (p : Fin 3) : Row :=
  if p.val = 0 then {d with offer := true}
  else if p.val = 1 then {d with payload := false,offer := false,released := true}
  else {d with released := false,journal := true}

def step (s : State) : Action → State
  | .reopen => {s with blocked := false}
  | .write r =>
    if s.blocked || !r.same || !eligible s.disk r.pos then s
    else ⟨if r.result = .missed then s.disk else install s.disk r.pos,r.result != .ok⟩

def event (s : State) : Action → Event
  | .reopen => ⟨0,false,false⟩
  | .write r => ⟨r.pos.val,!s.blocked && r.same,r.result != .missed⟩

def finish (s : State) (xs : List Action) := xs.foldl step s

theorem bound (d : Row) : phase d ≤ 3 := by
  unfold phase
  grind

theorem atPhase (n : Nat) (h : n ≤ 3) : phase (layout n) = n := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> rfl

theorem corresponds (s : State) (ok : valid s) (a : Action) :
    (step s a).disk = layout (advance 3 (phase s.disk) (event s a)) := by
  cases a with
  | reopen => simpa [step,event,advance,valid] using ok
  | write r =>
    obtain ⟨d,b⟩ := s
    change d = layout (phase d) at ok
    generalize h : phase d = n at *
    have hn : n ≤ 3 := h ▸ bound d
    subst d
    obtain ⟨p,m,k⟩ := r
    have eq : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases eq with rfl|rfl|rfl|rfl <;> cases b <;> cases m <;> cases k <;>
      revert p <;> decide

theorem projection (s : State) (ok : valid s) (a : Action) :
    phase (step s a).disk = advance 3 (phase s.disk) (event s a) := by
  rw [corresponds s ok, atPhase]
  have := bound s.disk
  have := single 3 (phase s.disk) (event s a)
  omega

theorem preserved (s : State) (ok : valid s) (a : Action) : valid (step s a) := by
  rw [valid,projection s ok,corresponds s ok]

theorem safe (s : State) (ok : valid s) (xs : List Action) :
    valid (finish s xs) ∧ phase s.disk ≤ phase (finish s xs).disk := by
  induction xs generalizing s with
  | nil => exact ⟨ok,Nat.le_refl _⟩
  | cons a xs ih =>
    have mid := ih _ (preserved s ok a)
    refine ⟨mid.1,Nat.le_trans ?_ mid.2⟩
    rw [projection s ok]
    have := single 3 (phase s.disk) (event s a)
    omega

theorem atomic (s : State) (ok : valid s) (xs : List Action) :
    let d := (finish s xs).disk
    (d.payload = false ↔ d.released ∨ d.journal) ∧
    ¬(d.released ∧ d.journal) ∧ (d.offer → d.payload) := by
  dsimp only
  have h := (safe s ok xs).1
  unfold valid at h
  rw [h]
  have := bound (finish s xs).disk
  simp [layout]
  omega

theorem refused (s : State) (r : Request) (h : ¬r.same) : step s (.write r) = s := by
  simp [step,h]

theorem fenced (s : State) (h : s.blocked) (rs : List Request) :
    finish s (rs.map Action.write) = s ∧ visible s = none := by
  refine ⟨?_,by simp [visible,h]⟩
  induction rs with
  | nil => rfl
  | cons r rs ih => simpa [finish,step,h] using ih

theorem reopen (s : State) : visible (step s .reopen) = some s.disk := rfl

theorem uncertain (s : State) (r : Request) (go : ¬s.blocked ∧ r.same ∧ eligible s.disk r.pos)
    (error : r.result ≠ .ok) :
    let t := step s (.write r)
    visible t = none ∧
    (t.disk = s.disk ∨ t.disk = install s.disk r.pos) := by
  obtain ⟨a,b,c⟩ := go
  simp [visible,step,a,b,c,error]
  grind

theorem checkpoint (s : State) (xs ys : List Action) :
    finish s (xs ++ ys) = finish (finish s xs) ys := List.foldl_append

theorem terminal (s : State) (ok : valid s) (xs : List Action) (gone : s.disk.payload = false) :
    (finish s xs).disk.payload = false := by
  have h := safe s ok xs
  unfold valid at ok h
  rw [ok] at gone
  rw [h.1]
  simp [layout] at gone ⊢
  omega

theorem staleRequest (s : State) (ok : valid s) (r : Request) (past : r.pos.val < phase s.disk) :
    step s (.write r) = s := by
  have no : eligible s.disk r.pos = false := by
    unfold valid at ok
    rw [ok]
    have := bound s.disk
    simp [eligible,layout]
    grind
  simp [step,no]

theorem noRepeat (s : State) (ok : valid s) (r t : Request) (xs : List Action)
    (changed : (step s (.write r)).disk ≠ s.disk) (same : r.pos = t.pos) :
    let u := finish (step s (.write r)) xs
    step u (.write t) = u := by
  have ⟨v,h⟩ := safe _ (preserved s ok (.write r)) xs
  apply staleRequest _ v
  rw [projection s ok] at h
  have inc : advance 3 (phase s.disk) (event s (.write r)) ≠ phase s.disk := by
    intro equal
    exact changed ((corresponds s ok (.write r)).trans (by rw [equal]; exact Eq.symm ok))
  have good := (single 3 (phase s.disk) (event s (.write r))).resolve_left inc
  have pos : phase s.disk = r.pos.val := good.2.1
  rw [← same]
  omega

theorem retry :
    finish ⟨layout 0,false⟩ [.write ⟨0,true,.ok⟩,.write ⟨1,true,.stored⟩,
      .write ⟨2,true,.ok⟩,.reopen,.write ⟨1,true,.ok⟩,.write ⟨2,true,.missed⟩,
      .reopen,.write ⟨2,true,.ok⟩] = ⟨layout 3,false⟩ := by decide

end Recovery.Close
#print axioms Recovery.Close.bound
#print axioms Recovery.Close.atPhase
#print axioms Recovery.Close.corresponds
#print axioms Recovery.Close.projection
#print axioms Recovery.Close.preserved
#print axioms Recovery.Close.safe
#print axioms Recovery.Close.atomic
#print axioms Recovery.Close.refused
#print axioms Recovery.Close.fenced
#print axioms Recovery.Close.reopen
#print axioms Recovery.Close.uncertain
#print axioms Recovery.Close.checkpoint
#print axioms Recovery.Close.terminal
#print axioms Recovery.Close.staleRequest
#print axioms Recovery.Close.noRepeat
#print axioms Recovery.Close.retry

namespace Recovery.Rescan

-- A serial scan of references into one immutable history. Positions are
-- zero based. Each observation includes an existing handle. The applied
-- bit must describe the committed prefix at that step. A durable result
-- means the new work survived recovery, independent of any reply.
structure Seen (α : Type) where
  pos : Nat
  item : α
  applied : Bool
  durable : Bool

variable {α β : Type}

def event (x : Seen α) : Event := ⟨x.pos, true, x.durable⟩

def last (h : List α) (d : Nat) (xs : List (Seen α)) :=
  run h.length d (xs.map event)

-- Reject conflicting old references and gaps before projecting to Event.
def valid [DecidableEq α] (h : List α) (d : Nat) : List (Seen α) → Bool
  | [] => true
  | x :: xs =>
    h[x.pos]? == some x.item && x.pos ≤ d && x.applied == decide (x.pos < d) &&
    valid h (advance h.length d (event x)) xs

-- The shard client skips an applied handle. The engine's ordinary apply
-- loop also skips it. Pre-application has an additional state check.
def shard (x : Seen α) := if x.applied then false else true

def engine (pre : Bool) (hasState : Seen α → Bool) (x : Seen α) :=
  !((pre && hasState x) || x.applied)

def commits (start : Seen α → Bool) (xs : List (Seen α)) : List α :=
  (xs.filter fun x => start x && x.durable).map Seen.item

theorem ordinary (hasState : Seen α → Bool) (xs : List (Seen α)) :
    commits (engine false hasState) xs = commits shard xs := by
  have eq : engine false hasState = shard := by
    funext x
    cases a : x.applied <;> simp [engine, shard, a]
  rw [eq]

variable [DecidableEq α] {h : List α} {d : Nat} {xs ys zs : List (Seen α)}

theorem project (ok : valid h d xs) :
    commits shard xs = replay h d (xs.map event) := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    simp only [valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨same, le⟩, applied⟩, rest⟩ := ok
    obtain ⟨lt, item⟩ := List.getElem?_eq_some_iff.mp same
    rw [List.map_cons, replay, ← ih rest]
    by_cases eq : x.pos = d
    · subst d
      cases saved : x.durable <;> simp [commits, shard, applied, emit, event, saved, lt, item]
    · have old : x.pos < d := by omega
      simp [commits, shard, applied, old, emit, event, eq]

theorem committedPrefix (ok : valid h d xs) :
    h.take d ++ commits shard xs = h.take (last h d xs) := by
  rw [project ok, resumed]
  rfl

theorem count (bound : d ≤ h.length) (ok : valid h d xs) :
    last h d xs = d + (commits shard xs).length := by
  have cap : last h d xs ≤ h.length := (range bound (xs.map event)).2
  have size := congrArg List.length (committedPrefix ok)
  simpa [List.length_take, Nat.min_eq_left cap, Nat.min_eq_left bound] using size.symm

-- Each new identity occurs once and has no earlier committed receipt.
theorem distinct (effects : α → List β) (ok : valid h d xs)
    (unique : ((h.take (last h d xs)).flatMap effects).Nodup) :
    ((commits shard xs).flatMap effects).Nodup ∧
    ∀ t ∈ (h.take d).flatMap effects, t ∉ (commits shard xs).flatMap effects := by
  rw [← committedPrefix ok, List.flatMap_append, List.nodup_append] at unique
  exact ⟨unique.2.1, fun t before after => unique.2.2 t before t after rfl⟩

theorem charges (fee : α → Nat) (ok : valid h d xs) :
    ((h.take d).map fee).sum + ((commits shard xs).map fee).sum =
      ((h.take (last h d xs)).map fee).sum := by
  rw [← List.sum_append, ← List.map_append, committedPrefix ok]

theorem ledger (apply : β → α → β) (initial : β) (ok : valid h d xs) :
    (commits shard xs).foldl apply (observe h apply initial d) =
      observe h apply initial (last h d xs) := by
  rw [project ok, resumedState]
  rfl

-- Repeated references and interrupted attempts may differ between scans.
theorem equivalent (hasState : Seen α → Bool) (bound : d ≤ h.length)
    (a : valid h d xs) (b : valid h d ys)
    (same : (commits shard xs).length = (commits (engine false hasState) ys).length) :
    commits shard xs = commits (engine false hasState) ys := by
  rw [ordinary] at same ⊢
  apply List.append_cancel_left (as := h.take d)
  rw [committedPrefix a, committedPrefix b, count bound a, count bound b, same]

theorem join (h : List α) (d : Nat) (xs ys : List (Seen α)) :
    valid h d (xs ++ ys) = (valid h d xs && valid h (last h d xs) ys) ∧
    last h d (xs ++ ys) = last h (last h d xs) ys := by
  induction xs generalizing d with
  | nil => simp [valid, last, run]
  | cons x xs ih =>
    obtain ⟨a, b⟩ := ih (advance h.length d (event x))
    rw [List.cons_append, valid, valid, a, ← Bool.and_assoc]
    exact ⟨rfl, b⟩

theorem inert (bound : d ≤ h.length) (ok : valid h d ys)
    (empty : ∀ y ∈ ys, y.applied ∨ y.durable = false) :
    last h d ys = d ∧ commits shard ys = [] := by
  have zero : commits shard ys = [] := by
    have f : ys.filter (fun y => shard y && y.durable) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      rcases empty y hy with a | e
      · simp [shard, a]
      · simp [e]
    simp [commits, f]
  exact ⟨by rw [count bound ok, zero]; rfl, zero⟩

-- Insert a rescan at any cut without losing the validity of the suffix.
theorem interrupt (bound : d ≤ h.length) (ok : valid h d (xs ++ zs))
    (extra : valid h (last h d xs) ys)
    (empty : ∀ y ∈ ys, y.applied ∨ y.durable = false) :
    valid h d (xs ++ ys ++ zs) ∧ last h d (xs ++ ys ++ zs) = last h d (xs ++ zs) ∧
    commits shard (xs ++ ys ++ zs) = commits shard (xs ++ zs) := by
  have cap : last h d xs ≤ h.length := (range bound (xs.map event)).2
  obtain ⟨same, zero⟩ := inert cap extra empty
  rw [(join ..).1, Bool.and_eq_true] at ok
  refine ⟨?_, ?_, ?_⟩
  · rw [(join ..).1, (join h d xs ys).1, (join h d xs ys).2, same, ok.1, ok.2, extra]
    rfl
  · rw [(join ..).2, (join h d xs ys).2, same, (join h d xs zs).2]
  · unfold commits at zero ⊢
    simp [zero]

-- An old block, an interrupted attempt, its committed retry and a duplicate.
section
private def sample : List (Seen Nat) :=
  [⟨0,10,true,true⟩, ⟨1,20,false,false⟩, ⟨1,20,false,true⟩, ⟨1,20,true,true⟩]

#guard valid [10,20] 1 sample
#guard commits shard sample == [20]
#guard commits (engine false fun _ => true) sample == [20]
#guard !valid [10,20] 1 [⟨0,20,true,true⟩]
#guard !valid [10,20] 0 [⟨1,20,false,true⟩]
#guard !valid [10,20] 1 [⟨0,10,false,true⟩]
end
end Recovery.Rescan
#print axioms Recovery.Rescan.ordinary
#print axioms Recovery.Rescan.project
#print axioms Recovery.Rescan.committedPrefix
#print axioms Recovery.Rescan.count
#print axioms Recovery.Rescan.distinct
#print axioms Recovery.Rescan.charges
#print axioms Recovery.Rescan.ledger
#print axioms Recovery.Rescan.equivalent
#print axioms Recovery.Rescan.join
#print axioms Recovery.Rescan.inert
#print axioms Recovery.Rescan.interrupt

namespace Recovery.Applied
open Rescan

-- The applied bit is bit 10 of the high 32-bit flags field. On disk
-- it is bit 2 of the byte at offset 5 in the little-endian first word.
-- stripState may clear the separate flag for a state still being saved.
abbrev Word := BitVec 64

def flag (w : Word) := ((w >>> 32) &&& 0x400) == 0x400

def marked (w : Word) : Word := w ||| (0x400 <<< 32)

def encode (w : Word) (stripState : Bool) : Word :=
  let low := w &&& 0x0FFFFFFFFFFFFFFF
  if stripState then low &&& ~~~((0x10 : Word) <<< 32) else low

def decode (w : Word) : Word := w ||| (0x20000 <<< 32)

def byte5 (w : Word) : BitVec 8 := (w >>> 40).truncate 8

theorem unpack (w : Word) : flag w = w.getLsbD 42 := by
  change ((w >>> 32) &&& BitVec.twoPow 64 10 == BitVec.twoPow 64 10) = _
  rw [BitVec.and_twoPow, BitVec.getLsbD_ushiftRight]
  change ((if w.getLsbD 42 then BitVec.twoPow 64 10 else 0) == _) = _
  cases w.getLsbD 42 <;> decide

theorem preserved (w : Word) (stripState : Bool) :
    flag (decode (encode w stripState)) = flag w := by
  rw [unpack, unpack]
  cases stripState <;> simp [decode, encode]

theorem setBit (w : Word) (stripState : Bool) :
    flag (decode (encode (marked w) stripState)) = true := by
  rw [preserved, unpack]
  simp [marked]

theorem byteTest (w : Word) : flag (decode w) = ((byte5 w &&& 4) == 4) := by
  change _ = ((byte5 w &&& BitVec.twoPow 8 2) == BitVec.twoPow 8 2)
  rw [BitVec.and_twoPow, unpack]
  simp [decode, byte5]
  cases w[42] <;> decide

theorem reapply (w : Word) : marked (marked w) = marked w := by
  simp [marked, BitVec.or_assoc]

abbrev Disk := Nat → Word

def contains (s : Disk) (p : Nat) := flag (decode (s p))

def exactAt (s : Disk) (d : Nat) := ∀ p, contains s p = decide (p < d)

-- An applied snapshot is either visible after recovery or absent.
-- Other writes may change metadata, but preserve the application bit.
def commit (s : Disk) (p : Nat) (visible strip : Bool) : Disk :=
  fun k => if visible && k == p then encode (marked (s p)) strip else s k

theorem update (s : Disk) (p k : Nat) (visible strip : Bool) :
    contains (commit s p visible strip) k = (contains s k || (visible && k == p)) := by
  unfold contains commit
  cases visible && k == p <;> simp [setBit]

theorem grows {s : Disk} {d p : Nat} (start : exactAt s d) (allowed : p ≤ d)
    (visible strip : Bool) :
    exactAt (commit s p visible strip) (if visible && p == d then d + 1 else d) := by
  intro k
  rw [update, start k]
  cases visible <;> simp
  by_cases e : p = d <;> simp [e] <;> grind

theorem blank (s : Disk) (clean : ∀ k, (byte5 (s k) &&& 4) = 0) : exactAt s 0 := by
  intro k
  rw [contains, byteTest, clean]
  simp

theorem inertWrite (s : Disk) (strip : Nat → Bool) (k : Nat) :
    contains (fun j => encode (decode (s j)) (strip j)) k = contains s k := by
  unfold contains
  exact preserved _ _

-- A queued snapshot alone gives no cold evidence before the barrier.
theorem pending : flag (marked 0) = true ∧
    contains (commit (fun _ => 0) 0 false false) 0 = false := by decide

theorem visibleIff {s : Disk} {d : Nat} (start : exactAt s d)
    (visible strip : Bool) :
    contains (commit s d visible strip) d = true ↔ visible = true := by
  simp [update, start d]

theorem snapshot {s : Disk} {d p : Nat} (start : exactAt s d) (le : p ≤ d)
    (visible strip : Bool) (rest : Nat → Bool) :
    exactAt (fun k => encode (decode ((commit s p visible strip) k)) (rest k))
      (if visible && p == d then d + 1 else d) := by
  intro k
  rw [inertWrite]
  exact grows start le visible strip k

variable {α : Type}

-- Rescan checks the position and item against one immutable history.
theorem advanceAt {h : List α} {d : Nat} {x : Seen α}
    (id : h[x.pos]? = some x.item) :
    advance h.length d (event x) = if x.durable && x.pos == d then d + 1 else d := by
  have lt := (List.getElem?_eq_some_iff.mp id).choose
  unfold advance event
  simp
  cases bit : x.durable <;> simp <;> grind

-- A Disk represents the application bits for the verified chain.
-- The relation exposes the final snapshot. For each serial observation
-- we require the cold bit to match its loaded handle, and the next
-- snapshot to agree at every application bit with the visible write.
-- Other metadata can change. No request or reply implies durability.
inductive Trace (h : List α) : Nat → Disk → List (Seen α) → Disk → Prop
  | done (d s) : Trace h d s [] s
  | step {d s x xs out} (id : h[x.pos]? = some x.item) (le : x.pos ≤ d)
      (read : x.applied = contains s x.pos)
      (strip : Bool) (next : Disk)
      (same : ∀ p, contains next p = contains (commit s x.pos x.durable strip) p)
      (rest : Trace h (advance h.length d (event x)) next xs out) :
      Trace h d s (x::xs) out

variable [DecidableEq α] {h : List α} {d : Nat} {s out : Disk} {xs : List (Seen α)}

theorem accept (start : exactAt s d) (tr : Trace h d s xs out) :
    valid h d xs ∧ exactAt out (last h d xs) := by
  induction tr with
  | done => exact ⟨rfl, start⟩
  | @step d s x xs out id le read strip next same rest ih =>
    have ok : exactAt next (advance h.length d (event x)) := by
      rw [advanceAt id]
      intro k
      rw [same]
      exact grows start le x.durable strip k
    obtain ⟨tail, final⟩ := ih ok
    refine ⟨?_, final⟩
    simp only [valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨id, le⟩, read.trans (start x.pos)⟩, tail⟩

theorem recover (start : exactAt s d) (tr : Trace h d s xs out) :
    h.take d ++ commits shard xs = h.take (last h d xs) :=
  committedPrefix (accept start tr).1

theorem fold (start : exactAt s d) (tr : Trace h d s xs out)
    (apply : β → α → β) (init : β) :
    (commits shard xs).foldl apply (observe h apply init d) =
      observe h apply init (last h d xs) :=
  ledger apply init (accept start tr).1

-- The converse constructs one abstract sequence of snapshots.
-- It does not identify the actual final database of any implementation.
theorem modelIff (start : exactAt s d) :
    (∃ final, Trace h d s xs final) ↔ valid h d xs := by
  refine ⟨fun ⟨_, tr⟩ => (accept start tr).1, ?_⟩
  induction xs generalizing d s with
  | nil => exact fun _ => ⟨s, .done d s⟩
  | cons x xs ih =>
    intro ok
    simp only [valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨id, le⟩, read⟩, rest⟩ := ok
    have next : exactAt (commit s x.pos x.durable false) (advance h.length d (event x)) := by
      rw [advanceAt id]
      exact grows start le x.durable false
    obtain ⟨final, tail⟩ := ih next rest
    exact ⟨final, .step id le (read.trans (start x.pos).symm) false
      (commit s x.pos x.durable false) (fun _ => rfl) tail⟩

-- Pin the physical layout separately from the abstract trace proofs.
#guard marked 0 == 0x0000040000000000
#guard byte5 (marked 0) == 4
#guard encode 0xF000041000000003 true == 0x0000040000000003
#guard encode 0xF000041000000003 false == 0x0000041000000003
#guard decode 3 == 0x0002000000000003
#guard !flag (decode 0x0000001000000000)

end Recovery.Applied
#print axioms Recovery.Applied.unpack
#print axioms Recovery.Applied.preserved
#print axioms Recovery.Applied.setBit
#print axioms Recovery.Applied.byteTest
#print axioms Recovery.Applied.reapply
#print axioms Recovery.Applied.update
#print axioms Recovery.Applied.grows
#print axioms Recovery.Applied.blank
#print axioms Recovery.Applied.inertWrite
#print axioms Recovery.Applied.pending
#print axioms Recovery.Applied.visibleIff
#print axioms Recovery.Applied.snapshot
#print axioms Recovery.Applied.advanceAt
#print axioms Recovery.Applied.accept
#print axioms Recovery.Applied.recover
#print axioms Recovery.Applied.fold
#print axioms Recovery.Applied.modelIff

open Recovery.Applied
namespace Recovery.Ready

def state (w : Word) := w.getLsbD 36
def saved (w : Word) := w.getLsbD 48
def cold (w : Word) := decode (encode w (state w && !saved w))
def readable (w : Word) (table : Bool) := saved w && table

theorem keep (w : Word) : saved (cold w) = saved w := by
  unfold saved cold encode decode
  split <;> simp

theorem dropUnsaved (w : Word) :
    state (cold w) = (state w && saved w) := by
  unfold cold encode decode
  by_cases c : state w && !saved w
  · rw [ite_eq_left c]
    simp [state]
    simp at c
    simp [c]
  · rw [ite_eq_right c]
    simp [state]
    simp at c
    grind [state]

theorem markStable (w : Word) : flag (cold w) = flag w := Applied.preserved _ _

theorem needSaved (w : Word) (table : Bool) :
    readable (cold w) table = true ↔ saved w ∧ table := by
  simp [readable,keep]

theorem available (w : Word) (table : Bool) (written : saved w → table)
    (installed : saved w → state w) :
    readable (cold w) table = state (cold w) := by
  rw [dropUnsaved]
  simp [readable,keep]
  cases c : saved w
  · simp
  · simp [written c,installed c]

theorem joint (w : Word) (table : Bool) (written : saved w → table)
    (installed : saved w → state w) :
    (flag (cold w) ∧ state (cold w) ∧ readable (cold w) table) ↔
      (flag w ∧ saved w) := by
  rw [available w table written installed,dropUnsaved,markStable]
  simp
  grind

theorem preApplied :
    let w := cold 0x0003011500000000
    state w ∧ saved w ∧ readable w true ∧ flag w = false := by decide

theorem noTable : readable (cold 0x0003251500000000) false = false := by decide

theorem unsaved :
    let w := cold 0x0000041000000000
    flag w ∧ saved w = false ∧ state w = false := by decide

def complete (s : Disk) (table : Nat → Bool) (p : Nat) :=
  let w := cold (s p)
  flag w && state w && readable w (table p)

def effective (s : Disk) (table : Nat → Bool) (d : Nat) :=
  ∀ p, complete s table p = decide (p < d)

def persisted (s : Disk) (table : Nat → Bool) (d : Nat) :=
  ∀ p, p < d → state (s p) ∧ saved (s p) ∧ table p

theorem coldFlag (s : Disk) (p : Nat) : flag (cold (s p)) = contains s p := by
  rw [markStable,contains,unpack,unpack]
  simp [decode]

theorem exact {s : Disk} {d : Nat} (bits : exactAt s d) (table : Nat → Bool) :
    effective s table d ↔ persisted s table d := by
  constructor
  · intro h p lt
    have ok := h p
    simp [complete,dropUnsaved,readable,keep,coldFlag,bits p,lt] at ok
    exact ⟨ok.1.1,ok.1.2,ok.2.2⟩
  · intro h p
    by_cases lt : p < d
    · obtain ⟨a,b,c⟩ := h p lt
      simp [complete,dropUnsaved,readable,keep,coldFlag,bits p,lt,a,b,c]
    · simp [complete,coldFlag,bits p,lt]

theorem afterRestart {α : Type} [DecidableEq α] {h : List α} {d : Nat}
    {s out : Disk} {xs : List (Recovery.Rescan.Seen α)}
    (start : exactAt s d) (tr : Trace h d s xs out) (table : Nat → Bool) :
    effective out table (Recovery.Rescan.last h d xs) ↔
      persisted out table (Recovery.Rescan.last h d xs) :=
  exact (accept start tr).2 table

theorem ordinary (x : Recovery.Rescan.Seen α) (w : Word)
    (pre : x.applied = false) (ready : state (cold w)) :
    Recovery.Rescan.engine true (fun _ => state (cold w)) x = false ∧
    Recovery.Rescan.engine false (fun _ => state (cold w)) x = true := by
  simp [Recovery.Rescan.engine,pre,ready]

end Recovery.Ready
#print axioms Recovery.Ready.keep
#print axioms Recovery.Ready.dropUnsaved
#print axioms Recovery.Ready.markStable
#print axioms Recovery.Ready.needSaved
#print axioms Recovery.Ready.available
#print axioms Recovery.Ready.joint
#print axioms Recovery.Ready.preApplied
#print axioms Recovery.Ready.noTable
#print axioms Recovery.Ready.unsaved
#print axioms Recovery.Ready.coldFlag
#print axioms Recovery.Ready.exact
#print axioms Recovery.Ready.afterRestart
#print axioms Recovery.Ready.ordinary

namespace Recovery.Retain
open Recovery.Applied Recovery.Ready

abbrev Test := Nat → Bool
def allowed (eligible : Test) : List Nat → List Nat
  | [] => []
  | p :: ps => if eligible p then p :: allowed eligible ps else []

theorem stop (e : Test) (xs ys : List Nat) (k : Nat) (h : e k = false) :
    allowed e (xs ++ k :: ys) = allowed e xs := by
  induction xs with
  | nil => simp [allowed,h]
  | cons p ps ih => simp [allowed,ih]

theorem approved {e : Test} {xs : List Nat} {p : Nat} (h : p ∈ allowed e xs) :
    e p = true := by
  induction xs with
  | nil => simp [allowed] at h
  | cons x xs ih =>
    by_cases b : e x
    · simp [allowed,b] at h
      rcases h with rfl | h
      · exact b
      · exact ih h
    · simp [allowed,b] at h

structure Cycle where
  synced : Bool
  order : List Nat
  eligible : Test
  selected : Test
  rechecked : Test

def remove (c : Cycle) (p : Nat) :=
  c.synced && decide (p ∈ allowed c.eligible c.order) && c.selected p && c.rechecked p

def collect (c : Cycle) (t : Test) (p : Nat) := t p && !remove c p

theorem refused (c : Cycle) (t : Test) (h : c.synced = false) : collect c t = t := by
  funext p
  simp [collect,remove,h]

theorem preservedEntry (c : Cycle) (t : Test) (p : Nat)
    (h : c.eligible p = false ∨ c.selected p = false ∨ c.rechecked p = false) :
    collect c t p = t p := by
  rcases h with a | a | a
  · have m : p ∉ allowed c.eligible c.order := fun h => absurd (approved h) (by simp [a])
    simp [collect,remove,m]
  · simp [collect,remove,a]
  · simp [collect,remove,a]

def serves (s : Disk) (d : Nat) (need t : Test) :=
  ∀ p, need p → Ready.complete s t p = decide (p < d)

theorem required {s : Disk} {d : Nat} (bits : exactAt s d) (need t : Test) :
    serves s d need t ↔ ∀ p, need p → p < d → state (s p) ∧ saved (s p) ∧ t p := by
  simp only [serves,Ready.complete,dropUnsaved,readable,keep,coldFlag]
  constructor
  · intro h p n lt
    have ok := h p n
    simp [bits p,lt] at ok
    exact ⟨ok.1.1,ok.1.2,ok.2.2⟩
  · intro h p n
    by_cases lt : p < d
    · obtain ⟨a,b,c⟩ := h p n lt
      simp [bits p,lt,a,b,c]
    · simp [bits p,lt]

theorem unchanged {s : Disk} {d : Nat} {need t : Test} (bits : exactAt s d)
    (old : serves s d need t) (c : Cycle) :
    serves s d need (collect c t) ↔ ∀ p, need p → p < d → remove c p = false := by
  rw [required bits] at old ⊢
  constructor
  · intro h p n lt
    have z := (h p n lt).2.2
    simp [collect] at z
    exact z.2
  · intro h p n lt
    obtain ⟨a,b,q⟩ := old p n lt
    exact ⟨a,b,by simp [collect,q,h p n lt]⟩

theorem repeated {s : Disk} {d : Nat} {need t : Test} (bits : exactAt s d)
    (old : serves s d need t) (cs : List Cycle)
    (hold : ∀ c ∈ cs, ∀ p, need p → p < d → remove c p = false) :
    serves s d need (cs.foldl (fun table c => collect c table) t) := by
  induction cs generalizing t with
  | nil => exact old
  | cons c cs ih =>
    simp only [List.foldl_cons]
    exact ih ((unchanged bits old c).mpr (hold c (by simp))) (fun x h => hold x (by simp [h]))

-- A fixed read set is sufficient. Unneeded positions can already be absent.
theorem retainedIff {s : Disk} {d : Nat} {need t : Test} (bits : exactAt s d)
    (cs : List Cycle) :
    serves s d need (cs.foldl (fun table c => collect c table) t) ↔
      serves s d need t ∧ ∀ c ∈ cs, ∀ p, need p → p < d → remove c p = false := by
  induction cs generalizing t with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons,ih]
    constructor
    · rintro ⟨now,later⟩
      have old : serves s d need t := by
        rw [required bits] at now ⊢
        intro p n lt
        obtain ⟨a,b,q⟩ := now p n lt
        exact ⟨a,b,(Bool.and_eq_true _ _ |>.mp q).1⟩
      refine ⟨old,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact (unchanged bits old x).mp now
      · exact later x h
    · rintro ⟨old,hold⟩
      exact ⟨(unchanged bits old c).mpr (hold c (by simp)),fun x h => hold x (by simp [h])⟩

theorem restart {α : Type} [DecidableEq α] {h : List α} {d : Nat}
    {s out : Disk} {xs : List (Recovery.Rescan.Seen α)}
    (start : exactAt s d) (tr : Trace h d s xs out) (need t : Test)
    (base : persisted out t (Recovery.Rescan.last h d xs)) (cs : List Cycle)
    (hold : ∀ c ∈ cs, ∀ p, need p → p < Recovery.Rescan.last h d xs → remove c p = false) :
    serves out (Recovery.Rescan.last h d xs) need (cs.foldl (fun table c => collect c table) t) :=
  repeated (accept start tr).2 (fun p _ => (afterRestart start tr t).mpr base p) cs hold

end Recovery.Retain
#print axioms Recovery.Retain.stop
#print axioms Recovery.Retain.approved
#print axioms Recovery.Retain.refused
#print axioms Recovery.Retain.preservedEntry
#print axioms Recovery.Retain.required
#print axioms Recovery.Retain.unchanged
#print axioms Recovery.Retain.repeated
#print axioms Recovery.Retain.retainedIff
#print axioms Recovery.Retain.restart

namespace Recovery.Floor
open Recovery.Ready Recovery.Retain Recovery.Applied

-- A workchain lookup gives the matched top height or none when absent.
-- Heights, storage order and logical history positions need not coincide.
structure View where
  limit : Nat → Option Nat
  height : Nat → Nat

def eligible (v : View) (p : Nat) :=
  match v.limit p with
  | none => false
  | some n => decide (v.height p < n)

theorem keeps (v : View) (p : Nat) :
    eligible v p = false ↔ ∀ n, v.limit p = some n → n ≤ v.height p := by
  unfold eligible
  cases v.limit p <;> simp

def covered (v : View) (need : Test) :=
  ∀ p, need p → ∀ n, v.limit p = some n → n ≤ v.height p

theorem respects (c : Cycle) (v : View) (need : Test)
    (bind : c.eligible = eligible v) (safe : covered v need)
    (p : Nat) (n : need p) : remove c p = false := by
  have e : c.eligible p = false := bind ▸ (keeps v p).mpr (safe p n)
  have kept := preservedEntry c (fun _ => true) p (.inl e)
  simpa [collect] using kept

theorem reads {α : Type} [DecidableEq α] {h : List α} {d : Nat}
    {s out : Disk} {xs : List (Recovery.Rescan.Seen α)}
    (start : exactAt s d) (tr : Trace h d s xs out) (need t : Test)
    (base : persisted out t (Recovery.Rescan.last h d xs)) (cs : List Cycle)
    (scope : ∀ c ∈ cs, ∃ v : View, c.eligible = eligible v ∧ covered v need) :
    serves out (Recovery.Rescan.last h d xs) need (cs.foldl (fun table c => collect c table) t) := by
  apply restart start tr need t base cs
  intro c hc p hn _
  obtain ⟨v,b,safe⟩ := scope c hc
  exact respects c v need b safe p hn

structure Front where
  rotation : Nat
  minRef : Nat
  head : Nat
  key : Nat
  client : Nat
  keeper : Nat

-- The time comparison is a supplied Boolean. The model does not round f64.
def advance (a : Front) (f : Nat) (expired : Bool) :=
  decide (f + 1024 < 2^32 ∧ 0 < a.head ∧ f < a.rotation ∧ f < a.minRef ∧
    f + 1024 < a.head ∧ f < a.key ∧ f < a.client ∧ f < a.keeper) && expired

theorem shortHead (a : Front) (f : Nat) (expired : Bool) (h : a.head ≤ f + 1024) :
    advance a f expired = false := by
  simp [advance,Nat.not_lt.mpr h]

theorem margin (a : Front) (f : Nat) (expired : Bool) (h : advance a f expired) :
    f + 1 ≤ a.rotation ∧ f + 1 ≤ a.minRef ∧ f + 1 + 1024 ≤ a.head ∧
    f + 1 ≤ a.key ∧ f + 1 ≤ a.client ∧ f + 1 ≤ a.keeper ∧ expired := by
  simp [advance] at h
  refine ⟨?_,?_,?_,?_,?_,?_,h.2⟩ <;> omega

theorem advanceKeeps (a : Front) (f : Nat) (expired : Bool)
    (h : advance a f expired) (height : Nat) (need : a.head ≤ height + 1024) :
    ¬ height < f + 1 := by
  have := margin a f expired h
  omega

-- Only positions below the exact applied prefix need protection.
theorem coveredReads {s : Disk} {d : Nat} {need t : Test} (bits : exactAt s d)
    (cs : List Cycle)
    (scope : ∀ c ∈ cs, ∃ v : View, c.eligible = eligible v ∧
      covered v (fun p => need p && decide (p < d))) :
    serves s d need (cs.foldl (fun table c => collect c table) t) ↔ serves s d need t := by
  rw [retainedIff bits]
  refine ⟨And.left,fun old => ⟨old,?_⟩⟩
  intro c hc p hn lt
  obtain ⟨v,b,safe⟩ := scope c hc
  exact respects c v _ b safe p (by simp [hn,lt])

#guard !advance ⟨2,2,1025,2,2,2⟩ 1 true
#guard advance ⟨2,2,1026,2,2,2⟩ 1 true
#guard !advance ⟨2,2,1026,2,2,2⟩ 1 false
#guard !eligible ⟨fun _ => some 5,fun _ => 5⟩ 0
#guard !eligible ⟨fun _ => none,fun _ => 0⟩ 0

end Recovery.Floor
#print axioms Recovery.Floor.keeps
#print axioms Recovery.Floor.respects
#print axioms Recovery.Floor.reads
#print axioms Recovery.Floor.shortHead
#print axioms Recovery.Floor.margin
#print axioms Recovery.Floor.advanceKeeps
#print axioms Recovery.Floor.coveredReads
