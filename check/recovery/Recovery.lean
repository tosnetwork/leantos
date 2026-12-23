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
