import Recovery
namespace Recovery.ArchiveQueue
open Archive

structure Checkpoint where
  pos : Archive.State
  box : Outbox

inductive Op where
  | advance (a : Archive.Attempt)
  | ack (pos id : Nat) (durable : Bool)

def attempts (xs : List Op) : List Archive.Attempt := xs.filterMap fun
  | .advance a => some a
  | .ack .. => none

variable {α : Type} (chain : List α) (out : α → List Nat)

def runOne (s : Checkpoint) : Op → Checkpoint
  | .advance a =>
    let batch := chain[Archive.receipt chain.length s.pos a]?.toList.flatMap out
    ⟨Archive.step chain.length s.pos a, update s.box (.enqueue batch)⟩
  | .ack p m b => ⟨s.pos,update s.box (.ack p m b)⟩

def runAll (s : Checkpoint) (xs : List Op) := xs.foldl (runOne chain out) s

def valid (s : Checkpoint) :=
  Archive.valid chain.length s.pos ∧ s.box.valid ∧
  s.box.published = (chain.take s.pos.shard).flatMap out

theorem safeOne {s : Checkpoint} (h : valid chain out s) (a : Op) :
    valid chain out (runOne chain out s a) := by
  obtain ⟨hs,hb,hp⟩ := h
  cases a with
  | advance a =>
    refine ⟨(Archive.safe hs a).1, preserved _ hb (.enqueue _),?_⟩
    simp only [runOne,update,hp,←List.flatMap_append,Archive.follow]
  | ack p m b =>
    refine ⟨hs,preserved _ hb (.ack p m b),?_⟩
    simp only [runOne,update]
    split <;> exact hp

theorem invariant {s : Checkpoint} (h : valid chain out s) (xs : List Op) :
    let f := runAll chain out s xs
    valid chain out f ∧
    f.pos = Archive.finish chain.length s.pos (attempts xs) ∧
    ∃ fresh, f.box.claimed = s.box.claimed ++ fresh := by
  induction xs generalizing s with
  | nil => exact ⟨h,rfl,[],by simp [runAll]⟩
  | cons a xs ih =>
    obtain ⟨ok,pos,l,eq⟩ := ih (safeOne chain out h a)
    refine ⟨ok,?_,?_⟩
    · cases a <;> exact pos
    · have add : ∃ ns, (runOne chain out s a).box.claimed = s.box.claimed ++ ns := by
        cases a with
        | advance _ => exact ⟨[],by simp [runOne,update]⟩
        | ack p m b =>
          simp only [runOne,update]
          split
          · exact ⟨[],by simp⟩
          · exact ⟨[m],rfl⟩
      obtain ⟨ns,he⟩ := add
      exact ⟨ns ++ l,by rw [he,List.append_assoc] at eq; exact eq⟩

theorem partition {s : Checkpoint} (h : valid chain out s) (xs : List Op) :
    let f := runAll chain out s xs
    ∃ delivered, f.box.claimed = s.box.claimed ++ delivered ∧
      delivered ++ f.box.pending = s.box.pending ++ (Archive.applied chain s.pos (attempts xs)).flatMap out ∧
      f.box.claimed ++ f.box.pending ++ ((chain.take f.pos.master).drop f.pos.shard).flatMap out =
        (chain.take f.pos.master).flatMap out := by
  obtain ⟨ok,pos,l,eq⟩ := invariant chain out h xs
  refine ⟨l,eq,?_,?_⟩
  · apply List.append_cancel_left (as := s.box.claimed)
    rw [←List.append_assoc,←eq,ok.2.1,ok.2.2,pos,←List.append_assoc,h.2.1,h.2.2,
      ←List.flatMap_append,Archive.resumed chain h.1]
  ·
    rw [ok.2.1,ok.2.2,pos,←List.flatMap_append,←Archive.resumed chain h.1,Archive.pending chain h.1]

theorem splitRun (s : Checkpoint) (xs ys : List Op) :
    runAll chain out s (xs ++ ys) = runAll chain out (runAll chain out s xs) ys :=
  List.foldl_append

def old (s : Checkpoint) : Op → Prop
  | .advance a => a.event.pos < if a.client then s.pos.shard else s.pos.master
  | .ack p _ _ => p < s.box.claimed.length

theorem oldOne (s : Checkpoint) (a : Op) (h : old s a) :
    runOne chain out s a = s := by
  cases a with
  | advance a =>
    have still : Archive.step chain.length s.pos a = s.pos := by
      unfold Archive.step
      simp only [old] at h
      split <;> rename_i b <;> simp [b] at h <;> simp [Recovery.stale h]
    simp [runOne,Archive.receiptIff,still,update]
  | ack p m b => simp [runOne,staleAck s.box (show p < s.box.claimed.length from h)]

theorem oldBatch (s : Checkpoint) (repeatOps : List Op) (h : ∀ a ∈ repeatOps, old s a) :
    runAll chain out s repeatOps = s := by
  induction repeatOps with
  | nil => rfl
  | cons a xs ih =>
    change runAll chain out (runOne chain out s a) xs = _
    rw [oldOne chain out s a (h a (by simp))]
    exact ih fun b hb => h b (by simp [hb])

theorem crashReplay {s : Checkpoint} (h : valid chain out s) (pre duplicates post : List Op)
    (past : ∀ a ∈ duplicates, old (runAll chain out s pre) a)
    {β γ : Type} (txs : α → List γ) (unique : (chain.flatMap txs).Nodup)
    (apply : β → α → β) (init : β) (charge : α → Nat) :
    let xs := pre ++ duplicates ++ post
    let f := runAll chain out s xs
    let committed := Archive.applied chain s.pos (attempts xs)
    f = runAll chain out s (pre ++ post) ∧
    valid chain out f ∧
    committed = Archive.applied chain s.pos (attempts (pre ++ post)) ∧
    committed.foldl apply (observe chain apply init s.pos.shard) =
      observe chain apply init f.pos.shard ∧
    ((chain.take s.pos.shard).map charge).sum + (committed.map charge).sum =
      ((chain.take f.pos.shard).map charge).sum ∧
    ((chain.take s.pos.shard ++ committed).flatMap txs).Nodup ∧
    ∀ t ∈ (chain.take s.pos.shard ++ committed).flatMap txs,
      t ∉ (chain.drop f.pos.shard).flatMap txs := by
  let xs := pre ++ duplicates ++ post
  have same : runAll chain out s xs = runAll chain out s (pre ++ post) := by
    unfold xs
    rw [splitRun,splitRun,oldBatch chain out _ duplicates past,splitRun]
  have p (ys : List Op) : chain.take s.pos.shard ++ Archive.applied chain s.pos (attempts ys) =
        chain.take (runAll chain out s ys).pos.shard := by
    rw [(invariant chain out h ys).2.1,Archive.resumed chain h.1]
  refine ⟨same,(invariant chain out h xs).1,?_,?_,?_,?_⟩
  · apply List.append_cancel_left (as := chain.take s.pos.shard)
    rw [p,p,same]
  · unfold observe
    rw [←List.foldl_append,p]
  · rw [←List.sum_append,←List.map_append,p]
  · rw [(invariant chain out h xs).2.1]
    exact Archive.noDoubleApply chain txs h.1 (attempts xs) unique

def demo : List (List Nat) := [[9,9],[],[7]]
def start : Checkpoint := ⟨⟨2,1⟩,⟨[9,9],[9]⟩⟩
def shard (n : Nat) (b : Bool) : Op := .advance ⟨true,⟨n,true,b⟩⟩
def master (n : Nat) : Op := .advance ⟨false,⟨n,true,true⟩⟩

theorem witness :
    let f := runAll demo id start [shard 1 false, .ack 1 9 false, shard 1 true,
      shard 2 true, master 2, .ack 1 9 true, .ack 1 9 true, shard 2 true,
      shard 2 true, .ack 2 7 false]
    f.pos.master = 3 ∧ f.pos.shard = 3 ∧ f.box.claimed = [9,9] ∧ f.box.pending = [7] := by
  decide

-- A failed future attempt can become eligible after a master checkpoint.
theorem nonStale :
    let batch := [shard 1 true,shard 2 true,master 2]
    (runAll demo id start batch).pos.shard = 2 ∧
    (runAll demo id start (batch ++ batch)).pos.shard = 3 := by decide

#print axioms safeOne
#print axioms invariant
#print axioms partition
#print axioms splitRun
#print axioms oldOne
#print axioms oldBatch
#print axioms crashReplay
#print axioms witness
#print axioms nonStale
end Recovery.ArchiveQueue
