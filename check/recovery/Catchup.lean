import ArchiveQueue
namespace Recovery.Catchup
open ArchiveQueue
variable {α : Type} (c : List α) (out : α → List Nat)

def rank (s : Checkpoint) := s.pos.master + s.pos.shard + s.box.claimed.length
def goal := c.length + c.length + (c.flatMap out).length
def closed : Checkpoint := ⟨⟨c.length,c.length⟩,⟨c.flatMap out,c.flatMap out⟩⟩

theorem bounds {s : Checkpoint} (v : valid c out s) :
    s.box.claimed.length ≤ (c.flatMap out).length := by
  refine Nat.le_trans (bounded v.2.1) ?_
  rw [v.2.2]
  have e := congrArg (fun l => (l.flatMap out).length) (List.take_append_drop s.pos.shard c)
  simp only [List.flatMap_append,List.length_append] at e
  omega

theorem ceiling {s : Checkpoint} (v : valid c out s) : rank s ≤ goal c out := by
  obtain ⟨a,b⟩ := v.1
  have := bounds c out v
  unfold rank goal
  omega

theorem terminal {s : Checkpoint} (v : valid c out s) (h : goal c out ≤ rank s) :
    s = closed c out := by
  obtain ⟨a,b⟩ := v.1
  have d := bounds c out v
  unfold goal rank at h
  have m : s.pos.master = c.length := by omega
  have z : s.pos.shard = c.length := by omega
  have p : s.box.published = c.flatMap out := by rw [v.2.2,z,List.take_length]
  have l : s.box.claimed.length = s.box.published.length := by rw [p];omega
  have e := v.2.1
  rw [Outbox.valid,Outbox.pending,l,List.drop_length,List.append_nil] at e
  rcases s with ⟨⟨_,_⟩,⟨_,_⟩⟩
  simp only at m z p e
  simp [closed,m,z,p,e]

theorem growth {s : Checkpoint} (v : valid c out s) (xs : List Op) :
    rank s ≤ rank (runAll c out s xs) := by
  obtain ⟨_,pos,tail,e⟩ := invariant c out v xs
  obtain ⟨_,a,b⟩ := Archive.progress v.1 (attempts xs)
  unfold rank
  rw [pos,e,List.length_append]
  omega

theorem rigid {s : Checkpoint} (v : valid c out s) (xs : List Op)
    (h : rank (runAll c out s xs) ≤ rank s) : runAll c out s xs = s := by
  obtain ⟨vf,pos,tail,e⟩ := invariant c out v xs
  obtain ⟨_,a,b⟩ := Archive.progress v.1 (attempts xs)
  rw [←pos] at a b
  unfold rank at h
  rw [e,List.length_append] at h
  have m : (runAll c out s xs).pos.master = s.pos.master := by omega
  have z : (runAll c out s xs).pos.shard = s.pos.shard := by omega
  have p := vf.2.2
  rw [z,←v.2.2] at p
  have nil : tail = [] := List.length_eq_zero_iff.mp (by omega)
  rw [nil,List.append_nil] at e
  generalize runAll c out s xs = f at m z p e ⊢
  rcases f with ⟨⟨_,_⟩,⟨_,_⟩⟩
  simp only at m z p e
  simp [m,z,p,e]

theorem stalled {s : Checkpoint} (v : valid c out s) (xs : List Op)
    (h : rank (runAll c out s xs) ≤ rank s) :
    ∀ a ∈ xs, runOne c out s a = s := by
  intro a ha
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem ha
  rw [splitRun] at h
  have l := growth c out (invariant c out v pre).1 (a::post)
  rw [rigid c out v pre (Nat.le_trans l h)] at h
  change rank (runAll c out (runOne c out s a) post) ≤ rank s at h
  exact rigid c out v [a] (Nat.le_trans (growth c out (safeOne c out v a) post) h)


-- A batch needs only the frontier that was available at its start.
def serves (s : Checkpoint) (xs : List Op) :=
  (s.pos.master < c.length → master s.pos.master ∈ xs) ∧
  (s.pos.master = c.length → s.pos.shard < c.length → shard s.pos.shard true ∈ xs) ∧
  (s.pos.shard = c.length → ∀ m, (c.flatMap out)[s.box.claimed.length]? = some m →
    Op.ack s.box.claimed.length m true ∈ xs)

theorem gain {s : Checkpoint} (v : valid c out s) (xs : List Op)
    (ready : serves c out s xs) (behind : rank s < goal c out) :
    rank s < rank (runAll c out s xs) := by
  apply Nat.lt_of_not_ge
  intro h
  have stuck := stalled c out v xs h
  obtain ⟨a,b⟩ := v.1
  by_cases m : s.pos.master < c.length
  · have eq := congrArg (fun q => q.pos.master) (stuck _ (ready.1 m))
    simp [runOne,master,Archive.step,advance,m] at eq
  have em : s.pos.master = c.length := by omega
  by_cases z : s.pos.shard < c.length
  · have eq := congrArg (fun q => q.pos.shard) (stuck _ (ready.2.1 em z))
    simp [runOne,shard,Archive.step,advance,em,z] at eq
  have ez : s.pos.shard = c.length := by omega
  have l : s.box.claimed.length < (c.flatMap out).length := by
    unfold goal rank at behind
    omega
  have atHead := List.getElem?_eq_getElem l
  have eq := congrArg (fun q => q.box.claimed.length) (stuck _ (ready.2.2 ez _ atHead))
  simp only [runOne,ackStep] at eq
  exact (claim ..).mpr ⟨rfl,by rw [v.2.2,ez,List.take_length];exact atHead,rfl⟩ eq

def rounds (s : Checkpoint) : List (List Op) → Prop
  | [] => True
  | x::xs => serves c out s x ∧ rounds (runAll c out s x) xs

theorem finish {s : Checkpoint} (v : valid c out s) (batches : List (List Op))
    (fair : rounds c out s batches) (count : goal c out ≤ rank s + batches.length) :
    runAll c out s batches.flatten = closed c out := by
  induction batches generalizing s with
  | nil => exact terminal c out (s:=s) v (by simpa using count)
  | cons x xs ih =>
    rw [List.flatten_cons,splitRun]
    have next := (invariant c out v x).1
    apply ih next fair.2
    simp only [List.length_cons] at count
    by_cases h : rank s < goal c out
    · have := gain c out v x fair.1 h
      omega
    have := growth c out v x
    omega


def covers (xs : List Op) :=
  (∀ i < c.length, master i ∈ xs ∧ shard i true ∈ xs) ∧
  ∀ i m, (c.flatMap out)[i]? = some m → Op.ack i m true ∈ xs

theorem fair (s : Checkpoint) (batches : List (List Op)) (h : ∀ xs ∈ batches, covers c out xs) :
    rounds c out s batches := by
  induction batches generalizing s with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,b⟩ := h x (by simp)
    exact ⟨⟨fun l => (a _ l).1,fun _ l => (a _ l).2,fun _ => b _⟩,
      ih _ (fun ys hy => h ys (by simp [hy]))⟩

theorem repeated {s : Checkpoint} (v : valid c out s) (xs : List Op)
    (h : covers c out xs) (n : Nat) (num : goal c out - rank s ≤ n) :
    runAll c out s (List.replicate n xs).flatten = closed c out := by
  apply finish c out v
  · apply fair
    intro x hx
    exact (List.mem_replicate.mp hx).2.symm ▸ h
  rw [List.length_replicate]
  omega

theorem frozen (xs : List Op) :
    runAll c out (closed c out) xs = closed c out := by
  have v : valid c out (closed c out) := by
    simp [valid,Archive.valid,Outbox.valid,Outbox.pending,closed]
  exact terminal c out (invariant c out v xs).1 (growth c out v xs)

theorem resumed {s : Checkpoint} (v : valid c out s) (pre : List Op)
    (batches : List (List Op)) (post : List Op)
    (h : rounds c out (runAll c out s pre) batches)
    (n : goal c out - rank (runAll c out s pre) ≤ batches.length) :
    runAll c out s (pre ++ batches.flatten ++ post) = closed c out := by
  rw [splitRun,splitRun,finish c out (invariant c out v pre).1 _ h (by omega),frozen]

theorem effects {s : Checkpoint} (v : valid c out s) (xs : List Op)
    (h : runAll c out s xs = closed c out) {β γ : Type} (tx : α → List γ)
    (unique : (c.flatMap tx).Nodup) (step : β → α → β) (initial : β) (fee : α → Nat) :
    let applied := Archive.applied c s.pos (attempts xs)
    applied = c.drop s.pos.shard ∧
    applied.foldl step (observe c step initial s.pos.shard) = c.foldl step initial ∧
    ((c.take s.pos.shard).map fee).sum + (applied.map fee).sum = (c.map fee).sum ∧
    ((c.take s.pos.shard ++ applied).flatMap tx).Nodup ∧
    ∃ emitted, s.box.claimed ++ emitted = c.flatMap out ∧
      emitted = s.box.pending ++ applied.flatMap out ∧
      (runAll c out s xs).box.pending = [] := by
  have done := (invariant c out v xs).2.1
  rw [h] at done
  have e := Archive.complete c v.1 (attempts xs)
    (show (Archive.finish c.length s.pos (attempts xs)).shard = c.length by rw [←done];rfl)
  dsimp only
  refine ⟨List.append_cancel_left (e.trans (List.take_append_drop s.pos.shard c).symm),?_,?_,?_,?_⟩
  · rw [observe,←List.foldl_append,e]
  · rw [←List.sum_append,←List.map_append,e]
  · rw [e];exact unique
  obtain ⟨emitted,claim,pend,_⟩ := partition c out v xs
  have empty : (runAll c out s xs).box.pending = [] := by rw [h];simp [closed,Outbox.pending]
  rw [empty,List.append_nil] at pend
  rw [h] at claim
  exact ⟨emitted,claim.symm,pend,empty⟩

def batch : List Op :=
  [.ack 2 7 true, .ack 1 9 true, .ack 0 9 true, shard 2 true, shard 1 true,
   shard 0 true, master 2, master 1, master 0]

theorem finite :
    covers demo id batch := by
  constructor
  · intro i hi
    have a : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi;omega
    rcases a with rfl|rfl|rfl <;> simp [batch]
  intro i m hi
  have a := (List.getElem?_eq_some_iff.mp hi).choose
  change i < 3 at a
  have b : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases b with rfl|rfl|rfl <;> simp [demo] at hi <;> subst m <;> simp [batch]

theorem pendingFuture :
    let one := runAll demo id start batch
    let two := runAll demo id one batch
    let three := runAll demo id two batch
    one.pos.shard = 2 ∧ two.pos.shard = 3 ∧ two.box.pending = [7] ∧
    three.box.pending = [] ∧ three.box.claimed = [9,9,7] := by decide

theorem paired {s : Checkpoint} (v : valid c out s) (p q : List Op)
    (left right : List (List Op)) (a b : List Op)
    (hl : rounds c out (runAll c out s p) left)
    (hr : rounds c out (runAll c out s q) right)
    (nl : goal c out - rank (runAll c out s p) ≤ left.length)
    (nr : goal c out - rank (runAll c out s q) ≤ right.length) :
    let x := p ++ left.flatten ++ a
    let y := q ++ right.flatten ++ b
    runAll c out s x = runAll c out s y ∧
    Archive.applied c s.pos (attempts x) = Archive.applied c s.pos (attempts y) ∧
    (runAll c out s x).box.claimed = c.flatMap out := by
  have hx := resumed c out v p left a hl nl
  have hy := resumed c out v q right b hr nr
  dsimp only
  refine ⟨hx.trans hy.symm,?_,by rw [hx];rfl⟩
  apply List.append_cancel_left (as:=c.take s.pos.shard)
  rw [Archive.resumed c v.1,Archive.resumed c v.1,
    ←(invariant c out v _).2.1,←(invariant c out v _).2.1,hx,hy]

theorem arbitraryCuts {s : Checkpoint} (v : valid c out s) (prefixes : List (List Op))
    (batchOps : List Op) (h : covers c out batchOps) (post : List Op) :
    let t := runAll c out s prefixes.flatten
    let cycles := List.replicate (goal c out - rank t) batchOps
    runAll c out s (prefixes.flatten ++ cycles.flatten ++ post) = closed c out := by
  dsimp only
  rw [splitRun,splitRun,repeated c out (invariant c out v _).1 _ h _ (Nat.le_refl _),frozen]

theorem noAck :
    let dropped := [master 2,shard 1 true,shard 2 true,.ack 1 9 true]
    let f := runAll demo id start (List.replicate 5 dropped).flatten
    f.pos.master = 3 ∧ f.pos.shard = 3 ∧ f.box.pending = [7] := by decide

end Recovery.Catchup
#print axioms Recovery.Catchup.bounds
#print axioms Recovery.Catchup.ceiling
#print axioms Recovery.Catchup.terminal
#print axioms Recovery.Catchup.growth
#print axioms Recovery.Catchup.rigid
#print axioms Recovery.Catchup.stalled
#print axioms Recovery.Catchup.gain
#print axioms Recovery.Catchup.finish
#print axioms Recovery.Catchup.fair
#print axioms Recovery.Catchup.repeated
#print axioms Recovery.Catchup.frozen
#print axioms Recovery.Catchup.resumed
#print axioms Recovery.Catchup.effects
#print axioms Recovery.Catchup.finite
#print axioms Recovery.Catchup.pendingFuture
#print axioms Recovery.Catchup.paired
#print axioms Recovery.Catchup.arbitraryCuts
#print axioms Recovery.Catchup.noAck
