import Std

/- Offline archive selection. The catalog, its four expected IDs, stable
   generation contents and all non-cursor checks are external inputs.
   The base rule admits equal heights. The Pinned refinement requires
   strict extension of the current history. Neither rule assumes that
   a successful importer exit means all four writes completed. -/

namespace Recovery.Admission

-- Last applied, shard client, persistent state keeper and archive GC.
structure Four (α : Type) where
  last : α
  shards : α
  keeper : α
  gc : α
  deriving DecidableEq, Repr

def present (x : Four α) : Four (Option α) :=
  ⟨some x.last, some x.shards, some x.keeper, some x.gc⟩

structure Record (α : Type) where
  generation : String
  height : Nat
  coldA : Four (Option α)
  coldB : Four (Option α)
  otherChecks : Bool
  deriving DecidableEq, Repr

-- One writer. Interruption is observed on one side of an atomic
-- pointer replacement. This models process interruption only.
inductive Cut where
  | before
  | after
  | normal
  deriving DecidableEq, Repr

structure Attempt (α : Type) where
  db : Record α
  cut : Cut

variable {α : Type} [DecidableEq α] (ref : Nat → Four α)

def gate (x : Record α) : Bool :=
  x.coldA == present (ref x.height) && x.coldB == present (ref x.height) && x.otherChecks

theorem gate_iff (x : Record α) :
    gate ref x = true ↔ x.coldA = present (ref x.height) ∧
      x.coldB = present (ref x.height) ∧ x.otherChecks = true := by
  simp [gate, and_assoc]

def rank (s : Option (Record α)) := (s.map Record.height).getD 0

def safe (s : Option (Record α)) := ∀ x, s = some x → gate ref x = true

def permit (s : Option (Record α)) (e : Attempt α) : Bool :=
  decide (rank s ≤ e.db.height) && gate ref e.db

-- The cut records which side of a single atomic pointer replacement is observed.
def step (s : Option (Record α)) (e : Attempt α) : Option (Record α) :=
  if permit ref s e then
    match e.cut with
    | .before => s
    | .after | .normal => some e.db
  else s

theorem selected (s : Option (Record α)) (e : Attempt α) :
    step ref s e = s ∨ (step ref s e = some e.db ∧ rank s ≤ e.db.height ∧
      gate ref e.db = true ∧ e.cut ≠ .before) := by
  by_cases h : permit ref s e = true
  · have hp : rank s ≤ e.db.height ∧ gate ref e.db = true := by simpa [permit] using h
    cases hc : e.cut <;> simp [step, h, hc, hp]
  · simp [step, h]

theorem interrupted (s : Option (Record α)) (x : Record α) :
    step ref s ⟨x, .before⟩ = s ∧
    step ref s ⟨x, .after⟩ = step ref s ⟨x, .normal⟩ := by
  simp [step, permit]

theorem blocked (s : Option (Record α)) (e : Attempt α)
    (bad : e.db.height < rank s ∨ e.db.coldA ≠ present (ref e.db.height) ∨
      e.db.coldB ≠ present (ref e.db.height) ∨ e.db.otherChecks = false) :
    step ref s e = s := by
  rcases selected ref s e with h | ⟨_, hle, hg, _⟩
  · exact h
  · obtain ⟨ha, hb, hc⟩ := (gate_iff ref _).mp hg
    simp [ha, hb, hc, Nat.not_lt.mpr hle] at bad

theorem committed (s : Option (Record α)) (x : Record α)
    (a : rank s ≤ x.height) (b : gate ref x = true) :
    step ref s ⟨x, .after⟩ = some x := by
  simp [step, permit, a, b]

theorem retry (s : Option (Record α)) (e : Attempt α) :
    step ref (step ref s e) e = step ref s e := by
  rcases selected ref s e with h | ⟨h, _, hg, hc⟩
  · rw [h, h]
  · rw [h]
    unfold step
    simp [permit, rank, hg]
    cases k : e.cut <;> simp

def run (s : Option (Record α)) (es : List (Attempt α)) := es.foldl (step ref) s

theorem trace (es : List (Attempt α)) (s : Option (Record α)) (hs : safe ref s) :
    safe ref (run ref s es) ∧ rank s ≤ rank (run ref s es) ∧
      (run ref s es = s ∨ ∃ e ∈ es, run ref s es = some e.db ∧ e.cut ≠ .before) := by
  induction es generalizing s with
  | nil => exact ⟨hs, Nat.le_refl _, Or.inl rfl⟩
  | cons e es ih =>
    change safe ref (run ref (step ref s e) es) ∧ _
    have facts : safe ref (step ref s e) ∧ rank s ≤ rank (step ref s e) := by
      rcases selected ref s e with h | ⟨h, hl, hg, _⟩
      · rw [h]
        exact ⟨hs, Nat.le_refl _⟩
      · rw [h]
        exact ⟨by simpa [safe] using hg, hl⟩
    obtain ⟨ok, progress, src⟩ := ih _ facts.1
    refine ⟨ok, Nat.le_trans facts.2 progress, ?_⟩
    rcases src with h | ⟨j, hj, hj', cut⟩
    · rcases selected ref s e with keep | ⟨take, _, _, cut⟩
      · exact Or.inl (h.trans keep)
      · exact Or.inr ⟨e, List.mem_cons_self, h.trans take, cut⟩
    · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, hj', cut⟩

-- Only the height and name are persisted by the test switch.
abbrev Pointer := Option (Nat × String)
def key (s : Option (Record α)) : Pointer := s.map (fun x => (x.height, x.generation))

def switch (p : Pointer) (e : Attempt α) : Pointer :=
  if (p.map Prod.fst).getD 0 > e.db.height then p
  else if gate ref e.db then
    if e.cut = .before then p else some (e.db.height, e.db.generation)
  else p

theorem projection (s : Option (Record α)) (e : Attempt α) :
    key (step ref s e) = switch ref (key s) e := by
  have hr : ((key s).map Prod.fst).getD 0 = rank s := by cases s <;> rfl
  unfold switch
  rw [hr]
  by_cases h : rank s ≤ e.db.height
  · cases hc : e.cut <;> cases hg : gate ref e.db <;>
      simp [step, permit, h, hg, hc, Nat.not_lt.mpr h, key]
  · simp [step, permit, h, Nat.lt_of_not_ge h]

theorem pointerTrace (s : Option (Record α)) (es : List (Attempt α)) :
    key (run ref s es) = es.foldl (switch ref) (key s) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    change key (run ref (step ref s e) es) = es.foldl (switch ref) (switch ref (key s) e)
    rw [ih, projection]

theorem reopen (s : Option (Record α)) (es : List (Attempt α))
    (hs : safe ref s) (h : Nat) (g : String)
    (resolved : es.foldl (switch ref) (key s) = some (h, g)) :
    ∃ x, run ref s es = some x ∧ x.height = h ∧ x.generation = g ∧
      x.coldA = present (ref h) ∧ x.coldB = present (ref h) ∧ x.otherChecks = true := by
  rw [← pointerTrace] at resolved
  cases hx : run ref s es with
  | none => simp [hx, key] at resolved
  | some x =>
    simp [hx, key] at resolved
    obtain ⟨rfl, rfl⟩ := resolved
    exact ⟨x, rfl, rfl, rfl, (gate_iff ref x).mp ((trace ref es s hs).1 x hx)⟩

end Recovery.Admission

-- A history contains one entry per masterchain height, including the
-- newly covered shard interval. Generation names identify immutable
-- histories. Each generation is checked against its own reference IDs.
namespace Recovery.Admission.Pinned
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable (src : String → List β) (ref : String → Nat → Four α)

def old (p : Pointer) := (p.map (fun x => src x.2)).getD []
def valid (s : Option (Record α)) := ∀ x, s = some x →
  gate (ref x.generation) x = true ∧ x.height = (src x.generation).length

def growth (p : Pointer) (x : Record α) :=
  decide ((p.map Prod.fst).getD 0 < x.height ∧ x.height = (src x.generation).length) &&
    (old src p).isPrefixOf (src x.generation)

def choose (s : Option (Record α)) (e : Attempt α) :=
  if growth src (key s) e.db then step (ref e.db.generation) s e else s

def move (p : Pointer) (e : Attempt α) :=
  if growth src p e.db then switch (ref e.db.generation) p e else p

theorem project (s : Option (Record α)) (e : Attempt α) :
    key (choose src ref s e) = move src ref (key s) e := by
  unfold choose move
  split
  · exact projection _ _ _
  · rfl

omit [DecidableEq β] in
theorem history (s : Option (Record α)) (ok : valid src ref s) :
    (old src (key s)).length = rank s := by
  cases s with
  | none => rfl
  | some x => exact (ok x rfl).2.symm

theorem reject (s : Option (Record α)) (e : Attempt α)
    (no : e.db.height ≤ rank s ∨ ¬ (old src (key s) <+: src e.db.generation)) :
    choose src ref s e = s := by
  have eq : ((key s).map Prod.fst).getD 0 = rank s := by cases s <;> rfl
  unfold choose
  split
  next h =>
    simp [growth, eq, List.isPrefixOf_iff_prefix] at h
    exact False.elim (no.elim (Nat.not_le.mpr h.1.1) (fun q => q h.2))
  · rfl

theorem progress (s : Option (Record α)) (e : Attempt α) (ok : valid src ref s) :
    let t := choose src ref s e
    valid src ref t ∧ old src (key s) <+: old src (key t) ∧
      (t = s ∨ (t = some e.db ∧ rank s < rank t ∧ e.cut ≠ .before)) := by
  have eq : ((key s).map Prod.fst).getD 0 = rank s := by cases s <;> rfl
  dsimp only
  have keep : choose src ref s e = s ∨
      (choose src ref s e = some e.db ∧ rank s < e.db.height ∧
        e.db.height = (src e.db.generation).length ∧ old src (key s) <+: src e.db.generation ∧
        gate (ref e.db.generation) e.db = true ∧ e.cut ≠ .before) := by
    unfold choose
    split
    next h =>
      simp [growth, eq, List.isPrefixOf_iff_prefix] at h
      rcases selected (ref e.db.generation) s e with k | ⟨k, _, g, c⟩
      · exact Or.inl k
      · exact Or.inr ⟨k, h.1.1, h.1.2, h.2, g, c⟩
    · exact Or.inl rfl
  rcases keep with h | ⟨h, lt, l, p, g, c⟩
  · rw [h]
    exact ⟨ok, List.prefix_refl _, Or.inl rfl⟩
  · rw [h]
    exact ⟨by simp [valid, g, l], p, Or.inr ⟨rfl, lt, c⟩⟩

theorem chain (es : List (Attempt α)) (s : Option (Record α)) (ok : valid src ref s) :
    let t := es.foldl (choose src ref) s
    valid src ref t ∧ old src (key s) <+: old src (key t) ∧
      (t = s ∨ rank s < rank t) ∧ key t = es.foldl (move src ref) (key s) := by
  induction es generalizing s with
  | nil => exact ⟨ok, List.prefix_refl _, Or.inl rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨ok', p, r⟩ := progress src ref s e ok
    obtain ⟨done, q, a, b⟩ := ih _ ok'
    refine ⟨done, p.trans q, ?_, ?_⟩
    · simp only [List.foldl_cons]
      rcases r with h | ⟨_, h, _⟩
      · rw [h] at a ⊢
        exact a
      · right
        rcases a with a | a
        · rw [a]
          exact h
        · exact Nat.lt_trans h a
    · simp only [List.foldl_cons, b, project]

theorem noTie (es : List (Attempt α)) (s : Option (Record α)) (ok : valid src ref s)
    (tie : rank (es.foldl (choose src ref) s) = rank s) :
    es.foldl (choose src ref) s = s := by
  exact (chain src ref es s ok).2.2.1.resolve_right (Nat.not_lt.mpr (Nat.le_of_eq tie))

-- Any fork relative to the original selection remains excluded, even after retries.
theorem permanent (es : List (Attempt α)) (s : Option (Record α)) (ok : valid src ref s)
    (e : Attempt α) (fork : ¬ old src (key s) <+: src e.db.generation) :
    let p := es.foldl (move src ref) (key s)
    move src ref p e = p := by
  obtain ⟨_, extendsOld, _, eq⟩ := chain src ref es s ok
  dsimp only
  rw [← eq, ← project]
  rw [reject src ref _ _ (Or.inr (fun ext => fork (extendsOld.trans ext)))]

theorem advance (s : Option (Record α)) (e : Attempt α)
    (ready : growth src (key s) e.db = true)
    (g : gate (ref e.db.generation) e.db = true) (cut : e.cut ≠ .before) :
    choose src ref s e = some e.db := by
  have eq : ((key s).map Prod.fst).getD 0 = rank s := by cases s <;> rfl
  have a := ready
  simp [growth, eq] at a
  have le := Nat.le_of_lt a.1.1
  cases he : e.cut <;> simp [choose, step, permit, ready, le, g, he] <;> exact False.elim (cut he)

-- These small, synthetic checks exercise independent cursor fields and
-- distinguish a valid extension from a longer history on a different fork.
-- They do not contribute any declarations to the proof inventory.
section
private def expectedIDs (_ : String) (_ : Nat) : Four Nat := ⟨1, 2, 3, 4⟩
private def catalog : String → List Nat
  | "base" => [1]
  | "copy" => [1]
  | "later" => [1, 2]
  | _ => [7, 8]

private def sample (g : String) : Record Nat :=
  let ids := present (expectedIDs g 0)
  ⟨g, (catalog g).length, ids, ids, true⟩

private def current : Pointer := some (1, "base")
private def publish := move catalog expectedIDs current

example : publish ⟨sample "later", .before⟩ = current := by decide
example : publish ⟨sample "later", .after⟩ = some (2, "later") := by decide
example : publish ⟨sample "copy", .normal⟩ = current := by decide
example : publish ⟨sample "fork", .normal⟩ = current := by decide
example : publish ⟨{sample "later" with otherChecks := false}, .normal⟩ = current := by decide
example : publish ⟨{sample "later" with coldA := ⟨some 1, none, none, none⟩},
    .normal⟩ = current := by decide
example : publish ⟨{sample "later" with coldB := ⟨some 1, some 2, some 3, some 5⟩},
    .normal⟩ = current := by decide
end
end Recovery.Admission.Pinned

#print axioms Recovery.Admission.gate_iff
#print axioms Recovery.Admission.selected
#print axioms Recovery.Admission.interrupted
#print axioms Recovery.Admission.blocked
#print axioms Recovery.Admission.committed
#print axioms Recovery.Admission.retry
#print axioms Recovery.Admission.trace
#print axioms Recovery.Admission.projection
#print axioms Recovery.Admission.pointerTrace
#print axioms Recovery.Admission.reopen
#print axioms Recovery.Admission.Pinned.project
#print axioms Recovery.Admission.Pinned.history
#print axioms Recovery.Admission.Pinned.reject
#print axioms Recovery.Admission.Pinned.progress
#print axioms Recovery.Admission.Pinned.chain
#print axioms Recovery.Admission.Pinned.noTie
#print axioms Recovery.Admission.Pinned.permanent
#print axioms Recovery.Admission.Pinned.advance

namespace Recovery.Admission.Pinned
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable (src : String → List β) (ref : String → Nat → Four α)

-- Once an attempt has been processed, the same observations and cut
-- cannot advance a later state, even if the first attempt was rejected.
theorem consumed (s : Option (Record α)) (ok : valid src ref s)
    (e : Attempt α) (later : List (Attempt α)) :
    let t := later.foldl (choose src ref) (choose src ref s e)
    choose src ref t e = t := by
  let u := choose src ref s e
  let t := later.foldl (choose src ref) u
  change choose src ref t e = t
  obtain ⟨hu,pre,_⟩ := progress src ref s e ok
  obtain ⟨ht,post,mono,_⟩ := chain src ref later u hu
  have le : rank u ≤ rank t := by
    rcases mono with same | lt
    · exact Nat.le_of_eq (congrArg rank same.symm)
    · exact Nat.le_of_lt lt
  by_cases low : e.db.height ≤ rank t
  · exact reject src ref t e (.inl low)
  by_cases fork : ¬ old src (key t) <+: src e.db.generation
  · exact reject src ref t e (.inr fork)
  by_cases gateOK : gate (ref e.db.generation) e.db = true
  · by_cases cut : e.cut = .before
    · simp [choose,step,cut]
    by_cases size : e.db.height = (src e.db.generation).length
    · have ext := pre.trans (post.trans (Classical.byContradiction fork))
      have len := List.IsPrefix.length_le (pre.trans post)
      rw [history src ref s ok,history src ref t ht] at len
      have eq : ((key s).map Prod.fst).getD 0 = rank s := by cases s <;> rfl
      have ready : growth src (key s) e.db = true := by
        simp [growth,eq,List.isPrefixOf_iff_prefix,ext,size,show rank s < (src e.db.generation).length by omega]
      have saved : u = some e.db := advance src ref s e ready gateOK cut
      rw [saved] at le
      exact False.elim (low le)
    · simp [choose,growth,size]
  · simp [choose,step,permit,gateOK]

theorem member (s : Option (Record α)) (ok : valid src ref s)
    (es : List (Attempt α)) (e : Attempt α) (seen : e ∈ es) :
    let t := es.foldl (choose src ref) s
    choose src ref t e = t := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem seen
  simp only [List.foldl_append,List.foldl_cons]
  exact consumed src ref _ (chain src ref a s ok).1 e b

theorem redelivered (s : Option (Record α)) (ok : valid src ref s)
    (es again : List (Attempt α)) (seen : again ⊆ es) :
    (es ++ again).foldl (choose src ref) s = es.foldl (choose src ref) s := by
  rw [List.foldl_append]
  induction again with
  | nil => rfl
  | cons e rest ih =>
    rw [List.foldl_cons,member src ref s ok es e (seen (by simp))]
    exact ih (fun _ h => seen (List.mem_cons_of_mem _ h))

theorem insertRetries (s : Option (Record α)) (ok : valid src ref s)
    (es again later : List (Attempt α)) (seen : again ⊆ es) :
    (es ++ again ++ later).foldl (move src ref) (key s) =
      (es ++ later).foldl (move src ref) (key s) := by
  rw [← (chain src ref _ s ok).2.2.2,← (chain src ref (es ++ later) s ok).2.2.2]
  rw [List.foldl_append,redelivered src ref s ok es again seen,List.foldl_append]

-- Accumulate only the newly selected suffix after each atomic switch.
def added (p : Pointer) (es : List (Attempt α)) : List β :=
  match es with
  | [] => []
  | e::rest =>
    let q := move src ref p e
    (old src q).drop ((old src p).length) ++ added q rest

theorem reconstruction (s : Option (Record α)) (ok : valid src ref s)
    (es : List (Attempt α)) :
    old src (key s) ++ added src ref (key s) es =
      old src (es.foldl (move src ref) (key s)) := by
  induction es generalizing s with
  | nil => simp [added]
  | cons e rest ih =>
    obtain ⟨good,pre,_⟩ := progress src ref s e ok
    rw [added,List.foldl_cons,← project,← List.append_assoc]
    have eq : ∀ a b : List β, a <+: b → a ++ b.drop a.length = b := by
      rintro a b ⟨c,rfl⟩
      simp
    rw [eq _ _ pre]
    exact ih _ good

theorem suffix (s : Option (Record α)) (ok : valid src ref s)
    (es : List (Attempt α)) :
    added src ref (key s) es =
      (old src (es.foldl (move src ref) (key s))).drop (rank s) := by
  rw [← reconstruction src ref s ok es,← history src ref s ok]
  simp

theorem unchangedSuffix (s : Option (Record α)) (ok : valid src ref s)
    (es again later : List (Attempt α)) (seen : again ⊆ es) :
    added src ref (key s) (es ++ again ++ later) =
      added src ref (key s) (es ++ later) := by
  rw [suffix src ref s ok,suffix src ref s ok,insertRetries src ref s ok es again later seen]

theorem resumeFold {σ : Type} (applyEntry : σ → β → σ) (initial : σ)
    (s : Option (Record α)) (ok : valid src ref s) (es : List (Attempt α)) :
    (added src ref (key s) es).foldl applyEntry
        ((old src (key s)).foldl applyEntry initial) =
      (old src (es.foldl (move src ref) (key s))).foldl applyEntry initial := by
  rw [← List.foldl_append,reconstruction src ref s ok]

end Recovery.Admission.Pinned
#print axioms Recovery.Admission.Pinned.consumed
#print axioms Recovery.Admission.Pinned.member
#print axioms Recovery.Admission.Pinned.redelivered
#print axioms Recovery.Admission.Pinned.insertRetries
#print axioms Recovery.Admission.Pinned.reconstruction
#print axioms Recovery.Admission.Pinned.suffix
#print axioms Recovery.Admission.Pinned.unchangedSuffix
#print axioms Recovery.Admission.Pinned.resumeFold
