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
