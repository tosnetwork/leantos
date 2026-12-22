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
