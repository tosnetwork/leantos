import QueueReadback

namespace QueueBoundary
open QueueReadback

structure Group where
  blocks : List Block
  cursors : Bool
  states : Bool
  packages : Bool
  handles : Bool

def complete (g : Group) := g.cursors && g.states && g.packages && g.handles

def kept (gs : List Group) := gs.takeWhile complete

theorem longest (gs : List Group) (n : Nat) :
    n ≤ (kept gs).length ↔ n ≤ gs.length ∧ (gs.take n).all complete = true := by
  unfold kept
  induction gs generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      cases h : complete x <;> simp [h,ih]

def body (gs : List Group) := gs.flatMap Group.blocks
def logOf (gs : List Group) := (body gs).flatMap importsOf

theorem recover (gs : List Group) (ok : (body gs).all admitted = true) :
    (kept gs).all complete = true ∧
    logOf (kept gs) ++ logOf (gs.dropWhile complete) = logOf gs ∧
    (logOf (kept gs) ++ logOf (gs.dropWhile complete)).Perm
       ((body gs).flatMap observedOf) := by
  have e : logOf (kept gs) ++ logOf (gs.dropWhile complete) = logOf gs := by
    unfold logOf body kept
    rw [← List.flatMap_append,← List.flatMap_append,List.takeWhile_append_dropWhile]
  exact ⟨List.all_takeWhile,e,e.symm ▸ acrossBlocks (body gs) ok⟩

theorem sameProgress (gs hs : List Group)
    (facts : gs.map complete = hs.map complete) : (kept gs).length = (kept hs).length := by
  unfold kept
  induction gs generalizing hs with
  | nil => simp at facts; simp [facts]
  | cons x xs ih =>
    cases hs with
    | nil => simp at facts
    | cons y ys =>
      simp at facts
      simp [List.takeWhile_cons, facts.1]
      split <;> simp [ih ys facts.2]

theorem replayStable (gs hs : List Group)
    (facts : gs.map complete = hs.map complete)
    (history : gs.map Group.blocks = hs.map Group.blocks) :
    logOf (kept gs) = logOf (kept hs) := by
  unfold logOf body kept
  suffices eq : (gs.takeWhile complete).flatMap Group.blocks =
      (hs.takeWhile complete).flatMap Group.blocks by rw [eq]
  induction gs generalizing hs with
  | nil => simp at facts; simp [facts]
  | cons x xs ih =>
    cases hs with
    | nil => simp at facts
    | cons y ys =>
      simp at facts history
      simp [List.takeWhile_cons, facts.1]
      split <;> simp [ih ys facts.2 history.2, history.1]

#print axioms replayStable
#print axioms longest
#print axioms recover
#print axioms sameProgress

-- Filling a gap may expose more groups. Preserving the complete observations
-- for the old prefix is sufficient even when the unobserved suffix changes.
theorem extend (xs ys : List Group)
    (ok : xs.all complete = true) : kept (xs ++ ys) = xs ++ kept ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    simp [kept, ok.1, show (xs ++ ys).takeWhile complete =
      xs ++ ys.takeWhile complete from ih ok.2]

theorem prefixLog (gs tail : List Group) :
    logOf (kept (kept gs ++ tail)) = logOf (kept gs) ++ logOf (kept tail) := by
  have ok : (kept gs).all complete = true := List.all_takeWhile
  rw [extend _ _ ok]
  simp [logOf,body]

theorem idempotent (gs : List Group) : kept (kept gs) = kept gs := by
  have ok : (kept gs).all complete = true := List.all_takeWhile
  simpa [kept] using extend (kept gs) [] ok

#print axioms extend
#print axioms prefixLog
#print axioms idempotent

namespace Sample
def good : Group := ⟨[],true,true,true,true⟩
#guard (kept [good,good]).length == 2
#guard (kept [{good with cursors := false},good]).length == 0
#guard (kept [good,{good with states := false},good]).length == 1
#guard (kept [good,{good with packages := false},good]).length == 1
#guard (kept [good,{good with handles := false},good]).length == 1
end Sample
end QueueBoundary
