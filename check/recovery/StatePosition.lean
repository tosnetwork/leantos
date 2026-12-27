import Pending

namespace Materialize.StatePosition
open Cells.SharedGraph.Multiple

-- Two distinct callers for a zero-length shard prefix.
inductive Route where
  | identifier
  | state
  deriving DecidableEq

def allowed : Route → Nat → Nat → Bool
  | .identifier,hi,lo => hi == 0 && lo == 0
  | .state,hi,lo => (hi == 0 || hi == 0x80000000) && lo == 0

def read (mode : Route) (v : SharedView.View) (i : Nat) : Option (Nat × Nat) := do
  let (_,odd,key,refs) ← v.read (i,[])
  let p := key.drop 2
  guard (key.take 2 == [0,0] && !p.isEmpty && refs > 0 && p.length ≥ 25 &&
    word p 0 == 0x9023afe2 && p[8]? == some 0 &&
    allowed mode (word p 13) (word p 17) &&
    (word p 9 == 0 || word p 9 == 0xffffffff))
  guard ((v.read (i,[0])).isSome && (!odd || p.length > 25))
  return (if word p 9 == 0 then 1 else 0,word p 21)

theorem strict (v : SharedView.View) (i : Nat) :
    read .identifier v i = position v i := by
  simp [read,position,allowed,Bool.and_assoc]

theorem mask (hi lo : Nat) :
    allowed .state hi lo ↔ (hi = 0 ∨ hi = 2^31) ∧ lo = 0 := by
  simp [allowed]
  <;> omega

theorem normalize {hi lo : Nat} (h : allowed .state hi lo) :
    (hi*2^32+lo) % 2^63 = 0 ∧ (hi*2^32+lo) / 2^63 ≤ 1 := by
  rw [mask] at h
  omega

theorem extendsStrict {v : SharedView.View} {i : Nat} {x : Nat × Nat}
    (ok : position v i = some x) : read .state v i = some x := by
  cases e : v.read (i,[]) with
  | none => simp [position,e] at ok
  | some a =>
    rcases a with ⟨s,o,k,n⟩
    by_cases high : word (k.drop 2) 13 = 0
    · simpa [read,position,e,allowed,high] using ok
    · simp [position,e,high,guard,bind,Option.bind] at ok

theorem boundary {v : SharedView.View} {i : Nat} {x : Nat × Nat}
    (ok : read .state v i = some x) (reject : position v i = none) :
    ∃ s o k n, v.read (i,[]) = some (s,o,k,n) ∧
      word (k.drop 2) 13 = 0x80000000 ∧ word (k.drop 2) 17 = 0 := by
  cases e : v.read (i,[]) with
  | none => simp [read,e] at ok
  | some a =>
    rcases a with ⟨s,o,k,n⟩
    by_cases high : word (k.drop 2) 13 = 0
    · have eq : position v i = some x := by simpa [position,read,e,allowed,high] using ok
      rw [reject] at eq
      contradiction
    refine ⟨s,o,k,n,rfl,?_⟩
    apply Classical.byContradiction
    intro h
    have bad : allowed .state (word (k.drop 2) 13) (word (k.drop 2) 17) = false := by
      simp [allowed,high]
      exact fun a b => h ⟨a,b⟩
    simp [read,e,bad,guard,bind,Option.bind] at ok

theorem stable {p q : Reencode.Packet} (e : SharedView.Agreement p q) (i : Nat) (mode : Route) :
    read mode (SharedView.view p) i = read mode (SharedView.view q) i := by
  rw [SharedView.identical e]

-- A state can carry a queue before there is a positive-height payment ticket.
def observe (mode : Route) (v : SharedView.View) (i : Nat) :
    Option ((Nat × Nat) × List Pending.Leaf) := do
  let pos ← read mode v i
  let rows ← Pending.leaves v i
  return (pos,rows)

theorem common {v : SharedView.View} {i : Nat} {x : (Nat × Nat) × List Pending.Leaf}
    (ok : observe .identifier v i = some x) : observe .state v i = some x := by
  unfold observe at *
  rw [strict] at ok
  cases e : position v i with
  | none => simp [e] at ok
  | some a =>
    rw [extendsStrict e]
    rw [e] at ok
    exact ok

theorem readback {p q : Reencode.Packet} (e : SharedView.Agreement p q)
    (i : Nat) (mode : Route) :
    observe mode (SharedView.view p) i = observe mode (SharedView.view q) i := by
  rw [SharedView.identical e]

#guard allowed .state 0x80000000 0 == true
#guard allowed .identifier 0x80000000 0 == false
#guard allowed .state 0x40000000 0 == false
#guard allowed .state 0x80000000 1 == false

end Materialize.StatePosition
#print axioms Materialize.StatePosition.strict
#print axioms Materialize.StatePosition.mask
#print axioms Materialize.StatePosition.normalize
#print axioms Materialize.StatePosition.extendsStrict
#print axioms Materialize.StatePosition.stable
#print axioms Materialize.StatePosition.boundary
#print axioms Materialize.StatePosition.common
#print axioms Materialize.StatePosition.readback
