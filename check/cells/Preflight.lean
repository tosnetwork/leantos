import Descriptor
import VectorCount
namespace Cells.SharedGraph.Multiple.Preflight
open VectorCount Descriptor
open Layered (Item)
open Window (ends)

-- A data section with the cache bit already removed from indexed ends.
-- Read the row indices from the same bytes used for the descriptor walk.
def loadBody (w k : Nat) (indexed : Bool) (table roots bytes : List Nat) := do
  let offsets ← inspect w k indexed bytes table
  let (cs,tail) ← Layered.scan w k bytes
  guard tail.isEmpty
  let counts ← seed roots cs
  return (offsets,counts.val.toList)

variable {w : Nat} {cs : List Item} {roots : List Nat}

theorem exact (small : w ≤ 4) (ok : ∀ c ∈ cs, Layered.valid w c)
    (idx : Bool) (table : List Nat) :
    loadBody w cs.length idx table roots (Descriptor.body w cs) =
    if table = (if idx then ends 0 (Descriptor.sizes w cs) else []) then
      (seed roots cs).map (fun t => (ends 0 (Descriptor.sizes w cs),t.val.toList))
    else none := by
  have scan := Layered.records w cs [] ok
  rw [List.append_nil] at scan
  change Layered.scan w cs.length (Descriptor.body w cs) = some (cs,[]) at scan
  by_cases he : table = (if idx then ends 0 (Descriptor.sizes w cs) else [])
  · rw [ite_eq_left he]
    have h := (exactTable small cs ok idx table _).mpr ⟨rfl,he⟩
    unfold loadBody
    rw [h]
    cases hh : seed roots cs <;> simp [scan,guard,hh]
  · rw [ite_eq_right he]
    cases h : inspect w cs.length idx (Descriptor.body w cs) table with
    | none => simp [loadBody,h]
    | some offsets =>
      obtain ⟨rfl,eq⟩ := (exactTable small cs ok idx table offsets).mp h
      contradiction

theorem accepted (limit : roots.length < 2^32) (small : w ≤ 4)
    (ok : ∀ c ∈ cs, Layered.valid w c) (idx : Bool) (table : List Nat) :
    (∃ r, loadBody w cs.length idx table roots (Descriptor.body w cs) = some r) ↔
    table = (if idx then ends 0 (Descriptor.sizes w cs) else []) ∧ Bounds roots cs ∧ fitsCounts roots cs := by
  rw [exact small ok,← VectorCount.admission limit]
  cases idx <;> cases seed roots cs <;> simp

theorem short (small : w ≤ 4) (ok : ∀ c ∈ cs, Layered.valid w c)
    (idx : Bool) (table : List Nat) (n : Nat) (lt : n < (Descriptor.body w cs).length) :
    loadBody w cs.length idx table roots ((Descriptor.body w cs).take n) = none := by
  simp [loadBody,Descriptor.truncated small cs ok idx table n lt]

#guard loadBody 1 2 true [4,6] [0,0] [2,0,1,1,0,0] = some ([4,6],[2,2])
#guard loadBody 1 2 false [] [0,0] [2,0,1,1,0,0] = some ([4,6],[2,2])
#guard loadBody 1 2 true [4,6] [0,0] [2,0,1,0,0,0] = none
#guard loadBody 1 2 true [4,6] [0,2] [2,0,1,1,0,0] = none
#guard loadBody 1 2 true [3,6] [0,0] [2,0,1,1,0,0] = none
#guard loadBody 1 2 true [4,6] [0,0] [2,0,1,1,0] = none
end Cells.SharedGraph.Multiple.Preflight
#print axioms Cells.SharedGraph.Multiple.Preflight.exact
#print axioms Cells.SharedGraph.Multiple.Preflight.accepted
#print axioms Cells.SharedGraph.Multiple.Preflight.short
