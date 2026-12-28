import SnapshotCheck

namespace PairedHistory.Readback.Inclusion.ReplayProgress
open QueueValue (State Delta)
open BatchEndpoints
open SnapshotCheck (confirm)

-- A separately retained observation identifies the state root at a
-- particular applied height. It need not be the most recent observation.
abbrev Observation := Nat × String
def observe (s : State) : Observation := (s.1.height,s.1.state)

def seen (bits : Nat) (anchor : State) (rows : List Delta) (floor : Observation) :=
  let n := floor.1 - anchor.1.height
  (single bits anchor (rows.take n)).map observe == some floor

def check (bits : Nat) (anchor : State) (rows : List Delta) (floor : Observation)
    (flags : List Bool) (current : State) :=
  if seen bits anchor rows floor && decide (floor.1 ≤ current.1.height) then
    confirm bits anchor rows flags current
  else none

variable {bits : Nat} {s t : State} {xs rest : List Delta}
  {a : List Bool} {floor : Observation}

theorem seenIff :
    seen bits s xs floor = true ↔
      ∃ front tail u, xs = front ++ tail ∧ single bits s front = some u ∧ observe u = floor := by
  simp only [seen,beq_iff_eq,Option.map_eq_some_iff]
  constructor
  · rintro ⟨u,h,eq⟩
    exact ⟨_,_,u,(List.take_append_drop ..).symm,h,eq⟩
  · rintro ⟨front,tail,u,rfl,h,rfl⟩
    have n : (observe u).1 - s.1.height = front.length := by
      simp [observe,ResumePosition.height h]
    exact ⟨u,by simpa [n] using h,rfl⟩

theorem accepted :
    check bits s xs floor a t = some rest ↔
      seen bits s xs floor = true ∧ floor.1 ≤ t.1.height ∧
        confirm bits s xs a t = some rest := by
  unfold check
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    simp [h]
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    simp; grind

-- The observation is on the marked prefix, not just somewhere in the
-- candidate list. Replay from that point reaches the checked snapshot.
theorem segment (ok : check bits s xs floor a t = some rest) :
    ∃ front mid u, xs = front ++ mid ++ rest ∧
      single bits s front = some u ∧ observe u = floor ∧
      single bits u mid = some t ∧ mid.length = t.1.height - floor.1 := by
  obtain ⟨known,le,h⟩ := accepted.mp ok
  obtain ⟨front,tail,u,eq,replayed,rfl⟩ := seenIff.mp known
  have earlier : confirm bits s xs (AppliedPrefix.markers front.length tail.length) u =
      some tail :=
    SnapshotCheck.accepted.mpr (AppliedPrefix.exactPrefix.mpr ⟨front,eq,rfl,replayed⟩)
  obtain ⟨mid,split,run,len⟩ := SnapshotCheck.advance earlier h le
  exact ⟨front,mid,u,by rw [eq,split,List.append_assoc],replayed,rfl,run,len⟩

theorem equalHeight (ok : check bits s xs floor a t = some rest)
    (same : floor.1 = t.1.height) : observe t = floor := by
  obtain ⟨_,mid,u,_,_,eq,h,len⟩ := segment ok
  have empty : mid = [] := List.length_eq_zero_iff.mp (by omega)
  subst mid
  have ut : u = t := Option.some.inj h
  exact ut ▸ eq

private def p : Point := ⟨8,"a","x",0,0⟩
private def q : Point := ⟨9,"b","y",0,0⟩
private def row : Entry := ⟨p,q,0,0,⟨[],0,0,0,0,0,0,0⟩,[],[]⟩
private def d : Delta := ⟨row,[],[],[],[],[],[],[],0⟩
private def trial := check 120 (p,[]) [d]
#guard (trial (8,"x") [true,false] (p,[])).isSome
#guard (trial (8,"x") [true,true] (q,[])).isSome
#guard (trial (9,"y") [true,true] (q,[])).isSome
#guard (trial (9,"y") [true,false] (p,[])).isNone
#guard (trial (8,"wrong") [true,true] (q,[])).isNone
#guard (trial (7,"x") [true,true] (q,[])).isNone
#guard !seen 120 (p,[]) [d] (10,"y")

#print axioms seenIff
#print axioms accepted
#print axioms segment
#print axioms equalHeight
end PairedHistory.Readback.Inclusion.ReplayProgress
