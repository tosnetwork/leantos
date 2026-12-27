import CheckedStream
namespace Cells.SharedGraph.Multiple.Handoff
open Reencode (Packet)
open CheckedFrame (write readChecked)
open Inverse (Bytes)

def Valid (p : Packet) := ∃ bs t, Bytes bs ∧ readChecked bs = some (p,t)

theorem unique {p : Packet} (h : Valid p) : readChecked (write p) = some (p,[]) := by
  obtain ⟨bs,t,b,ok⟩ := h
  obtain ⟨u,h,g,rfl⟩ := (CheckedFrame.exactWire b).mp ok
  have one : readChecked (CheckedFrame.wrap u) = some (p,[]) :=
    (CheckedFrame.exactWire (CheckedFrame.wireSize h).1).mpr ⟨u,h,g,by simp⟩
  simpa using (CheckedFrame.roundtrip (CheckedFrame.wireSize h).1 one).2.2

theorem identity {p q : Packet} (h : Valid p) (g : Valid q) :
    write p = write q ↔ p = q := by
  constructor
  · intro e
    have a := unique h
    rw [e,unique g] at a
    exact (congrArg Prod.fst (Option.some.inj a)).symm
  · intro e; rw [e]

-- One pending value per path. No global deduplication is assumed.
inductive Event where
  | offer (p : Packet)
  | receive (p : Packet)

abbrev State := Option Packet

def step : State → Event → Option State
  | none,.offer p => some (some p)
  | some p,.receive q => if write p == write q then some none else none
  | _,_ => none

def run : State → List Event → Option State
  | s,[] => some s
  | s,e::es => (step s e).bind fun next => run next es

theorem consume {p q : Packet} (h : Valid p) (g : Valid q) :
    step (some p) (.receive q) = some none ↔ p = q := by
  simp [step,identity h g]

theorem split (s : State) (xs ys : List Event) :
    run s (xs ++ ys) = (run s xs).bind (fun t => run t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih => cases h : step s e <;> simp [run,h,ih]

theorem once (s : State) (xs ys : List Event) (p q : Packet) :
    run s (xs ++ .receive p :: .receive q :: ys) = none := by
  rw [split]
  cases run s xs with
  | none => rfl
  | some t => cases t with
    | none => rfl
    | some v =>
      by_cases h : write v = write p <;> simp [run,step,h]

theorem pair {p q : Packet} (h : Valid p) (g : Valid q) (ys : List Event) :
    run none (.offer p :: .receive q :: ys) =
      if write p == write q then run none ys else none := by
  by_cases b : p = q
  · subst q; simp [run,step]
  · have ne := mt (identity h g).mp b
    simp [run,step,ne]

def events (xs : List (Packet × Packet)) : List Event :=
  xs.flatMap fun (p,q) => [.offer p,.receive q]

theorem closed (xs : List (Packet × Packet))
    (h : ∀ z ∈ xs, Valid z.1 ∧ Valid z.2) :
    run none (events xs) = some none ↔ ∀ z ∈ xs, z.1 = z.2 := by
  induction xs with
  | nil => simp [run,events]
  | cons z xs ih =>
    rcases z with ⟨p,q⟩
    obtain ⟨a,b⟩ := h (p,q) (by simp)
    have tail := ih fun z hz => h z (by simp [hz])
    change run none (.offer p :: .receive q :: events xs) = some none ↔ _
    rw [pair a b]
    simp [identity a b,tail]

-- Compare the parsed packets, keeping a pending event across a cut.
private def plain := CheckedFrame.wrap [181,238,156,114,1,1,2,2,0,6,0,0,2,0,1,1,0,0]
private def alternate := CheckedFrame.wrap [181,238,156,114,25,1,2,2,2,6,0,0,2,0,1,1,0,0]
private def indexed := CheckedFrame.wrap [181,238,156,114,161,1,2,2,0,6,0,0,9,13,2,0,1,1,0,0]

private def trial (f : Packet → Packet → Packet → Option State) : Nat :=
  match readChecked plain, readChecked alternate, readChecked indexed with
  | some (p,[]), some (q,[]), some (r,[]) =>
    match f p q r with
    | none => 0
    | some none => 1
    | some (some _) => 2
  | _,_,_ => 3

#guard trial (fun p q _ => run none [.offer p,.receive q]) == 1
#guard trial (fun p _ r => run none [.offer p,.receive r]) == 0
#guard trial (fun p _ _ => run none [.receive p]) == 0
#guard trial (fun p q _ => run none [.offer p,.offer q]) == 0
#guard trial (fun p q _ => run none [.offer p,.receive q,.receive p]) == 0
#guard trial (fun p _ _ => run none [.offer p]) == 2
#guard trial (fun p q _ => run none (events [(p,q),(p,q)])) == 1
#guard trial (fun p q _ => (run none [.offer p]).bind fun t => run t [.receive q]) == 1

end Cells.SharedGraph.Multiple.Handoff
#print axioms Cells.SharedGraph.Multiple.Handoff.unique
#print axioms Cells.SharedGraph.Multiple.Handoff.identity
#print axioms Cells.SharedGraph.Multiple.Handoff.consume
#print axioms Cells.SharedGraph.Multiple.Handoff.split
#print axioms Cells.SharedGraph.Multiple.Handoff.once
#print axioms Cells.SharedGraph.Multiple.Handoff.pair
#print axioms Cells.SharedGraph.Multiple.Handoff.closed
