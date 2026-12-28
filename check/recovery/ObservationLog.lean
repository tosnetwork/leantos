import ReplayProgress

namespace PairedHistory.Readback.Inclusion.ObservationLog
open QueueValue (State Delta)
open BatchEndpoints ReplayProgress

-- Check the snapshot once. Even an older record must match the history.
def verify (bits : Nat) (s : State) (xs : List Delta) (log : List Observation)
    (a : List Bool) (t : State) :=
  if !log.isEmpty && log.all (fun o => seen bits s xs o && decide (o.1 ≤ t.1.height))
  then SnapshotCheck.confirm bits s xs a t
  else none

variable {bits : Nat} {s t : State} {xs rest : List Delta}
  {a : List Bool} {log other : List Observation} {n : Nat} {x y : String}

theorem accepted :
    verify bits s xs log a t = some rest ↔
      log ≠ [] ∧ ∀ o ∈ log, check bits s xs o a t = some rest := by
  simp only [verify,ReplayProgress.accepted]
  split
  · rename_i h
    simp at h
    constructor
    · exact fun ok => ⟨h.1,fun o ho => ⟨(h.2 o.1 o.2 ho).1,(h.2 o.1 o.2 ho).2,ok⟩⟩
    · rintro ⟨ne,all⟩
      obtain ⟨o,ho⟩ := List.exists_mem_of_ne_nil _ ne
      exact (all o ho).2.2
  · rename_i h
    simp at h
    exact iff_of_false (by simp) (fun ⟨ne,all⟩ => by
      obtain ⟨n,r,ho,bad⟩ := h ne
      exact Nat.not_lt.mpr (all _ ho).2.1 (bad (all _ ho).1))

theorem sameMembers (eq : ∀ o, o ∈ log ↔ o ∈ other) :
    verify bits s xs log a t = some rest ↔ verify bits s xs other a t = some rest := by
  have e : log = [] ↔ other = [] := by
    simp only [List.eq_nil_iff_forall_not_mem,eq]
  simp only [accepted,eq,Ne,e]

theorem consistent (ok : verify bits s xs log a t = some rest)
    (hx : (n,x) ∈ log) (hy : (n,y) ∈ log) : x = y := by
  have f := (accepted.mp ok).2
  have h := (ReplayProgress.accepted.mp (f _ hx)).1
  have k := (ReplayProgress.accepted.mp (f _ hy)).1
  simp only [seen,beq_iff_eq] at h k
  exact congrArg Prod.snd (Option.some.inj (h.symm.trans k))

private def p : Point := ⟨8,"a","x",0,0⟩
private def q : Point := ⟨9,"b","y",0,0⟩
private def row : Entry := ⟨p,q,0,0,⟨[],0,0,0,0,0,0,0⟩,[],[]⟩
private def d : Delta := ⟨row,[],[],[],[],[],[],[],0⟩
private def trial (log : List Observation) := verify 120 (p,[]) [d] log [true,true] (q,[])
#guard (trial []).isNone
#guard (trial [(8,"x"),(9,"y")]).isSome
#guard (trial [(9,"y"),(8,"x"),(9,"y")]).isSome
#guard (trial [(8,"wrong"),(9,"y")]).isNone
#guard (trial [(8,"x"),(8,"wrong"),(9,"y")]).isNone
#guard (verify 120 (p,[]) [d] [(9,"y"),(8,"x")] [true,false] (p,[])).isNone

#print axioms accepted
#print axioms sameMembers
#print axioms consistent
end PairedHistory.Readback.Inclusion.ObservationLog
