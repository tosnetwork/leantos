import TransitBalance

namespace PairedHistory.Readback.Inclusion.QueueCleanup
open QueueValue (Delta Parcel State linked total)
open FeePool

variable {bits : Nat} {xs ys : List Delta} {s t a b : State}

-- Count full parcels, including the envelope and the remaining fee.
-- This keeps multiplicities even when amounts or message labels agree.
theorem physical (ok : ∀ d ∈ xs, QueueValue.test bits d = true)
    (path : linked s xs t) :
    (s.2 ++ xs.flatMap Delta.sent).Perm (t.2 ++ xs.flatMap Delta.removed) := by
  induction xs generalizing s with
  | nil => simp [linked] at path; subst s; exact List.Perm.refl _
  | cons d ds ih =>
    obtain ⟨rfl,rest⟩ := path
    rw [List.forall_mem_cons] at ok
    have first := QueueValue.queue ok.1
    have tail := ih ok.2 rest
    rw [List.perm_iff_count] at first tail ⊢
    intro p
    specialize first p
    specialize tail p
    simp only [List.count_append,List.flatMap_cons] at *
    omega

theorem paired (ok : ∀ d ∈ xs ++ ys, QueueValue.test bits d = true)
    (left : linked s xs t) (right : linked a ys b) :
    (s.2 ++ a.2 ++ (xs ++ ys).flatMap Delta.sent).Perm
      (t.2 ++ b.2 ++ (xs ++ ys).flatMap Delta.removed) := by
  have l := physical (bits:=bits) (fun d h => ok d (List.mem_append_left _ h)) left
  have r := physical (bits:=bits) (fun d h => ok d (List.mem_append_right _ h)) right
  rw [List.perm_iff_count] at l r ⊢
  intro p
  specialize l p
  specialize r p
  simp only [List.flatMap_append,List.count_append] at *
  omega

-- The opening stale set plus deliveries is partitioned into entries still
-- awaiting removal and entries removed during this interval.
abbrev cleanup (old new : List Parcel) (ds : List Delta) :=
  (old ++ ds.flatMap Delta.finals).Perm (new ++ ds.flatMap Delta.removed)

variable {start finish old new : List Parcel}

theorem matching (ok : ∀ d ∈ xs ++ ys, QueueValue.test bits d = true)
    (left : linked s xs t) (right : linked a ys b)
    (initial : (s.2 ++ a.2).Perm (start ++ old))
    (final : (t.2 ++ b.2).Perm (finish ++ new)) :
    cleanup old new (xs ++ ys) ↔
      (start ++ (xs ++ ys).flatMap Delta.sent).Perm
        (finish ++ (xs ++ ys).flatMap Delta.finals) := by
  have all := paired ok left right
  unfold cleanup
  rw [List.perm_iff_count] at initial final all
  rw [List.perm_iff_count,List.perm_iff_count]
  constructor <;> intro h p <;> specialize h p <;> specialize initial p <;>
    specialize final p <;> specialize all p <;> simp only [List.count_append] at * <;> omega

theorem corrected {ms : List Main} {ss rest : List Entry}
    (master : ValueFlow.run bits s.1 (ms.map Prod.fst) = some t.1)
    (shard : ValueFlow.run bits a.1 ss = some b.1)
    (paid : batches ms ss = some rest)
    (rows : (xs ++ ys).map Delta.entry = ms.map Prod.fst ++ ss)
    (ok : ∀ d ∈ xs ++ ys, QueueValue.test bits d = true)
    (left : linked s xs t) (right : linked a ys b)
    (initial : (s.2 ++ a.2).Perm (start ++ old))
    (final : (t.2 ++ b.2).Perm (finish ++ new))
    (retired : cleanup old new (xs ++ ys)) :
    value t.1 + b.1.accounts + total (t.2 ++ b.2) + gross rest + total old =
      value s.1 + a.1.accounts + total (s.2 ++ a.2) + total new +
      ((ms.map Prod.fst).map created).sum + (ss.map created).sum +
      (ss.map imported).sum + (ss.map recovered).sum := by
  have transit := TransitBalance.parcels ok ((matching ok left right initial final).mp retired)
  rw [rows] at transit
  have h := TransitBalance.balance master shard paid transit
  rw [QueueValue.amount final,QueueValue.amount initial]
  simp only [total,List.map_append,List.sum_append] at h ⊢
  omega

theorem resume {mid : List Parcel} (first : cleanup old mid xs) :
    cleanup mid new ys ↔ cleanup old new (xs ++ ys) := by
  unfold cleanup at *
  rw [List.perm_iff_count] at first
  rw [List.perm_iff_count,List.perm_iff_count]
  constructor <;> intro h p <;> specialize first p <;> specialize h p <;>
    simp only [List.flatMap_append,List.count_append] at * <;> omega

private def msg : Parcel := ⟨"m","env",8,2,1⟩
private def point : Point := ⟨0,"a","x",0,0⟩
private def row : Entry := ⟨point,⟨1,"b","y",0,0⟩,0,0,⟨[],0,0,0,0,0,0,0⟩,[],[]⟩
private def remove : Delta := ⟨row,[msg],[],[],[],[msg],[],[],0⟩

#guard QueueValue.test 120 remove
#guard decide (cleanup [msg] [] [remove])
#guard !decide (cleanup [msg,msg] [] [remove])
#guard !decide (cleanup [{msg with remaining := 1}] [] [remove])
#guard !decide (cleanup [{msg with env := "other"}] [] [remove])

#print axioms physical
#print axioms paired
#print axioms matching
#print axioms corrected
#print axioms resume
end PairedHistory.Readback.Inclusion.QueueCleanup
