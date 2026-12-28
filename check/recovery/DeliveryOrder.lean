import QueueCleanup

namespace PairedHistory.Readback.Inclusion.DeliveryOrder
open QueueValue (Parcel Delta State linked total)
open QueueCleanup (cleanup)
open FeePool

-- At one cut of a history starting with empty queues, a removal must
-- already have a delivery. Compare full parcels, including remaining fees.
def audit (sent paid gone : List Parcel) : Bool :=
  decide (sent.map Parcel.msg).Nodup && decide paid.Nodup &&
  paid.all (fun p => sent.contains p) && gone.all (fun p => paid.contains p)

def stale (queue paid : List Parcel) := queue.filter (fun p => paid.contains p)
def live (queue paid : List Parcel) := queue.filter (fun p => !paid.contains p)

theorem partition (queue paid : List Parcel) :
    queue.Perm (live queue paid ++ stale queue paid) := by
  exact (List.filter_append_perm (fun p => paid.contains p) queue).symm.trans
    List.perm_append_comm

private theorem once {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (h : xs.Nodup) (p : α) : xs.count p ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    by_cases eq : x = p
    · subst x; simp [List.count_eq_zero_of_not_mem a]
    · simpa [List.count_cons,eq] using ih b

theorem classify {sent paid gone queue : List Parcel}
    (checked : audit sent paid gone = true)
    (physical : sent.Perm (queue ++ gone)) :
    paid.Perm (stale queue paid ++ gone) := by
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at checked
  obtain ⟨⟨⟨unique,nd⟩,sentAll⟩,goneAll⟩ := checked
  have nodup : sent.Nodup := by
    clear physical sentAll
    induction sent with
    | nil => simp
    | cons p xs ih =>
      simp only [List.map_cons,List.nodup_cons] at unique
      exact List.nodup_cons.mpr ⟨fun m => unique.1 (List.mem_map_of_mem m),ih unique.2⟩
  rw [List.perm_iff_count] at physical ⊢
  intro p
  specialize physical p
  rw [List.count_append] at physical ⊢
  by_cases h : p ∈ paid
  · have a := List.count_pos_iff.mpr h
    have b := List.count_pos_iff.mpr (sentAll p h)
    have c := once nd p
    have d := once nodup p
    rw [stale,List.count_filter (show paid.contains p = true from List.contains_iff_mem.mpr h)]
    omega
  · have no : p ∉ stale queue paid := by
      simp [stale,h]
    have missing : p ∉ gone := fun m => h (goneAll p m)
    simp [List.count_eq_zero_of_not_mem h,List.count_eq_zero_of_not_mem no,
      List.count_eq_zero_of_not_mem missing]

variable {bits : Nat} {xs ys : List Delta} {s t a b : State}

def check (ds : List Delta) :=
  audit (ds.flatMap Delta.sent) (ds.flatMap Delta.finals) (ds.flatMap Delta.removed)

theorem cleanupAt (ok : ∀ d ∈ xs ++ ys, QueueValue.test bits d = true)
    (left : linked s xs t) (right : linked a ys b) (empty : s.2 ++ a.2 = [])
    (accepted : check (xs ++ ys) = true) :
    cleanup [] (stale (t.2 ++ b.2) ((xs ++ ys).flatMap Delta.finals)) (xs ++ ys) := by
  have p := QueueCleanup.paired ok left right
  rw [empty,List.nil_append] at p
  exact classify accepted p

theorem accounting {ms : List Main} {ss rest : List Entry}
    (master : ValueFlow.run bits s.1 (ms.map Prod.fst) = some t.1)
    (shard : ValueFlow.run bits a.1 ss = some b.1)
    (paid : batches ms ss = some rest)
    (rows : (xs ++ ys).map Delta.entry = ms.map Prod.fst ++ ss)
    (ok : ∀ d ∈ xs ++ ys, QueueValue.test bits d = true)
    (left : linked s xs t) (right : linked a ys b) (empty : s.2 ++ a.2 = [])
    (accepted : check (xs ++ ys) = true) :
    value t.1 + b.1.accounts + total (t.2 ++ b.2) + gross rest =
      value s.1 + a.1.accounts +
      total (stale (t.2 ++ b.2) ((xs ++ ys).flatMap Delta.finals)) +
      ((ms.map Prod.fst).map created).sum + (ss.map created).sum +
      (ss.map imported).sum + (ss.map recovered).sum := by
  have initial : (s.2 ++ a.2).Perm ([] ++ ([] : List Parcel)) := by rw [empty];exact .nil
  have h := QueueCleanup.corrected master shard paid rows ok left right initial
    (partition _ _) (cleanupAt ok left right empty accepted)
  rw [empty] at h
  simpa [total] using h

-- Caller supplies a chronological interleaving for this stronger audit.
def everyCut (ds : List Delta) :=
  (List.range (ds.length + 1)).all fun i => check (ds.take i)

theorem cuts (xs ys : List Delta) (ok : everyCut (xs ++ ys) = true) :
    check xs = true := by
  have h := List.all_eq_true.mp ok xs.length (by simp; omega)
  simpa using h

private def p : Parcel := ⟨"m","envelope",10,2,1⟩
#guard audit [p] [p] []
#guard audit [p] [p] [p]
#guard !audit [p] [] [p]
#guard !audit [p] [p,p] []
#guard !audit [p] [{p with env := "other"}] []
#guard !audit [p,{p with remaining := 1}] [] []

#print axioms partition
#print axioms classify
#print axioms cleanupAt
#print axioms accounting
#print axioms cuts
end PairedHistory.Readback.Inclusion.DeliveryOrder
