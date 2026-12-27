import PairedEffects

namespace PairedHistory.Readback
open Effects

abbrev Tx := String × Nat
abbrev Source := String → Option String

def ledger (h : History) := h.flatMap Block.tx
def visit (p : Block → Bool) (h : History) := ledger (h.filter p)
def service (p : Block → Bool) (h : History) :=
  visit p h ++ visit (fun b => !p b) h

-- A later query inserts new records in both partitions.
def suffix (p : Block → Bool) (a b : History) :=
  (visit p b).drop (visit p a).length
def additions (p : Block → Bool) (a b : History) :=
  suffix p a b ++ suffix (fun i => !p i) a b

def credited (src : Source) (b : Block) :=
  b.tx.filterMap (fun t => src t.1)
def payments (src : Source) (m : String) (tx : List Tx) :=
  tx.filter (fun t => src t.1 == some m)

theorem regroup (p : Block → Bool) (h : History) : (service p h).Perm (ledger h) := by
  simpa [service,visit,ledger] using (List.filter_append_perm p h).flatMap_right Block.tx

theorem countPayments (src : Source) (m : String) (h : History) :
    (payments src m (ledger h)).length = (h.flatMap (credited src)).count m := by
  have count (tx : List Tx) :
      (payments src m tx).length = (tx.filterMap (fun t => src t.1)).count m := by
    induction tx with
    | nil => simp [payments]
    | cons t ts ih =>
      cases e : src t.1 with
      | none => simp [payments,e] at ih ⊢; exact ih
      | some u =>
        by_cases eq : u = m
        · subst u; simp [payments,e] at ih ⊢; exact ih
        · simp [payments,e,eq] at ih ⊢;exact ih
  rw [count,ledger,List.filterMap_flatMap]
  rfl

variable {book x c r ys changes last}
    (start : readPair book x = some (c,r))
    (ok : collect book x r ys = some (changes,last))
include start ok

theorem segment (p : Block → Bool) :
    visit p last = visit p c ++ visit p changes ∧
    additions p c last = service p changes ∧
    (additions p c last).Perm (ledger changes) := by
  have split (f : Block → Bool) : visit f last = visit f c ++ visit f changes := by
    rw [← (trace start ok).1]
    simp [visit,ledger]
  have add : additions p c last = service p changes := by
    simp only [additions,suffix,split,service,List.drop_left]
  exact ⟨split p,add,add.symm ▸ regroup p changes⟩

theorem unchanged (p : Block → Bool) (id : String)
    (seen : id ∈ (service p c).map Prod.fst)
    (unique : ((ledger last).map Prod.fst).Nodup) :
    id ∉ (additions p c last).map Prod.fst ∧
    ((service p last).map Prod.fst).count id = 1 := by
  have earlier := ((regroup p c).map Prod.fst).mem_iff.mp seen
  rw [← (trace start ok).1] at unique
  simp only [ledger,List.flatMap_append,List.map_append] at unique
  constructor
  · intro now
    exact (List.nodup_append.mp unique).2.2 id earlier id
      ((((segment start ok p).2.2).map Prod.fst).mem_iff.mp now) rfl
  · rw [((regroup p last).map Prod.fst).count_eq,← (trace start ok).1]
    simp only [ledger,List.flatMap_append,List.map_append]
    exact unique.count_of_mem (List.mem_append_left _ earlier)

theorem receipt (p : Block → Bool) (src : Source) (send : Events) (q q' : List String)
    (before : agrees send (credited src) c q = true)
    (after : agrees send (credited src) last q' = true)
    (unique : (last.flatMap (credited src)).Nodup)
    {m : String} (queued : m ∈ q) (gone : m ∉ q') :
    ∃ tx : Tx, payments src m (service p c) = [] ∧
      payments src m (additions p c last) = [tx] ∧
      payments src m (service p last) = [tx] ∧ src tx.1 = some m := by
  have b := (agreesIff _ _ _ _).mp before
  have e := (agreesIff _ _ _ _).mp after
  have paid := (removedIffPaid start ok b e queued).mp gone
  have absent := (b.2 m).mp queued
  simp [outstanding,waiting,-List.mem_flatMap] at absent
  have zero : payments src m (ledger c) = [] := by
    rw [← List.length_eq_zero_iff,countPayments,List.count_eq_zero];exact absent.2
  rw [← (trace start ok).1,List.flatMap_append] at unique
  have one : (payments src m (ledger changes)).length = 1 := by
    rw [countPayments]; exact (List.nodup_append.mp unique).2.1.count_of_mem paid
  obtain ⟨tx,sing⟩ := List.length_eq_one_iff.mp one
  have full : payments src m (ledger last) = [tx] := by
    rw [← (trace start ok).1]
    unfold payments ledger at zero sing ⊢
    rw [List.flatMap_append,List.filter_append,zero,sing,List.nil_append]
  have hit : tx ∈ payments src m (ledger changes) := by simp [sing]
  refine ⟨tx,?_,?_,?_,eq_of_beq (List.mem_filter.mp hit).2⟩
  · apply List.perm_nil.mp
    rw [←zero];exact (regroup p c).filter _
  · apply List.perm_singleton.mp
    rw [←sing];exact (segment start ok p).2.2.filter _
  · apply List.perm_singleton.mp
    rw [←full];exact (regroup p last).filter _

theorem settled (p : Block → Bool) (src : Source) (m : String)
    (unique : (last.flatMap (credited src)).Nodup)
    (done : m ∈ c.flatMap (credited src)) :
    payments src m (additions p c last) = [] ∧
    ∃ tx, payments src m (service p c) = [tx] ∧ payments src m (service p last) = [tx] := by
  rw [← (trace start ok).1,List.flatMap_append] at unique
  obtain ⟨prev,_,dis⟩ := List.nodup_append.mp unique
  have zero : payments src m (ledger changes) = [] := by
    rw [←List.length_eq_zero_iff,countPayments,List.count_eq_zero]
    exact fun h => dis m done m h rfl
  have one : (payments src m (ledger c)).length = 1 := by
    rw [countPayments];exact prev.count_of_mem done
  obtain ⟨t,sing⟩ := List.length_eq_one_iff.mp one
  have full : payments src m (ledger last) = [t] := by
    rw [← (trace start ok).1]
    unfold payments ledger at zero sing ⊢
    rw [List.flatMap_append,List.filter_append,zero,sing,List.append_nil]
  refine ⟨?_,t,?_,?_⟩
  · apply List.perm_nil.mp
    rw [←zero];exact (segment start ok p).2.2.filter _
  · apply List.perm_singleton.mp
    rw [←sing];exact (regroup p c).filter _
  · apply List.perm_singleton.mp
    rw [←full];exact (regroup p last).filter _

#print axioms settled
#print axioms regroup
#print axioms countPayments
#print axioms segment
#print axioms unchanged
#print axioms receipt
end PairedHistory.Readback
