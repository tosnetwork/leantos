import Frontier
namespace PairedHistory.Readback
open Effects

-- Restrict a possibly repeated traversal to the first visit of each old live label.
def takeOnce (q : List String) : List String → List String
  | [] => []
  | m::ms =>
      if m ∈ q then m :: takeOnce (q.filter (· != m)) ms
      else takeOnce q ms

theorem visits (q stream : List String) (m : String) :
    m ∈ takeOnce q stream ↔ m ∈ q ∧ m ∈ stream := by
  induction stream generalizing q with
  | nil => simp [takeOnce]
  | cons x xs ih =>
    by_cases h : x ∈ q <;> by_cases e : m = x <;> simp_all [takeOnce]

theorem uniqueVisits (q stream : List String) : (takeOnce q stream).Nodup := by
  induction stream generalizing q with
  | nil => simp [takeOnce]
  | cons x xs ih =>
    simp only [takeOnce]
    split
    · simp [visits,ih]
    · exact ih q

def linked (src : Source) (txs : List Tx) (labels : List String) :=
  labels.flatMap (fun m => payments src m txs)

theorem linkedLen {src txs} {labels : List String}
    (h : ∀ m ∈ labels, (payments src m txs).length = 1) :
    (linked src txs labels).length = labels.length := by
  induction labels with
  | nil => rfl
  | cons a l ih =>
    change (payments src a txs ++ linked src txs l).length = l.length + 1
    rw [List.length_append,h a (by simp),ih (fun x hx => h x (by simp [hx])),Nat.add_comm]

variable {book x c r ys changes last} {send : Events} {src : Source}
  {q q' stream : List String}
  (start : readPair book x = some (c,r))
  (ok : collect book x r ys = some (changes,last))
  (before : agrees send (credited src) c q = true)
  (after : agrees send (credited src) last q' = true)
  (seen : ∀ m ∈ q, m ∈ stream ↔ m ∈ changes.flatMap (credited src))
include start ok before after seen

theorem scheduled :
    (takeOnce q stream).Perm (waiting q q') := by
  have a := (agreesIff _ _ _ _).mp before
  have b := (agreesIff _ _ _ _).mp after
  apply (List.perm_ext_iff_of_nodup (uniqueVisits _ _) (a.1.filter _)).mpr
  intro m
  rw [visits]
  by_cases v : m ∈ q
  · simp [v,seen m v,removedIffPaid start ok a b v,-List.mem_flatMap]
  · simp [v]

theorem scheduleCost (p : Block → Bool) (once : (last.flatMap (credited src)).Nodup) :
    let tx := additions p c last
    let rows := linked src tx (takeOnce q stream)
    let old := linked src tx (waiting q q')
    rows.Perm old ∧ rows.length = (waiting q q').length ∧
      (rows.map Prod.snd).sum = (old.map Prod.snd).sum := by
  have ord := scheduled start ok before after seen
  have perm := ord.flatMap_right (fun m => payments src m (additions p c last))
  refine ⟨perm,perm.length_eq.trans (linkedLen ?_),(perm.map Prod.snd).sum_nat⟩
  intro m hm
  simp [waiting] at hm
  obtain ⟨tx,_,e,_⟩ := receipt start ok p src send q q' before after once hm.1 hm.2
  simp [e]

omit start ok before after seen in
theorem admitPerm {emit accept h a b} (ok : agrees emit accept h a = true)
    (perm : a.Perm b) : agrees emit accept h b = true := by
  obtain ⟨nd,mem⟩ := (agreesIff _ _ _ _).mp ok
  exact (agreesIff _ _ _ _).mpr ⟨perm.nodup nd,fun i => perm.mem_iff.symm.trans (mem i)⟩

#print axioms visits
#print axioms uniqueVisits
#print axioms linkedLen
#print axioms scheduled
#print axioms scheduleCost
#print axioms admitPerm
end PairedHistory.Readback

namespace PairedHistory.Readback
open Effects
theorem unordered {sent paid physical : List String} {skip : String → Bool}
    (unique : sent.Nodup) (once : paid.Nodup) (origin : paid ⊆ sent)
    (localCheck : ∀ m ∈ physical, skip m = paid.contains m)
    (nd : (live skip physical).Nodup) (sub : live skip physical ⊆ sent)
    (balance : (live skip physical).length + paid.length = sent.length) :
    (live skip physical).Perm (waiting sent paid) := by
  obtain ⟨nodup,mem⟩ := partition sent paid unique once origin
  have p : (waiting sent paid ++ paid).Perm sent := by
    apply (List.perm_ext_iff_of_nodup nodup unique).mpr
    simpa only [List.mem_append] using fun i => (mem i).symm
  have incl : live skip physical ⊆ waiting sent paid := by
    intro m hm
    obtain ⟨present,kept⟩ := List.mem_filter.mp hm
    rw [localCheck m present] at kept
    exact List.mem_filter.mpr ⟨sub hm,kept⟩
  apply (List.perm_ext_iff_of_nodup nd (unique.filter _)).mpr
  intro m
  refine ⟨fun hm => incl hm,fun h => ?_⟩
  apply Classical.byContradiction
  intro missing
  have larger := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨missing,nd⟩)
    (List.cons_subset.mpr ⟨h,incl⟩)
  have len := p.length_eq
  rw [List.length_append] at len
  unfold waiting at len
  rw [List.length_cons] at larger
  omega
#print axioms unordered
end PairedHistory.Readback

namespace PairedHistory.Readback
open Effects
theorem resume (q u v : List String) :
    takeOnce q (u ++ v) = takeOnce q u ++ takeOnce (waiting q u) v := by
  induction u generalizing q with
  | nil => simp [takeOnce,waiting,List.filter_eq_self.mpr]
  | cons x xs ih =>
    have drop : waiting q (x::xs) = waiting (q.filter (· != x)) xs := by
      simp [waiting,List.filter_filter,Bool.not_or,Bool.and_comm]
      apply List.filter_congr
      intro i _
      by_cases eq : i=x <;> simp [eq]
    by_cases h : x ∈ q
    · simp only [List.cons_append,takeOnce,ite_true,h,drop,ih]
    · have fixed : q.filter (· != x) = q := by
        apply List.filter_eq_self.mpr
        intro m hm
        have ne : m ≠ x := fun eq => h (eq ▸ hm)
        simp [ne]
      simp only [List.cons_append,takeOnce,ite_false,h,drop,fixed,ih]
#print axioms resume
end PairedHistory.Readback

namespace PairedHistory.Readback.Example
open Effects

-- One receipt predates the snapshot. Two payments arrive later in reverse
-- queue order. Revisiting a label across the cut must not pay it again.
private def first : Block :=
  ⟨(1,0,1,"start"),[("old",7)],["c"],["a","c","b"]⟩
private def second : Block :=
  ⟨(2,1,1,"end"),[("two",0),("one",33)],["b","a"],[]⟩
private def catalog := [first,second]
private def sent : Events := fun b => if b.id.1 = 1 then ["a","b","c"] else []
private def source : Source
  | "old" => some "c"
  | "two" => some "b"
  | "one" => some "a"
  | _ => none

private def snapshot (n : Nat) : Pair :=
  let h := through catalog n
  ⟨0,0,n,n,n,n,n,n,h.map (fun b => (b.id,2^22)),h.map (fun b => (b.id,2^10))⟩

private def old := ["a","b"]
private def stream := ["b","c","b","a"]
private def pick (b : Block) := b.id.2.1 == 0

#guard check ["a","b","c"] ["c"] first.queued (· == "c")
#guard !check ["a","b","c"] ["c"] first.queued (fun _ => false)
#guard !check ["a","b","c"] ["c"] ["a","c"] (· == "c")
#guard !check ["a","b","c"] ["c"] ["a","a"] (· == "c")
#guard !check ["a","b","c"] ["c","c"] ["a"] (· == "c")
#guard !check ["a","b","c"] ["c"] ["b","a"] (· == "c")
#guard agrees sent (credited source) [first] ["b","a"]
#guard takeOnce old stream = ["b","a"]
#guard takeOnce (waiting old ["b","c"]) ["b","a"] = ["a"]
#guard payments source "c" (additions pick [first] catalog) = []
#guard linked source (additions pick [first] catalog) (takeOnce old stream) =
  [("two",0),("one",33)]
#guard linked source (additions pick [first] catalog) old = [("one",33),("two",0)]

-- Exercise the full preconditions, including an unchanged first read.
example :
    let tx := additions pick [first] catalog
    let rows := linked source tx (takeOnce old stream)
    let prior := linked source tx (waiting old [])
    rows.Perm prior ∧ rows.length = (waiting old []).length ∧
      (rows.map Prod.snd).sum = (prior.map Prod.snd).sum := by
  apply scheduleCost (book := catalog) (x := snapshot 1) (r := [first])
    (ys := [snapshot 1,snapshot 2]) (changes := [second]) (send := sent)
  all_goals decide

end PairedHistory.Readback.Example
