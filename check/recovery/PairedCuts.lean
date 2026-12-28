import ArchiveTips

namespace PairedHistory.Readback.Inclusion.PairedCuts
open ArchiveTips (Ref Declaration)
open FeePool

abbrev Shard := Entry × Ref

-- Each shard row names a master block already available at the cut.
def scan (base old : Tip) (masters shards : List Ref)
    (ms : List Declaration) (ss : List Shard) :=
  if masters.map Prod.fst = base :: ms.map (fun m => tip m.1.1.next) ∧
      (masters.map (fun r => r.1.1)).Nodup ∧ (∀ s ∈ ss, s.2 ∈ masters) then
    ArchiveTips.scan old shards ms (ss.map Prod.fst)
  else none

variable {base old : Tip} {masters shards : List Ref} {ms ns : List Declaration}
  {ss fresh : List Shard} {pending rest : List Entry}

theorem references (ok : scan base old masters shards ms ss = some pending) :
    masters.map Prod.fst = base :: ms.map (fun m => tip m.1.1.next) ∧
    (masters.map (fun r => r.1.1)).Nodup ∧ (∀ s ∈ ss, s.2 ∈ masters) ∧
    (∀ m ∈ ms, ArchiveTips.reference m ∈ shards) := by
  unfold scan at ok
  split at ok
  · rename_i h
    exact ⟨h.1,h.2.1,h.2.2,(ArchiveTips.labels ok).2.2⟩
  contradiction

theorem project (ok : scan base old masters shards ms ss = some pending) :
    ArchiveTips.scan old shards ms (ss.map Prod.fst) = some pending := by
  unfold scan at ok
  split at ok
  · exact ok
  contradiction

theorem bounds {a b : Point} {xs : List Entry} (ok : walk a xs = some b) :
    a.height ≤ b.height ∧ ∀ e ∈ xs, a.height < e.next.height ∧ e.next.height ≤ b.height := by
  induction xs generalizing a with
  | nil => have h : a = b := Option.some.inj ok; simp [h]
  | cons x xs ih =>
    rw [walk,List.foldlM_cons] at ok
    obtain ⟨u,h,t⟩ := Option.bind_eq_some_iff.mp ok
    unfold follow at h
    split at h
    · rename_i valid
      cases h
      obtain ⟨le,tail⟩ := ih t
      have step := valid.2.1
      refine ⟨by omega,?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | mem
      · exact ⟨by omega,le⟩
      · have both := tail e mem
        omega
    contradiction

theorem separation {a b c : Point}
    (opening : scan base (tip a) masters shards ms ss = some pending)
    (before : walk a (ss.map Prod.fst) = some b)
    (after : walk b (fresh.map Prod.fst) = some c) :
    ∀ m ∈ ms, ∀ e ∈ fresh.map Prod.fst, m.1.2.1 < e.next.height := by
  intro m hm e he
  obtain ⟨eq,_,all⟩ := ArchiveTips.labels (project opening)
  have mem := List.mem_map_of_mem (f := Prod.fst) (all m hm)
  rw [eq] at mem
  apply Nat.lt_of_le_of_lt _ ((bounds after).2 e he).1
  rcases List.mem_cons.mp mem with h | h
  · exact Nat.le_trans (Nat.le_of_eq (congrArg Prod.fst h)) (bounds before).1
  · obtain ⟨x,hx,h⟩ := List.mem_map.mp h
    exact Nat.le_trans (Nat.le_of_eq (congrArg Prod.fst h).symm) ((bounds before).2 x hx).2

theorem interval {a b c : Point} {dm ds : List Ref}
    (opening : scan base (tip a) masters shards ms ss = some pending)
    (closing : scan base (tip a) (masters ++ dm) (shards ++ ds) (ms ++ ns) (ss ++ fresh) =
      some rest)
    (before : walk a (ss.map Prod.fst) = some b)
    (after : walk b (fresh.map Prod.fst) = some c) :
    batches (ns.map Prod.fst) (pending ++ fresh.map Prod.fst) = some rest := by
  have last := project closing
  rw [List.map_append] at last
  exact ArchiveTips.interval (project opening) last (separation opening before after)

private def p : Point := ⟨0,"a","s",0,0⟩
private def row : Entry := ⟨p,⟨1,"b","t",0,0⟩,0,0,⟨[],0,0,0,0,0,0,0⟩,[],[]⟩
private def test (back : Ref) :=
  scan (tip p) (tip p) [(tip p,"mc")] [(tip p,"wc"),(tip row.next,"w1")] [] [(row,back)]
#guard test (tip p,"mc") == some [row]
#guard (test (tip p,"wc")).isNone
#guard (test ((0,"c"),"mc")).isNone
#guard (test (tip row.next,"m1")).isNone
#guard (scan (tip p) (tip p) [] [(tip p,"wc")] [] []).isNone

#print axioms references
#print axioms project
#print axioms bounds
#print axioms separation
#print axioms interval
end PairedHistory.Readback.Inclusion.PairedCuts
