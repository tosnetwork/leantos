import ImportCut

namespace PairedHistory.Readback.Inclusion.ArchiveTips
open FeePool

-- Each anchor or shard row contributes one (height, root, file hash)
-- reference. A master declaration carries its own file hash.
abbrev Ref := Tip × String
abbrev Declaration := Main × String

def reference (m : Declaration) : Ref := (m.1.2,m.2)

def scan (old : Tip) (archive : List Ref) (ms : List Declaration) (ss : List Entry) :=
  if archive.map Prod.fst = old :: ss.map (fun e => tip e.next) ∧
      (archive.map (fun r => r.1.1)).Nodup ∧
      (∀ m ∈ ms, reference m ∈ archive) then
    ImportCut.scan old (ms.map Prod.fst) ss
  else none

variable {old : Tip} {archive : List Ref} {ms ns : List Declaration}
  {ss pending rest : List Entry}

theorem labels (ok : scan old archive ms ss = some pending) :
    archive.map Prod.fst = old :: ss.map (fun e => tip e.next) ∧
    (archive.map (fun r => r.1.1)).Nodup ∧
    ∀ m ∈ ms, reference m ∈ archive := by
  unfold scan at ok
  split at ok
  · assumption
  contradiction

private theorem unique {a b : Ref} (nd : (archive.map (fun r => r.1.1)).Nodup)
    (x : a ∈ archive) (y : b ∈ archive) (h : a.1.1 = b.1.1) : a = b := by
  induction archive with
  | nil => contradiction
  | cons z zs ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp x with rfl | hx <;> rcases List.mem_cons.mp y with rfl | y
    · rfl
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,y,h.symm⟩))
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,hx,h⟩))
    · exact ih nd.2 hx y

theorem identity (ok : scan old archive ms ss = some pending)
    {m : Declaration} (declared : m ∈ ms) {r : Ref} (stored : r ∈ archive)
    (height : m.1.2.1 = r.1.1) : m.1.2.2 = r.1.2 ∧ m.2 = r.2 := by
  obtain ⟨_,nd,all⟩ := labels ok
  have eq := unique nd (all m declared) stored height
  exact ⟨congrArg (fun p : Ref => p.1.2) eq,congrArg Prod.snd eq⟩

theorem project (ok : scan old archive ms ss = some pending) :
    ImportCut.scan old (ms.map Prod.fst) ss = some pending := by
  unfold scan at ok
  split at ok
  · exact ok
  contradiction

-- Require the closing archive to extend the exact opening references.
theorem interval {extra : List Ref} {fresh : List Entry}
    (opening : scan old archive ms ss = some pending)
    (closing : scan old (archive ++ extra) (ms ++ ns) (ss ++ fresh) = some rest)
    (high : ∀ m ∈ ms, ∀ e ∈ fresh, m.1.2.1 < e.next.height) :
    batches (ns.map Prod.fst) (pending ++ fresh) = some rest := by
  have endScan := project closing
  rw [List.map_append] at endScan
  apply ImportCut.interval (project opening) endScan
  intro m hm
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
  exact high d hd

private def p : Point := ⟨0,"a","s",0,0⟩
private def row : Entry := ⟨p,⟨1,"b","t",0,0⟩,0,0,⟨[],0,0,0,0,0,0,0⟩,[],[]⟩
private def refs : List Ref := [(tip p,"first"),(tip row.next,"next")]
#guard scan (tip p) refs [((row,tip p),"first")] [row] == some [row]
#guard scan (tip p) refs [((row,tip row.next),"next")] [row] == some []
#guard (scan (tip p) refs [((row,tip p),"repacked")] [row]).isNone
#guard (scan (tip p) refs [((row,tip row.next),"first")] [row]).isNone
#guard (scan (tip p) refs.reverse [] [row]).isNone
#guard (scan (tip p) (refs ++ [refs.getLast!]) [] [row,row]).isNone

#print axioms labels
#print axioms identity
#print axioms project
#print axioms interval
end PairedHistory.Readback.Inclusion.ArchiveTips
