import Idempotence

namespace Cells.SharedGraph.Multiple
open Layered (Item)
open Cells.Union (Child)
variable {h : Roots.Hash} {lim : Nat} {cs ds : List Item} {xs ys : List Child}
  {raw alt dst other rs ss : List Nat} {back dir : Bool}
  {es fs : List Replay.Event} {ts us : List Stages.Phase}

def forest (cs : List Item) (rs : List Nat) := Forest.roots (cs.map Normal.key) rs

theorem transportRun (left : decode h back lim raw = some (rs,cs,xs))
    (right : decode h dir lim alt = some (ss,ds,ys))
    (same : forest cs rs = forest ds ss)
    (table : consistent ys = true)
    (ok : run h back lim raw = some (es,ts,dst)) :
    run h dir lim alt = some (es,ts,dst) := by
  obtain ⟨g,src⟩ := keys left
  obtain ⟨d,tgt⟩ := keys right
  have eq := (Forest.sameLoad d g).mp same.symm
  have labels := sameNames g d src tgt eq
  obtain ⟨checked,write⟩ := (rawUnique left).mp ok
  refine (rawUnique right).mpr ⟨?_,(sameWriter eq).trans write⟩
  rw [checkIff] at checked ⊢
  simp only [validEvents,Bool.and_eq_true] at checked ⊢
  rw [labels,sameGraph eq,Generate.roots,eq]
  exact ⟨⟨⟨table,checked.1.1.2⟩,checked.1.2⟩,checked.2⟩

theorem runEquiv (left : decode h back lim raw = some (rs,cs,xs))
    (right : decode h dir lim alt = some (ss,ds,ys))
    (same : forest cs rs = forest ds ss)
    (a : consistent xs = true) (b : consistent ys = true) :
    run h back lim raw = run h dir lim alt := by
  cases e : run h back lim raw with
  | some v =>
    obtain ⟨_,_,_⟩ := v
    exact (transportRun left right same b e).symm
  | none =>
    cases f : run h dir lim alt with
    | none => rfl
    | some v =>
      obtain ⟨_,_,_⟩ := v
      rw [transportRun right left same.symm a f] at e
      contradiction

theorem recoverForest (bytes : Inverse.Bytes raw)
    (read : decode h back lim raw = some (rs,cs,xs))
    (ok : run h back lim raw = some (es,ts,dst)) :
    ∃ roots out table, decode h false lim dst = some (roots,out,table) ∧
      forest out roots = forest cs rs := by
  obtain ⟨out,ys,k,r,_⟩ := preserved bytes read ok
  have g := (keys read).1
  have d := (keys (r false)).1
  exact ⟨_,_,_,r false,(Forest.sameLoad d g).mpr (reload g k)⟩

theorem reflect (bytes : Inverse.Bytes raw) (bytes' : Inverse.Bytes alt)
    (left : decode h back lim raw = some (rs,cs,xs))
    (right : decode h dir lim alt = some (ss,ds,ys))
    (a : run h back lim raw = some (es,ts,dst))
    (b : run h dir lim alt = some (fs,us,dst)) :
    forest cs rs = forest ds ss := by
  obtain ⟨_,_,_,p,e⟩ := recoverForest bytes left a
  obtain ⟨_,_,_,q,f⟩ := recoverForest bytes' right b
  rw [p] at q
  cases q
  exact e.symm.trans f

theorem canonical (bytes : Inverse.Bytes raw) (bytes' : Inverse.Bytes alt)
    (left : decode h back lim raw = some (rs,cs,xs))
    (right : decode h dir lim alt = some (ss,ds,ys))
    (a : run h back lim raw = some (es,ts,dst))
    (b : run h dir lim alt = some (fs,us,other)) :
    (dst = other ↔ forest cs rs = forest ds ss) ∧
    (dst = other → es = fs ∧ ts = us) := by
  have forward : dst = other → forest cs rs = forest ds ss := by
    rintro rfl
    exact reflect bytes bytes' left right a b
  have reverse : forest cs rs = forest ds ss → es = fs ∧ ts = us ∧ dst = other := by
    intro same
    have check := (checkIff.mp ((rawUnique right).mp b).1).1
    have table := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).1
    have eq := transportRun left right same table a
    rw [b] at eq
    simpa only [Option.some.injEq,Prod.mk.injEq] using eq.symm
  exact ⟨⟨forward,fun e => (reverse e).2.2⟩,fun e =>
    ⟨(reverse (forward e)).1,(reverse (forward e)).2.1⟩⟩

def meaning (h : Roots.Hash) (back : Bool) (lim : Nat) (raw : List Nat) :=
  (decode h back lim raw).map fun (roots,items,_) => forest items roots

theorem canonicalBytes (bytes : Inverse.Bytes raw) (bytes' : Inverse.Bytes alt)
    (a : run h back lim raw = some (es,ts,dst))
    (b : run h dir lim alt = some (fs,us,other)) :
    dst = other ↔ meaning h back lim raw = meaning h dir lim alt := by
  obtain ⟨_,_,_,p,_⟩ := domain.mp ⟨_,a⟩
  obtain ⟨_,_,_,q,_⟩ := domain.mp ⟨_,b⟩
  simp only [meaning,p,q,Option.map_some,Option.some.injEq]
  exact (canonical bytes bytes' p q a b).1

theorem uniqueTrace (bytes : Inverse.Bytes raw) (bytes' : Inverse.Bytes alt)
    (a : run h back lim raw = some (es,ts,dst))
    (b : run h dir lim alt = some (fs,us,dst)) :
    es = fs ∧ ts = us := by
  obtain ⟨_,_,_,p,_⟩ := domain.mp ⟨_,a⟩
  obtain ⟨_,_,_,q,_⟩ := domain.mp ⟨_,b⟩
  exact (canonical bytes bytes' p q a b).2 rfl
end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.canonicalBytes
#print axioms Cells.SharedGraph.Multiple.uniqueTrace
#print axioms Cells.SharedGraph.Multiple.transportRun
#print axioms Cells.SharedGraph.Multiple.runEquiv
#print axioms Cells.SharedGraph.Multiple.recoverForest
#print axioms Cells.SharedGraph.Multiple.reflect
#print axioms Cells.SharedGraph.Multiple.canonical

-- Root order matters even when physical layout changes.
open Cells.SharedGraph in
#guard
  let a := ordinary [] [7] []
  let b := ordinary [] [8] []
  decide (Multiple.forest [a,b] [0,1] = Multiple.forest [b,a] [1,0])
open Cells.SharedGraph in
#guard
  let xs := [ordinary [] [7] [],ordinary [] [8] []]
  decide (Multiple.forest xs [0,1] ≠ Multiple.forest xs [1,0])
