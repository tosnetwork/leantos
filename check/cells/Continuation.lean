import Interruption
namespace Cells.SharedGraph.Multiple
open Layered (Item)
open Cells.Union (Child)
variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs : List Child}
  {raw dst rs : List Nat} {back : Bool}

def pending (n : Nat) : SinkEvent → Nat
  | .begin | .abort => 0
  | .persist _ => n+1
  | .finish => n

theorem staged (n : Nat) (rows : List Child) :
    (rows.map SinkEvent.persist).foldl pending n = n + rows.length := by
  induction rows generalizing n with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons,ih,List.length_cons]
    simp only [pending]
    omega

theorem rollback (rows : List Child) (k : Nat) (b : k < rows.length) :
    (SinkEvent.begin :: drive (k+1) rows).foldl pending 0 = 0 ∧
    (SinkEvent.begin :: drive 0 rows).foldl pending 0 = rows.length := by
  rw [aborted rows k b,finished]
  simp only [List.foldl_cons,List.foldl_append,List.foldl_nil,staged,pending,Nat.zero_add]
  exact ⟨by simp,by simp⟩

theorem continueAt (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (ok : structural h back lim raw = some dst) (before next : List Nat) :
    ∃ ss out ys wires, out.mapM Layered.project = some wires ∧
      wires.length = ys.length ∧
      (∀ dir, decode h dir lim dst = some (ss,out,ys)) ∧
      ∀ dir k, k < wires.length →
        ∃ state, stopped h dir lim before.length (k+1) ss out wires = some state ∧
          (before ++ dst ++ next).drop state.cursor = next ∧
          (SinkEvent.begin :: drive (k+1) ys.reverse).foldl pending 0 = 0 ∧
          (SinkEvent.begin :: drive 0 ys.reverse).foldl pending 0 = wires.length := by
  obtain ⟨ss,out,ys,ws,p,r,_,e,_,a⟩ := stoppedReceipt bytes read ok
  refine ⟨ss,out,ys,ws,p,e,r,?_⟩
  intro dir k b
  obtain ⟨s,_⟩ := a dir before.length k b
  have z := rollback ys.reverse k (by simpa [←e] using b)
  refine ⟨_,s,?_,z.1,by simpa [←e] using z.2⟩
  change (before ++ dst ++ next).drop (before.length + dst.length) = next
  rw [←List.length_append,List.drop_left]
end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.staged
#print axioms Cells.SharedGraph.Multiple.rollback
#print axioms Cells.SharedGraph.Multiple.continueAt

open Cells.SharedGraph in
#guard Multiple.pending 4 .abort == 0
open Cells.SharedGraph in
#guard Multiple.pending 4 .finish == 4
