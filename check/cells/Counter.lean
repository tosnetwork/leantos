import Exact
namespace Cells.SharedGraph.Multiple
open Layered (Item)
open Cells.Union (Child)
variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs : List Child}
  {raw dst rs : List Nat} {back : Bool}

abbrev Counts := Nat → UInt32
def increase (guarded : Bool) (rc : Counts) (i : Nat) : Option Counts :=
  if guarded && rc i == 4294967295 then none
  else some (fun j => if i = j then rc i + 1 else rc j)
def decrease (rc : Counts) (i : Nat) : Option Counts :=
  if rc i = 0 then none
  else some (fun j => if i = j then rc i - 1 else rc j)

theorem buildCounts (guarded : Bool) (rc : Counts) (refs : List Nat)
    (bound : ∀ i, (rc i).toNat + refs.count i < 2^32) :
    ∃ final, refs.foldlM (increase guarded) rc = some final ∧
      ∀ i, (final i).toNat = (rc i).toNat + refs.count i := by
  induction refs generalizing rc with
  | nil => exact ⟨rc,rfl,fun i => by simp⟩
  | cons i refs ih =>
    let next : Counts := fun j => if i = j then rc i + 1 else rc j
    have room := bound i
    simp at room
    have step : increase guarded rc i = some next := by
      have ne : rc i ≠ 4294967295 := by
        intro e
        rw [e] at room
        change 4294967295 + _ < _ at room;omega
      simp [increase,ne,next]
    have eq (j) : (next j).toNat + refs.count j = (rc j).toNat + (i::refs).count j := by
      by_cases same : i = j
      · subst j
        simp [next,UInt32.toNat_add,Nat.mod_eq_of_lt (show (rc i).toNat+1 < 2^32 by omega)]
        omega
      · simp [next,same]
    obtain ⟨f,p,q⟩ := ih next (fun j => by rw [eq];exact bound j)
    exact ⟨f,by simp [step,p],fun j => (q j).trans (eq j)⟩

theorem drainCounts (rc : Counts) (refs pending : List Nat)
    (count : ∀ i, (rc i).toNat = (pending ++ refs).count i) :
    ∃ final, refs.foldlM decrease rc = some final ∧
      ∀ i, (final i).toNat = pending.count i := by
  induction refs generalizing rc with
  | nil => exact ⟨rc,rfl,by simpa using count⟩
  | cons i refs ih =>
    let next : Counts := fun j => if i = j then rc i - 1 else rc j
    have pos := count i
    simp at pos
    have step : decrease rc i = some next := by
      have ne : rc i ≠ 0 := by intro e;rw [e] at pos;simp at pos
      simp [decrease,ne,next]
    have eq (j) : (next j).toNat = (pending ++ refs).count j := by
      by_cases same : i = j
      · subst j
        have le : 1 ≤ rc i := UInt32.le_iff_toNat_le.mpr (by simp;omega)
        simp [next,UInt32.toNat_sub_of_le _ _ le];omega
      · simpa [next,same,List.count_cons] using count j
    obtain ⟨f,p,q⟩ := ih next eq
    exact ⟨f,by simp [step,p],q⟩

def edgeList (cs : List Item) := cs.flatMap (fun x => x.1.refs)
theorem orderCounts (cs : List Item) (i : Nat) :
    (edgeList cs.reverse).count i = (edgeList cs).count i := by
  induction cs with
  | nil => rfl
  | cons x cs ih =>
    simp only [edgeList,List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.count_append] at *
    omega

theorem widthBound {w z : Nat} (fit : Layered.fits w z rs cs) :
    (edgeList cs).length ≤ 4 * cs.length := by
  have good : ∀ c ∈ cs, c.1.refs.length ≤ 4 := fun c m =>
    (fit.2.2.2.2.2.2.2.2 c m).1.1.1
  clear fit
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    have tail := ih (fun x h => good x (by simp [h]))
    have top := good c (by simp)
    simp only [edgeList,List.flatMap_cons,List.length_append,List.length_cons] at *
    omega

def seedCounts (rs : List Nat) (cs : List Item) : Option Counts := do
  let roots ← rs.foldlM (increase false) (fun _ => (0 : UInt32))
  (edgeList cs).foldlM (increase true) roots

def aligned (rs : List Nat) (cs : List Item) : Prop :=
  ∃ rc final, seedCounts rs cs = some rc ∧
    (∀ i, (rc i).toNat = uses (rs ++ edgeList cs) i) ∧
    (edgeList cs.reverse).foldlM decrease rc = some final ∧
    ∀ i, (final i).toNat = uses rs i

theorem alignCounts (small : ∀ i, (rs ++ edgeList cs).count i < 2^32) : aligned rs cs := by
  simp only [List.count_append] at small
  obtain ⟨roots,p,q⟩ := buildCounts false (fun _ => (0 : UInt32)) rs
    (fun i => by simp;have h := small i;omega)
  obtain ⟨rc,f,g⟩ := buildCounts true roots (edgeList cs) (fun i => by simpa [q] using small i)
  have eq (i) : (rc i).toNat = (rs ++ edgeList cs).count i := by simp [g,q]
  obtain ⟨final,d,k⟩ := drainCounts rc (edgeList cs.reverse) rs
    (fun i => by simp [eq,orderCounts])
  exact ⟨rc,final,by simp [seedCounts,p,f],eq,d,k⟩

theorem boundedCounts {w z : Nat} (fit : Layered.fits w z rs cs)
    (limit : rs.length + 4 * cs.length < 2^32) : aligned rs cs := by
  apply alignCounts
  intro i
  have a := widthBound fit
  apply Nat.lt_of_le_of_lt List.count_le_length
  rw [List.length_append];omega

theorem onOutput (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (ok : structural h back lim raw = some dst)
    (roots : rs.length ≤ 16384) (cells : cs.length ≤ 50000000 ∨ tables cs.length ≤ 536870912) :
    ∃ ss out ys, (∀ dir, decode h dir lim dst = some (ss,out,ys)) ∧
      aligned ss out ∧
      traceBytes (comesFrom ss out).w ss out = projected (billed (comesFrom ss out).w out) ss [] out.reverse := by
  obtain ⟨ss,out,ys,_,fit,g,l,n,r,p,_⟩ := produced bytes read ok
  unfold tables at cells
  exact ⟨ss,out,ys,p,boundedCounts fit (by omega),exactTrace _ g.valid l⟩
end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.buildCounts
#print axioms Cells.SharedGraph.Multiple.drainCounts
#print axioms Cells.SharedGraph.Multiple.orderCounts
#print axioms Cells.SharedGraph.Multiple.widthBound
#print axioms Cells.SharedGraph.Multiple.alignCounts
#print axioms Cells.SharedGraph.Multiple.boundedCounts
#print axioms Cells.SharedGraph.Multiple.onOutput

open Cells.SharedGraph in
#guard (Multiple.increase true (fun _ => 4294967295) 7).isNone
open Cells.SharedGraph in
#guard (Multiple.decrease (fun _ => 0) 7).isNone
