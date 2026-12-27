import Relabel
namespace Cells.SharedGraph.Multiple
open Visit
open Layered (Item)
open Cells.Union (Child)
variable {a b : List Record} {rs ss : List Nat} {t : Pairs}
variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs : List Child}
  {raw : List Nat} {back : Bool}

def checkMove (a b : List Record) (rs ss : List Nat) (t : Pairs) : Bool :=
  checkPairs a b rs ss t &&
  (List.range b.length).all (fun j => t.any fun p => p.2 == j) &&
  b.zipIdx.all (fun p => p.1.refs.all fun j => decide (p.2 < j ∧ j < b.length)) &&
  b.all (fun x => !x.special) && ss.all (· < b.length) && !ss.isEmpty && decide (b.length < 256^4)

theorem moveInfo (v : Forest.Good a rs)
    (ok : checkMove a b rs ss t = true) :
    Forest.Good b ss ∧ Mixed.Covers a b ∧ b.length < 256^4 ∧
    checkPairs a b rs ss t = true := by
  simp only [checkMove,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq,
    Bool.not_eq_true',decide_eq_true_eq,List.mem_range,List.isEmpty_eq_false_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨cert,all⟩,valid⟩,plain⟩,start⟩,ne⟩,small⟩ := ok
  refine ⟨⟨valid,plain,start,ne⟩,?_,small,cert⟩
  intro j hj
  obtain ⟨⟨i,k⟩,mem,rfl⟩ := all j hj
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).2 (i,k) mem
  simp only [localPair,Bool.and_eq_true,decide_eq_true_eq] at row
  have single : checkPairs a b [i] [k] t = true := Bool.and_eq_true_iff.mpr
    ⟨by simp [links,mem],(Bool.and_eq_true_iff.mp cert).2⟩
  have eq := soundPairs (rs:=[i]) (ss:=[k]) (t:=t) v.valid valid single
  exact ⟨i,row.1.1,(List.cons.inj eq).1⟩

open Normal in
theorem keep (g : Forest.Good (cs.map Normal.key) rs) (d : Forest.Good b ss)
    (cv : Mixed.Covers (cs.map Normal.key) b) :
    (b.map Normal.restore).map Normal.key = b := by
  apply List.ext_getElem
  · simp
  intro j _ hj
  obtain ⟨i,hi,t⟩ := cv j hj
  obtain ⟨_,_,p,_⟩ := Forest.parts g.valid d.valid hi hj t
  have m := Visit.listed hi
  rw [List.getElem?_map] at m
  obtain ⟨x,_,z⟩ := Option.map_eq_some_iff.mp m
  have q := d.plain _ (List.mem_of_getElem? (Visit.listed hj))
  have a := restored z q p
  simpa [cell,hj] using a


open Normal in
theorem legal (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (ok : checkMove (cs.map Normal.key) b rs ss t = true) :
    Legal true ss (b.map restore) := by
  have a := (keys read).1
  obtain ⟨g,cv,small,cert⟩ := moveInfo a ok
  have same := soundPairs a.valid g.valid cert
  obtain ⟨w,z,fit⟩ := parsedFit bytes read
  have proper : ∀ x ∈ b.map restore, Proper x := by
    intro y hy
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hy
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hrow
    obtain ⟨i,hi,t⟩ := cv j hj
    obtain ⟨_,o,p,k⟩ := Forest.parts a.valid g.valid hi hj t
    have h := Visit.listed hi
    rw [List.getElem?_map] at h
    obtain ⟨x,hx,b⟩ := Option.map_eq_some_iff.mp h
    have u := fit.2.2.2.2.2.2.2.2 _ (List.mem_of_getElem? hx)
    have n := Mixed.arity k
    unfold edges at n
    rw [← b] at o p n
    simpa [cell,hj] using payload u.1.1 u.2.1 o p n

  have upper : max (b.map restore).length ss.length < 256^4 := by
    rw [List.length_map,Nat.max_lt,←Mixed.arity same]
    exact ⟨small,Nat.lt_of_lt_of_le fit.2.2.2.2.2.1 (Nat.pow_le_pow_right (by decide) fit.2.1)⟩
  refine ⟨upper,?_,proper⟩
  have volume := total _ ((Width.capacity _ _).mpr upper) proper
  unfold lengthOf scale width
  simp only [List.length_map] at *
  simp only [↓reduceIte]
  omega

def movedFrame (b : List Record) (ss : List Nat) :=
  Normal.emit true true true ss (b.map Normal.restore)

theorem readable (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (ok : checkMove (cs.map Normal.key) b rs ss t = true) :
    Inverse.Bytes (movedFrame b ss) ∧
    ∃ ys, ∀ dir, decode h dir lim (movedFrame b ss) = some (ss,b.map Normal.restore,ys) := by
  obtain ⟨v,x⟩ := keys read
  obtain ⟨w,cv,_⟩ := moveInfo v ok
  obtain ⟨ys,ev⟩ := Normal.transport v.valid w.valid x cv
  obtain ⟨ws,p,r⟩ := Normal.recovered (i:=0) w.valid ev
  rw [List.drop_zero] at p r
  have g : Forest.Good ((b.map Normal.restore).map Normal.key) ss := by
    rw [keep v w cv]
    exact w
  have fit := Normal.fits g (legal bytes read ok)
  refine ⟨Overlay.boundedFrame (idx:=true) (crc:=true) (cache:=true) fit (Overlay.storedBytes p r),ys,?_⟩
  intro dir
  apply reenter g fit p
  cases dir
  · exact r
  · rw [←Layered.agree];exact r

theorem moveCorrect (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (ok : checkMove (cs.map Normal.key) b rs ss t = true) (dir : Bool) :
    liveRun h dir lim (movedFrame b ss) = liveRun h back lim raw ∧
    strict h dir lim (movedFrame b ss) = strict h back lim raw ∧
    Normal.fast (b.map Normal.restore) ss = Normal.fast cs rs ∧
    ∃ ys, decode h dir lim (movedFrame b ss) = some (ss,b.map Normal.restore,ys) ∧
      Layered.lookup ys ss = Layered.lookup xs rs := by
  obtain ⟨_,ys,r⟩ := readable bytes read ok
  have v := (keys read).1
  obtain ⟨w,cv,_,cert⟩ := moveInfo v ok
  have eq := keep v w cv
  have z := relabeled (t:=t) read (r dir) (by rw [eq];exact cert)
  exact ⟨z.1.symm,z.2.1.symm,z.2.2.1.symm,ys,r dir,z.2.2.2.symm⟩

theorem moveWritable (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (ok : checkMove (cs.map Normal.key) b rs ss t = true) (dir : Bool) :
    (∃ v, liveRun h dir lim (movedFrame b ss) = some v) ↔
      (names (cs.map Normal.key) rs xs).Nodup := by
  rw [(moveCorrect bytes read ok dir).1]
  exact liveDomain read
end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.moveInfo
#print axioms Cells.SharedGraph.Multiple.keep
#print axioms Cells.SharedGraph.Multiple.legal
#print axioms Cells.SharedGraph.Multiple.readable
#print axioms Cells.SharedGraph.Multiple.moveCorrect
#print axioms Cells.SharedGraph.Multiple.moveWritable

-- Permit repeated references and reject a move with a missing row.
open Cells.SharedGraph in
#guard
  let a := [ordinary [] [3] [1,1],ordinary [] [2] []].map Cells.Normal.key
  Multiple.checkMove a a [0] [0] [(0,0),(1,1)]
open Cells.SharedGraph in
#guard
  let a := [ordinary [] [3] [],ordinary [] [2] []].map Cells.Normal.key
  !(Multiple.checkMove a a [0] [0] [(0,0)])
