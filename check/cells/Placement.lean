import R13Transfer
namespace Cells.SharedGraph.Multiple
open Visit
open Layered (Item)
open Cells.Union (Child)
variable {a : List Record} {rs ss q : List Nat} {f : Nat → Nat}
variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs : List Child}
  {raw : List Nat} {back : Bool}

def moveRow (a : List Record) (f : Nat → Nat) (i : Nat) :=
  {cell a i with refs := (edges a i).map f}

def arrangeRows (a : List Record) (q : List Nat) (f : Nat → Nat) := q.map (moveRow a f)

theorem mapLinks (xs : List Nat) (into : ∀ x ∈ xs, q[f x]? = some x) :
    links q.zipIdx xs (xs.map f) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have m : (x,f x) ∈ q.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (into x (by simp))
    simp only [List.map_cons,links,decide_eq_true m,Bool.true_and]
    exact ih (fun y hy => into y (by simp [hy]))

theorem constructed (g : Forest.Good a rs)
    (roots : links q.zipIdx rs ss = true)
    (targets : ∀ i, i < a.length → q[f i]? = some i)
    (ordered : ∀ i j, q[j]? = some i → i < a.length ∧ ∀ k ∈ edges a i, j < f k)
    (small : q.length < 256^4) :
    checkMove a (arrangeRows a q f) rs ss q.zipIdx = true := by
  have rel (i j : Nat) (m : (i,j) ∈ q.zipIdx) : q[j]? = some i :=
    List.mem_zipIdx_iff_getElem?.mp m
  have sized (i j : Nat) (m : (i,j) ∈ q.zipIdx) : j < q.length :=
    (List.getElem?_eq_some_iff.mp (rel i j m)).choose
  have back : ss.all (· < q.length) = true := by
    have eq := linkMap (f:=fun _ => true) (g:=fun j => decide (j < q.length)) roots
      (fun i j m => (decide_eq_true (sized i j m)).symm)
    apply List.all_eq_true.mpr
    intro j hj
    have z := List.mem_map_of_mem (f:=fun k => decide (k < q.length)) hj
    rw [←eq] at z
    exact (List.mem_map.mp z).choose_spec.2.symm
  have nz : ss ≠ [] := by
    have e := linkMap (f:=fun _ => true) (g:=fun _ => true) roots (fun _ _ _ => rfl)
    intro h
    simp [h,g.nonempty] at e
  refine Bool.and_eq_true_iff.mpr ⟨?_,by simpa [arrangeRows] using small⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_,by simp [nz]⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_,by simpa [arrangeRows] using back⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr ?_⟩
  case refine_2 =>
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hi
    have v := (ordered i j hj).1
    simp [moveRow,g.plain _ (List.mem_of_getElem? (Visit.listed v))]
  refine Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr ?_⟩
  case refine_2 =>
    rw [arrangeRows,List.zipIdx_map]
    intro x hx
    obtain ⟨⟨i,j⟩,m,rfl⟩ := List.mem_map.mp hx
    refine List.all_eq_true.mpr ?_
    intro y hy
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
    obtain ⟨v,lt⟩ := ordered i j (rel i j m)
    have v' := targets k (Visit.forward g.valid v hk).2
    exact decide_eq_true ⟨lt k hk,by simpa using (List.getElem?_eq_some_iff.mp v').choose⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr ?_⟩
  case refine_2 =>
    intro j hj
    have hj' : j < q.length := by simpa [arrangeRows] using hj
    exact List.any_eq_true.mpr ⟨(q[j],j),List.mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_getElem hj'),by simp⟩
  refine Bool.and_eq_true_iff.mpr ⟨roots,List.all_eq_true.mpr ?_⟩
  rintro ⟨i,j⟩ m
  have e := rel i j m
  have hi := (ordered i j e).1
  have r : cell (arrangeRows a q f) j = moveRow a f i := by simp [cell,arrangeRows,e]
  have hj := sized i j m
  have linked := mapLinks (f:=f) (edges a i) (fun k hk => targets k (Visit.forward g.valid hi hk).2)
  simp only [localPair,edges,r,moveRow,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hi,by simpa [arrangeRows] using hj,by simp,by simp,by simp⟩,linked⟩

theorem numbered {base : Nat}
    (ok : ∀ i j, rs[j]? = some i → q[base+j]? = some i) :
    links q.zipIdx rs (List.range' base rs.length) = true := by
  induction rs generalizing base with
  | nil => rfl
  | cons x xs ih =>
    have m : (x,base) ∈ q.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simpa using ok x 0 rfl)
    simp only [List.length_cons,List.range'_succ,links,decide_eq_true m,Bool.true_and]
    apply ih
    intro i j hj
    rw [show base+1+j = base+(j+1) by omega]
    exact ok i (j+1) hj

def expandRows (a : List Record) (rs : List Nat) :=
  arrangeRows a (rs ++ List.range a.length) (fun i => rs.length + i)

theorem expansion (g : Forest.Good a rs) (room : rs.length+a.length < 256^4) :
    checkMove a (expandRows a rs) rs (List.range' 0 rs.length) (rs ++ List.range a.length).zipIdx = true := by
  apply constructed g
  · apply numbered
    intro i j e
    rw [Nat.zero_add,List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose]
    exact e
  · intro i hi
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact List.getElem?_range hi
  · intro i j e
    by_cases hj : j < rs.length
    · rw [List.getElem?_append_left hj] at e
      exact ⟨g.starts i (List.mem_of_getElem? e),fun k _ => by omega⟩
    · rw [List.getElem?_append_right (by omega)] at e
      have bound : j-rs.length < a.length := by simpa using (List.getElem?_eq_some_iff.mp e).choose
      rw [List.getElem?_range bound] at e
      cases e
      refine ⟨bound,?_⟩
      intro k hk
      have lt := (Visit.forward g.valid bound hk).1
      omega
  · simpa using room

theorem identityRows (a : List Record) : arrangeRows a (List.range a.length) id = a := by
  apply List.ext_getElem
  · simp [arrangeRows]
  intro i _ hi
  simp [arrangeRows,moveRow,edges,cell,hi]

theorem still (g : Forest.Good a rs) (small : a.length < 256^4) :
    checkMove a a rs rs (List.range a.length).zipIdx = true := by
  have roots := mapLinks (f:=id) (q:=List.range a.length) rs
    (fun i hi => List.getElem?_range (g.starts i hi))
  have r := constructed g roots (fun i hi => List.getElem?_range hi)
    (by
      intro i j e
      have l : j < a.length := by simpa using (List.getElem?_eq_some_iff.mp e).choose
      rw [List.getElem?_range l] at e
      cases e
      exact ⟨l,fun _ hk => (Visit.forward g.valid l hk).1⟩)
    (by simpa using small)
  change checkMove a (arrangeRows a (List.range a.length) id) rs (rs.map id) (List.range a.length).zipIdx = true at r
  rw [identityRows] at r
  simpa using r

def rootFirst (a : List Record) (rs : List Nat) :=
  if rs.length+a.length < 256^4 then
    (expandRows a rs,List.range' 0 rs.length)
  else (a,rs)

theorem automaticPairs (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs)) :
    let a := cs.map Normal.key
    let out := rootFirst a rs
    ∃ t, checkMove a out.1 rs out.2 t = true := by
  have g := (keys read).1
  dsimp only [rootFirst]
  split
  · exact ⟨_,expansion g (by assumption)⟩
  · obtain ⟨w,_,fit⟩ := parsedFit bytes read
    have b := Nat.lt_of_lt_of_le fit.2.2.2.2.1 (Nat.pow_le_pow_right (by decide) fit.2.1)
    exact ⟨_,still g (by simpa using b)⟩

def rootFrame (cs : List Item) (rs : List Nat) :=
  let out := rootFirst (cs.map Normal.key) rs
  movedFrame out.1 out.2

theorem rootRead (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs)) :
    let out := rootFirst (cs.map Normal.key) rs
    Inverse.Bytes (rootFrame cs rs) ∧
    ∃ ys, ∀ dir, decode h dir lim (rootFrame cs rs) = some (out.2,out.1.map Normal.restore,ys) := by
  obtain ⟨t,ok⟩ := automaticPairs bytes read
  exact readable bytes read ok

theorem rootInvariant (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (dir : Bool) :
    liveRun h dir lim (rootFrame cs rs) = liveRun h back lim raw ∧
    strict h dir lim (rootFrame cs rs) = strict h back lim raw ∧
    ((∃ v, liveRun h dir lim (rootFrame cs rs) = some v) ↔
      (names (cs.map Normal.key) rs xs).Nodup) := by
  obtain ⟨t,ok⟩ := automaticPairs bytes read
  have r := moveCorrect bytes read ok dir
  exact ⟨r.1,r.2.1,moveWritable bytes read ok dir⟩
end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.mapLinks
#print axioms Cells.SharedGraph.Multiple.constructed
#print axioms Cells.SharedGraph.Multiple.numbered
#print axioms Cells.SharedGraph.Multiple.expansion
#print axioms Cells.SharedGraph.Multiple.identityRows
#print axioms Cells.SharedGraph.Multiple.still
#print axioms Cells.SharedGraph.Multiple.automaticPairs
#print axioms Cells.SharedGraph.Multiple.rootRead
#print axioms Cells.SharedGraph.Multiple.rootInvariant

-- Each copied root points into the shifted suffix.
open Cells.SharedGraph in
#guard
  let a := [ordinary [] [3] [1,1],ordinary [] [2] []].map Cells.Normal.key
  (Multiple.expandRows a [0,0]).map Cells.Record.refs == [[3,3],[3,3],[3,3],[]]
open Cells.SharedGraph in
#guard
  let a := [ordinary [] [3] [],ordinary [] [2] []].map Cells.Normal.key
  (Multiple.rootFirst a [1,0]).2 == [0,1]
