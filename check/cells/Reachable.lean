import PlainFrame

namespace Cells.SharedGraph.Multiple.Reachable
open Layered (Item)
open Reindex (Reach)
open VectorCount (Bounds)
open IndexedFrame (Report)
open Prefixes (Fields)
open Consumed (Result normalize)

def keys (cs : List Item) := cs.map Normal.key
def order (rs : List Nat) (cs : List Item) := (Import.walk (keys cs) rs).order
def member (rs : List Nat) (cs : List Item) (i : Nat) := Reach (keys cs) rs i

variable {cs : List Item} {rs bs tail : List Nat} {i j : Nat}
  {x : Fields} {r : List Nat × List UInt32}

theorem graph (ok : Bounds rs cs) : Depth.Valid (keys cs) ∧ Visit.starts (keys cs) rs := by
  constructor
  · intro p hp j hj
    simpa [keys] using ok.valid p hp j hj
  · intro i hi
    simpa [keys] using ok.starts i hi

theorem incoming (live : member rs cs i) : i ∈ rs ++ edgeList cs := by
  cases live with
  | root h => exact List.mem_append_left _ h
  | @edge k j c _ get ref =>
    have mem := List.mem_iff_getElem?.mpr ⟨k,get⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,ha,ref⟩)

-- Positive count alone is not enough for one row. Every earlier
-- parent must itself be reachable for the implication below.
theorem inherited (ok : Bounds rs cs) (prior : ∀ j < i, member rs cs j)
    (used : i ∈ rs ++ edgeList cs) : member rs cs i := by
  rcases List.mem_append.mp used with root|edge
  · exact Reach.root root
  obtain ⟨c,m,h⟩ := List.mem_flatMap.mp edge
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp m
  have atKey : (keys cs)[j]? = some (Normal.key c) := by simp [keys,get]
  have earlier : j < i := ((graph ok).1 _ (Depth.listed atKey) i h).1
  exact Reach.edge (prior j earlier) atKey h

def covered (counts : List UInt32) (k : Nat) :=
  (counts.take k).all (fun n => decide (0 < n.toNat))

theorem prefixIff (b : Bounds x.roots cs) (obs : Report x cs r)
    (k : Nat) (within : k ≤ cs.length) :
    covered r.2 k = true ↔ ∀ i < k, member x.roots cs i := by
  have check : covered r.2 k = true ↔ ∀ i < k, i ∈ x.roots ++ edgeList cs := by
    simp only [covered,List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro all i hi
      have valid : i < r.2.length := by rw [obs.2.1];omega
      rw [←List.count_pos_iff,←obs.2.2 i,List.getElem?_eq_getElem valid]
      exact all _ (List.mem_iff_getElem?.mpr ⟨i,by simp [hi,valid]⟩)
    · intro all n m
      obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp m
      rw [List.getElem?_take] at h
      split at h
      · have a := List.count_pos_iff.mpr (all i (by assumption))
        rw [←obs.2.2 i,h] at a
        exact a
      contradiction
  rw [check]
  constructor
  · intro all i hi
    induction i using Nat.strongRecOn with
    | ind i ih => exact inherited b (fun j lt => ih j lt (by omega)) (all i hi)
  exact fun all i hi => incoming (all i hi)

theorem visit (b : Bounds rs cs) :
    (order rs cs).count i = 1 ↔ member rs cs i := by
  obtain ⟨v,s⟩ := graph b
  have nd : (order rs cs).Nodup := (Import.roots v s).1.once
  rw [nd.count]
  unfold order member
  rw [← Import.domain v s]
  split <;> simp_all

theorem allRows (b : Bounds x.roots cs) (obs : Report x cs r) :
    r.2.all (fun n => decide (0 < n.toNat)) = true ↔
      ∀ i < cs.length, (order x.roots cs).count i = 1 := by
  simpa only [covered,←obs.2.1,List.take_length,visit b] using prefixIff b obs cs.length (Nat.le_refl _)


def recover (bs : List Nat) (x : Fields) :=
  Layered.parse x.idx false x.cache x.w x.z (((normalize bs).getD []).take x.total)

theorem decoded (bytes : Inverse.Bytes bs)
    (yes : PlainFrame.next bs = some ((x,r),tail)) :
    ∃ cs, recover bs x = some (x.roots,cs) ∧ Bounds x.roots cs ∧
      Report x cs r ∧ x.n = cs.length := by
  rcases (PlainFrame.result bytes).mp yes with plain|idx
  · obtain ⟨_,_,items,⟨shape,frame,_,_,fit,b,_⟩,obs⟩ := PlainFrame.consumed bytes plain
    have len := Prefixes.size (idx:=false) (crc:=false) (cache:=false)
      (w:=x.w) (z:=x.z) (rs:=x.roots) (items:=items)
    change _ = (Prefixes.fields false false false x.w x.z x.roots items).total at len
    rw [←shape] at len
    have mode : x.idx = false := congrArg Fields.idx shape
    have cache : x.cache = false := congrArg Fields.cache shape
    refine ⟨items,?_,b,obs,congrArg Fields.n shape⟩
    change (normalize bs).getD [] = Layered.frame false false false x.w x.z x.roots items ++ tail at frame
    rw [recover,mode,cache,frame,←len,List.take_left]
    exact Layered.roundtrip _ _ _ _ _ _ _ fit
  · obtain ⟨_,_,items,⟨shape,frame,_,_,fit,_,b,_⟩,obs⟩ := Consumed.consumed bytes idx
    have mode : x.idx = true := congrArg Fields.idx shape
    refine ⟨items,?_,b,obs,congrArg Fields.n shape⟩
    change ((normalize bs).getD []).take x.total =
      Layered.frame true false x.cache x.w x.z x.roots items at frame
    rw [recover,mode,frame]
    exact Layered.roundtrip _ _ _ _ _ _ _ fit

-- The traversal prepends completed rows. Reverse once for completion order.
def post (rs : List Nat) (cs : List Item) := (order rs cs).reverse
def positions (rs : List Nat) (cs : List Item) := rs.map (post rs cs).idxOf

theorem positionsRead (ok : Bounds rs cs) :
    (positions rs cs).map (fun j => (post rs cs)[j]?) = rs.map some := by
  obtain ⟨v,s⟩ := graph ok
  rw [positions,List.map_map]
  apply List.map_congr_left
  intro i m
  have mem : i ∈ post rs cs := by
    rw [post,List.mem_reverse]
    exact (Import.roots v s).2 i m
  have lt := List.idxOf_lt_length_iff.mpr mem
  exact (List.getElem?_eq_getElem lt).trans (congrArg some (List.getElem_idxOf lt))

theorem shared (ok : Bounds rs cs) (left : member rs cs i) (right : member rs cs j) :
    (post rs cs).idxOf i = (post rs cs).idxOf j ↔ i = j := by
  obtain ⟨v,s⟩ := graph ok
  have slot {k} (m : member rs cs k) : (post rs cs)[(post rs cs).idxOf k]? = some k := by
    have mem : k ∈ post rs cs := by
      rw [post,List.mem_reverse]
      exact (Import.domain v s).mpr m
    have lt := List.idxOf_lt_length_iff.mpr mem
    exact (List.getElem?_eq_getElem lt).trans (congrArg some (List.getElem_idxOf lt))
  constructor
  · intro eq
    have h := slot left
    rw [eq,slot right] at h
    exact (Option.some.inj h).symm
  rintro rfl
  rfl

def inspect (bs : List Nat) := do
  let ((x,r),rest) ← PlainFrame.next bs
  let (roots,cs) ← recover bs x
  return (post roots cs,positions roots cs,covered r.2 x.n,rest)

theorem observed (bytes : Inverse.Bytes bs)
    (yes : PlainFrame.next bs = some ((x,r),tail)) :
    ∃ cs, inspect bs = some (post x.roots cs,positions x.roots cs,covered r.2 x.n,tail) ∧
      recover bs x = some (x.roots,cs) ∧ Bounds x.roots cs ∧
      (∀ i, (post x.roots cs).count i = 1 ↔ member x.roots cs i) ∧
      (covered r.2 x.n = true ↔ ∀ i < x.n, member x.roots cs i) := by
  obtain ⟨items,p,b,obs,len⟩ := decoded bytes yes
  refine ⟨items,by simp [inspect,yes,p],p,b,?_,prefixIff b obs _ (Nat.le_of_eq len)⟩
  intro i
  rw [post,List.count_reverse,visit b]

theorem membership (b : Bounds rs cs) : i ∈ post rs cs ↔ member rs cs i := by
  obtain ⟨v,s⟩ := graph b
  rw [post,List.mem_reverse]
  exact Import.domain v s

private def full := [181,238,156,114,1,1,2,2,0,6,0,0,2,0,1,1,0,0]

#guard inspect full == some ([1,0],[1,1],true,[])
#guard inspect (full ++ [181]) == some ([1,0],[1,1],true,[181])
#guard inspect (full.take 17) == none
#guard inspect [181,238,156,114,161,1,2,2,0,6,0,0,9,13,2,0,1,1,0,0] == some ([1,0],[1,1],true,[])
#guard inspect [181,238,156,114,1,1,2,2,0,6,1,0,0,2,1,0,2,2] == some ([1,0],[0,1],true,[])
#guard inspect [181,238,156,114,1,1,3,1,0,8,0,0,2,1,1,0,2,0,0] == some ([0],[0],false,[])
#guard covered [1,0,1] 1 == true
#guard covered [1,0,1] 3 == false

end Cells.SharedGraph.Multiple.Reachable

#print axioms Cells.SharedGraph.Multiple.Reachable.graph
#print axioms Cells.SharedGraph.Multiple.Reachable.incoming
#print axioms Cells.SharedGraph.Multiple.Reachable.inherited
#print axioms Cells.SharedGraph.Multiple.Reachable.prefixIff
#print axioms Cells.SharedGraph.Multiple.Reachable.visit
#print axioms Cells.SharedGraph.Multiple.Reachable.allRows
#print axioms Cells.SharedGraph.Multiple.Reachable.decoded
#print axioms Cells.SharedGraph.Multiple.Reachable.positionsRead
#print axioms Cells.SharedGraph.Multiple.Reachable.shared
#print axioms Cells.SharedGraph.Multiple.Reachable.observed
#print axioms Cells.SharedGraph.Multiple.Reachable.membership
