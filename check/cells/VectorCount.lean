import Counter
namespace Cells.SharedGraph.Multiple.VectorCount
open Layered (Item)
open Cells.Union (Child)
abbrev Table (n : Nat) := {a : Array UInt32 // a.size = n}
variable {n : Nat} {a : Table n} {i lo : Nat} {refs rs raw : List Nat} {cs : List Item}
  {xs : List Child} {h : Roots.Hash} {lim : Nat} {back : Bool}
def zero (n : Nat) : Table n := ⟨Array.replicate n 0, by simp⟩
def view (t : Table n) : Counts := fun j => t.val[j]?.getD 0
def set (t : Table n) (j : Nat) (value : UInt32) : Table n :=
  ⟨t.val.setIfInBounds j value,by simp [t.property]⟩

theorem empty (n : Nat) : view (zero n) = fun _ => 0 := by
  funext i
  simp [view,zero,Array.getElem?_replicate]
  split <;> rfl

theorem store (lt : i < n) (v : UInt32) :
    view (set a i v) = fun j => if i = j then v else view a j := by
  funext j
  simp [view,set,Array.getElem?_setIfInBounds,a.property,lt]
  split <;> rfl

inductive Op where | root | count | consume
def step (op : Op) (lo : Nat) (a : Table n) (i : Nat) : Option (Table n) := do
  if i < lo then none else
  let rc ← a.val[i]?
  match op with
  | .root => some (set a i (rc+1))
  | .count => if rc == 4294967295 then none else some (set a i (rc+1))
  | .consume => if rc = 0 then none else some (set a i (rc-1))

def abstractStep (op : Op) : Counts → Nat → Option Counts :=
  match op with
  | .root => increase false
  | .count => increase true
  | .consume => decrease

theorem single (op : Op) (ok : lo ≤ i ∧ i < n) :
    (step op lo a i).map view = abstractStep op (view a) i := by
  have e : a.val[i]? = some (view a i) := by
    have hi : i < a.val.size := a.property.symm ▸ ok.2
    simp [view,hi]
  cases op <;> simp only [step,abstractStep,increase,decrease,Nat.not_lt.mpr ok.1,e,
    Option.bind_eq_bind,Option.bind_some,Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false]
  all_goals first | exact congrArg some (store ok.2 _) | split <;> simp [store ok.2]

theorem walk (op : Op) (ok : ∀ i ∈ refs, lo ≤ i ∧ i < n) :
    (refs.foldlM (step op lo) a).map view = refs.foldlM (abstractStep op) (view a) := by
  induction refs generalizing a with
  | nil => rfl
  | cons i rest ih =>
    rw [List.foldlM_cons,List.foldlM_cons,←single (a:=a) op (ok i (by simp))]
    cases step op lo a i with
    | none => rfl
    | some t => exact ih (a:=t) (fun j m => ok j (by simp [m]))

abbrev Row := Record × Nat
def row (op : Op) (a : Table n) (r : Row) :=
  r.1.refs.foldlM (step op (r.2+1)) a
theorem nested (op : Op) (rows : List Row)
    (ok : ∀ p ∈ rows, ∀ i ∈ p.1.refs, p.2 < i ∧ i < n) :
    (rows.foldlM (row op) a).map view =
      (rows.flatMap (fun p => p.1.refs)).foldlM (abstractStep op) (view a) := by
  induction rows generalizing a with
  | nil => rfl
  | cons p rest ih =>
    rw [List.foldlM_cons,List.flatMap_cons,List.foldlM_append,
      ←walk (a:=a) (lo:=p.2+1) op (ok p (by simp))]
    unfold row
    cases p.1.refs.foldlM (step op (p.2+1)) a with
    | none => rfl
    | some t => exact ih (a:=t) (fun j m => ok j (by simp [m]))

def rowsOf (cs : List Item) := (cs.map Normal.key).zipIdx
def seed (rs : List Nat) (cs : List Item) := do
  let a ← rs.foldlM (step .root 0) (zero cs.length)
  (rowsOf cs).foldlM (row .count) a

theorem projection (cs : List Item) :
    (rowsOf cs).flatMap (fun p => p.1.refs) = edgeList cs ∧
    (rowsOf cs).reverse.flatMap (fun p => p.1.refs) = edgeList cs.reverse := by
  have use (ws : List Row) :
      ws.flatMap (fun p => p.1.refs) = (ws.map Prod.fst).flatMap Record.refs :=
    (List.flatMap_map Prod.fst Record.refs ws).symm
  rw [use,use]
  rw [List.map_reverse]
  simp only [rowsOf,List.zipIdx_map_fst,←List.map_reverse,List.flatMap_map]
  exact ⟨rfl,rfl⟩

theorem valid (g : Forest.Good (cs.map Normal.key) rs) :
    ∀ p ∈ rowsOf cs, ∀ i ∈ p.1.refs, p.2 < i ∧ i < cs.length := by
  intro p hp i hi
  simpa only [List.length_map] using g.valid p hp i hi

-- A count pass inspects only indices. The payload, special flag and
-- reachability of a row do not affect whether this loop succeeds.
structure Bounds (rs : List Nat) (cs : List Item) : Prop where
  starts : ∀ i ∈ rs, i < cs.length
  valid : ∀ p ∈ rowsOf cs, ∀ i ∈ p.1.refs, p.2 < i ∧ i < cs.length

theorem wellFormed (g : Forest.Good (cs.map Normal.key) rs) : Bounds rs cs :=
  ⟨fun i m => by simpa using g.starts i m, valid g⟩

theorem range {op : Op} {t : Table n}
    (ok : refs.foldlM (step op lo) a = some t) :
    ∀ i ∈ refs, lo ≤ i ∧ i < n := by
  induction refs generalizing a with
  | nil => simp
  | cons i refs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨b,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · unfold step at h
      split at h
      · contradiction
      next ge =>
        obtain ⟨_,hit,_⟩ := Option.bind_eq_some_iff.mp h
        exact ⟨Nat.le_of_not_gt ge,by simpa [a.property] using Array.getElem?_eq_some_iff.mp hit |>.choose⟩
    · exact ih rest j m

theorem ranges {op : Op} {t : Table n} {rows : List Row}
    (ok : rows.foldlM (row op) a = some t) :
    ∀ p ∈ rows, ∀ i ∈ p.1.refs, p.2 < i ∧ i < n := by
  induction rows generalizing a with
  | nil => simp
  | cons p rows ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨b,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    intro q m
    rcases List.mem_cons.mp m with rfl|m
    · exact range h
    · exact ih rest q m

theorem checked {t : Table cs.length} (ok : seed rs cs = some t) : Bounds rs cs := by
  obtain ⟨a,h,e⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨fun i m => (range h i m).2,ranges e⟩

theorem load (g : Bounds rs cs) :
    (seed rs cs).map view = seedCounts rs cs := by
  have roots : ∀ i ∈ rs, 0 ≤ i ∧ i < cs.length := fun i m =>
    ⟨Nat.zero_le _,by simpa using g.starts i m⟩
  have first := walk (a:=zero cs.length) .root roots
  rw [empty] at first
  change _ = rs.foldlM (increase false) _ at first
  unfold seed seedCounts
  rw [←first]
  cases rs.foldlM (step .root 0) (zero cs.length) with
  | none => rfl
  | some x =>
    have k := nested (a:=x) .count (rowsOf cs) g.valid
    rw [(projection cs).1] at k
    exact k

theorem drain (g : Bounds rs cs) (t : Table cs.length) :
    ((rowsOf cs).reverse.foldlM (row .consume) t).map view =
      (edgeList cs.reverse).foldlM decrease (view t) := by
  have k := nested (a:=t) .consume (rowsOf cs).reverse
    (fun p m => g.valid p (List.mem_reverse.mp m))
  rw [(projection cs).2] at k
  exact k

variable {rc f : Counts}

def fitsCounts (rs : List Nat) (cs : List Item) :=
  ∀ i, (rs ++ edgeList cs).count i < 2^32

theorem room (ok : refs.foldlM (increase true) rc = some f) :
    ∀ i, (rc i).toNat + refs.count i < 2^32 := by
  induction refs generalizing rc with
  | nil =>
    intro j
    simp only [List.count_nil,Nat.add_zero]
    exact UInt32.toNat_lt _
  | cons i refs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨n,p,q⟩ := Option.bind_eq_some_iff.mp ok
    unfold increase at p
    split at p
    · contradiction
    next ne =>
      cases p
      intro j
      have z := ih q j
      by_cases eq : i = j
      · subst j
        have a : (rc i).toNat < 4294967295 := by
          have e : rc i ≠ 4294967295 := by simpa using ne
          have x := UInt32.toNat_lt (rc i)
          have y : (rc i).toNat ≠ 4294967295 := by
            intro t;apply e; exact UInt32.toNat_inj.mp t
          omega
        simp [UInt32.toNat_add,Nat.mod_eq_of_lt (show (rc i).toNat+1 < 2^32 by omega)] at z
        simp
        omega
      · simpa [eq] using z

theorem seedBound (small : rs.length < 2^32) (ok : seedCounts rs cs = some rc) :
    fitsCounts rs cs := by
  obtain ⟨r,p,q⟩ := buildCounts false (fun _ => (0 : UInt32)) rs
    (fun i => by simpa using Nat.lt_of_le_of_lt (List.count_le_length (a:=i)) small)
  simp [seedCounts,p] at ok
  intro i
  simpa [q] using room ok i

theorem admission (small : rs.length < 2^32) :
    (∃ t, seed rs cs = some t) ↔ Bounds rs cs ∧ fitsCounts rs cs := by
  constructor
  · rintro ⟨t,f⟩
    have g := checked f
    exact ⟨g,seedBound (rc:=view t) small (by rw [←load g,f];rfl)⟩
  · rintro ⟨g,ok⟩
    obtain ⟨_,_,s,_⟩ := alignCounts ok
    rw [←load g] at s
    obtain ⟨t,r,_⟩ := Option.map_eq_some_iff.mp s
    exact ⟨t,r⟩

theorem released (g : Bounds rs cs) (fit : fitsCounts rs cs) :
    ∃ a t, seed rs cs = some a ∧ (rowsOf cs).reverse.foldlM (row .consume) a = some t ∧
      (∀ i, (view a i).toNat = (rs ++ edgeList cs).count i) ∧
      ∀ i, (view t i).toNat = rs.count i := by
  obtain ⟨rc,f,s,v,d,w⟩ := alignCounts fit
  rw [←load g] at s
  obtain ⟨a,p,rfl⟩ := Option.map_eq_some_iff.mp s
  rw [←drain g a] at d
  obtain ⟨t,q,rfl⟩ := Option.map_eq_some_iff.mp d
  exact ⟨a,t,p,q,v,w⟩

theorem lastUse (g : Bounds rs cs) (fit : fitsCounts rs cs)
    (pre rest : List Nat) (cut : edgeList cs.reverse = pre ++ [i] ++ rest) :
    ∃ a t, seed rs cs = some a ∧ (pre ++ [i]).foldlM (step .consume 0) a = some t ∧
      (∀ j, (view t j).toNat = (rs ++ rest).count j) ∧
      (view t i = 0 ↔ i ∉ rs ∧ i ∉ rest) := by
  obtain ⟨a,_,z,_,v,_⟩ := released g fit
  have ok : ∀ j ∈ pre ++ [i], 0 ≤ j ∧ j < cs.length := by
    intro j m
    have used : j ∈ (rowsOf cs).reverse.flatMap (fun p => p.1.refs) := by
      rw [(projection cs).2,cut]
      exact List.mem_append_left _ m
    obtain ⟨p,b,e⟩ := List.mem_flatMap.mp used
    exact ⟨Nat.zero_le _,(g.valid p (List.mem_reverse.mp b) j e).2⟩
  obtain ⟨t,p,v⟩ := drainCounts (view a) (pre ++ [i]) (rs ++ rest) (fun j => by
    rw [v,List.count_append,←orderCounts cs,cut]
    simp only [List.count_append]
    omega)
  have eq := walk (a:=a) .consume ok
  change _ = (pre ++ [i]).foldlM decrease _ at eq
  rw [←eq] at p
  obtain ⟨b,u,rfl⟩ := Option.map_eq_some_iff.mp p
  refine ⟨a,b,z,u,v,?_⟩
  rw [←UInt32.toNat_inj,v]
  simp [List.count_eq_zero]

-- Apply the existing structural writer bounds to actual finite tables.
theorem onStructural {dst : List Nat} (bytes : Inverse.Bytes raw)
    (read : decode h back lim raw = some (rs,cs,xs)) (ok : structural h back lim raw = some dst)
    (roots : rs.length ≤ 16384) (cells : cs.length ≤ 50000000 ∨ tables cs.length ≤ 536870912) :
    ∃ ss out ys, (∀ dir, decode h dir lim dst = some (ss,out,ys)) ∧
      Layered.lookup ys ss = Layered.lookup xs rs ∧
      ∃ a t, seed ss out = some a ∧ (rowsOf out).reverse.foldlM (row .consume) a = some t ∧
        (∀ i, (view a i).toNat = (ss ++ edgeList out).count i) ∧
        ∀ i, (view t i).toNat = ss.count i := by
  obtain ⟨ss,out,ys,_,fit,g,_,n,r,p,eq⟩ := produced bytes read ok
  refine ⟨ss,out,ys,p,eq,released (wellFormed g) ?_⟩
  intro i
  apply Nat.lt_of_le_of_lt List.count_le_length
  have := widthBound fit
  unfold tables at cells
  rw [List.length_append]
  omega


-- Index-only examples. Descriptor parsing and allocation precede this pass.
private def item (js : List Nat) : Item := (⟨false,false,[],js⟩,0,[])

private def totals (roots : List Nat) (cs : List Item) :=
  (seed roots cs).bind fun a =>
    ((rowsOf cs).reverse.foldlM (row .consume) a).map fun b =>
      (a.val.toList,b.val.toList)

#guard totals [0,0] [item [1,2],item [3,3],item [3],item []] =
  some ([2,1,1,3],[2,0,0,0])
#guard totals [0,1] [item [1,1],item []] = some ([1,3],[1,1])
#guard (seed [1] [item []]).isNone
#guard (seed [0] [item [0]]).isNone
#guard (seed [0] [item [1],item [0]]).isNone
#guard (seed [0] [item [1]]).isNone
#guard (step .count 0 (set (zero 1) 0 4294967295) 0).isNone
#guard (step .consume 0 (zero 1) 0).isNone

end Cells.SharedGraph.Multiple.VectorCount
#print axioms Cells.SharedGraph.Multiple.VectorCount.empty
#print axioms Cells.SharedGraph.Multiple.VectorCount.store
#print axioms Cells.SharedGraph.Multiple.VectorCount.single
#print axioms Cells.SharedGraph.Multiple.VectorCount.walk
#print axioms Cells.SharedGraph.Multiple.VectorCount.nested
#print axioms Cells.SharedGraph.Multiple.VectorCount.projection
#print axioms Cells.SharedGraph.Multiple.VectorCount.valid
#print axioms Cells.SharedGraph.Multiple.VectorCount.wellFormed
#print axioms Cells.SharedGraph.Multiple.VectorCount.range
#print axioms Cells.SharedGraph.Multiple.VectorCount.ranges
#print axioms Cells.SharedGraph.Multiple.VectorCount.checked
#print axioms Cells.SharedGraph.Multiple.VectorCount.load
#print axioms Cells.SharedGraph.Multiple.VectorCount.drain
#print axioms Cells.SharedGraph.Multiple.VectorCount.room
#print axioms Cells.SharedGraph.Multiple.VectorCount.seedBound
#print axioms Cells.SharedGraph.Multiple.VectorCount.admission
#print axioms Cells.SharedGraph.Multiple.VectorCount.released
#print axioms Cells.SharedGraph.Multiple.VectorCount.lastUse
#print axioms Cells.SharedGraph.Multiple.VectorCount.onStructural
