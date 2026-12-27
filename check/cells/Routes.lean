import Supplied

namespace Cells.SharedGraph
open Layered (Item)
open Cells.Union (Child)
variable {h : Roots.Hash} {lim i j : Nat} {cs : List Item} {xs : List Child}
  {m : Mode} {raw : List Nat} {back : Bool} {ks : List Record} {rs : List Nat}

def origin (ks : List Record) (rs : List Nat) (i : Nat) :=
  ((Import.walk ks rs).order[i]?).getD 0

def retained (ks : List Record) (rs : List Nat) :=
  Import.kept (Import.post ks rs).2

def pick (ks : List Record) (rs : List Nat) (i : Nat) :=
  origin ks rs (((retained ks rs)[i]?).getD 0)

def finalOrder (ks : List Record) (rs : List Nat) :=
  let q := Import.load ks rs
  Weighed.order q.2 q.1

def route (ks : List Record) (rs : List Nat) (j : Nat) :=
  pick ks rs (((finalOrder ks rs)[j]?).getD 0)

theorem retainedOrigin (g : Forest.Good ks rs) (p : i ∈ retained ks rs) :
    origin ks rs i < ks.length ∧
    Forest.term ks (origin ks rs i) = Forest.term (Import.load ks rs).2
      (Reindex.slot (Import.table (Import.post ks rs).2) i) := by
  have b := (Import.retainedIff.mp p).1
  have u : i < (Import.walk ks rs).order.length := by
    simpa [Import.post,Visit.rewrite] using b
  have m := List.getElem_mem u
  have r := (Import.domain g.valid g.starts).mp m
  have e := Forest.mapped (Forest.initial g) r
  rw [Visit.position m,(Import.roots g.valid g.starts).1.once.idxOf_getElem _ _] at e
  have f := Forest.mapped (Import.loaded (Forest.initial g)) (Reindex.noDead (Forest.initial g) b)
  simp only [origin,List.getElem?_eq_getElem u,Option.getD_some]
  exact ⟨Visit.reachBound g.valid g.starts r,e.trans f⟩

theorem picked (g : Forest.Good ks rs) (hi : i < (Import.load ks rs).2.length) :
    pick ks rs i < ks.length ∧
    Forest.term ks (pick ks rs i) = Forest.term (Import.load ks rs).2 i := by
  have a : i < (retained ks rs).length := by
    simpa [Import.load,Import.merge,Import.compact,retained] using hi
  have slots := Early.slots (Forest.initial g).dst
  have eq := congrArg (fun l => l[i]?) slots
  change ((retained ks rs).map _)[i]? = (List.range (Import.load ks rs).2.length)[i]? at eq
  simp only [List.getElem?_map,List.getElem?_eq_getElem a,Option.map_some,
    List.getElem?_range,hi,Option.some.injEq] at eq
  unfold pick
  rw [List.getElem?_eq_getElem a,Option.getD_some]
  have x := retainedOrigin g (List.getElem_mem a)
  rw [eq] at x
  exact x

theorem viaOrder (g : Forest.Good ks rs) (hj : j < (finalOrder ks rs).length) :
    route ks rs j < ks.length ∧
      Forest.term ks (route ks rs j) = Forest.term (Fixed.canonical ks rs).2 j := by
  let q := Import.load ks rs
  have a := (Weighed.imported g).1
  have p := List.getElem_mem hj
  have r := (Visit.exactDomain a.valid a.starts (Weight.labels q.2)).mp p
  have b := Visit.reachBound a.valid a.starts r
  have eq := Forest.mapped (Visit.certificate a.valid a.plain a.starts a.nonempty (Weight.labels q.2)) r
  have nodup := (Visit.rootPass a.valid a.starts (Weight.labels q.2)).1.once
  change Forest.term q.2 (finalOrder ks rs)[j] = Forest.term (Fixed.canonical ks rs).2 (Reindex.slot (finalOrder ks rs).zipIdx (finalOrder ks rs)[j]) at eq
  change (finalOrder ks rs).Nodup at nodup
  rw [Visit.position p,nodup.idxOf_getElem _ _] at eq
  rw [route,List.getElem?_eq_getElem hj,Option.getD_some]
  exact ⟨(picked g b).1,(picked g b).2.trans eq⟩

theorem orderSize (cs : List Item) :
    (Weighed.arrange cs [0]).body.length = (finalOrder (cs.map Normal.key) [0]).length := by
  rw [Weighed.schedule]
  simp only [Weighed.plan,Weight.stagesEq,Visit.rewrite,List.length_map]
  rfl

theorem selectedBound (cs : List Item)
    (flag : Weighed.selected (Weighed.arrange cs [0]).flags j = true) :
    j < (Weighed.arrange cs [0]).body.length := by
  rw [Weighed.schedule] at flag ⊢
  apply Nat.lt_of_not_ge;intro bad
  unfold Weighed.selected at flag
  rw [List.getElem?_eq_none (by rw [Weighed.flags];omega)] at flag
  contradiction

theorem routed (g : Forest.Good (cs.map Normal.key) [0])
    (hj : j < (Weighed.arrange cs [0]).body.length) :
    let i := route (cs.map Normal.key) [0] j
    i < cs.length ∧ Forest.term (cs.map Normal.key) i =
      Forest.term ((Weighed.arrange cs [0]).body.map Normal.key) j := by
  rw [orderSize] at hj
  obtain ⟨hi,eq⟩ := viaOrder g hj
  have keys := Normal.canonicalKeys g
  rw [←Weighed.canonical] at keys
  dsimp only at keys ⊢
  rw [keys]
  exact ⟨by simpa using hi,eq⟩

def reorderTable (cs : List Item) (xs : List Child) :=
  let keys := cs.map Normal.key
  (List.range (finalOrder keys [0]).length).map fun j => Normal.view xs (route keys [0] j)

theorem automatic (bytes : Inverse.Bytes raw)
    (ok : readMode m h back lim raw = some (cs,xs)) :
    Weighed.write h lim true true true cs [0] = some (external cs (reorderTable cs xs)) := by
  apply routedWrite bytes ok
  intro j flag
  have bound := selectedBound cs flag
  have t := routed (sourceKeys bytes ok).1 bound
  refine ⟨bound,_,t.1,t.2,?_⟩
  rw [orderSize] at bound
  dsimp only [reorderTable]
  simp only [Normal.view,List.getElem?_map,List.getElem?_range,bound,Option.map_some,
    Option.getD_some]

-- Observations in the append order of the deduplicating import.
def importedTable (ks : List Record) (rs : List Nat) (xs : List Child) :=
  ((retained ks rs).map fun i => Normal.view xs (origin ks rs i)).reverse

def fromImport (cs : List Item) (seen : List Child) :=
  (finalOrder (cs.map Normal.key) [0]).map (Normal.view seen.reverse)

theorem permute (order keep : List Nat) (f : Nat → Nat) (xs : List Child)
    (bound : ∀ j ∈ order, j < keep.length) :
    order.map (Normal.view ((keep.map fun i => Normal.view xs (f i)).reverse.reverse)) =
      (List.range order.length).map fun i =>
        Normal.view xs (f ((keep[(order[i]?).getD 0]?).getD 0)) := by
  rw [List.reverse_reverse]
  apply List.ext_getElem (by simp)
  intro j hj hk
  rw [List.length_map] at hj
  have b := bound _ (List.getElem_mem hj)
  rw [List.getElem_map,List.getElem_map,List.getElem_range]
  simp only [Normal.view,List.getElem?_map,List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem b,Option.map_some,Option.getD_some]

theorem observationOrder (g : Forest.Good (cs.map Normal.key) [0]) :
    fromImport cs (importedTable (cs.map Normal.key) [0] xs) = reorderTable cs xs := by
  let ks := cs.map Normal.key
  have bound : ∀ j ∈ finalOrder ks [0], j < (retained ks [0]).length := by
    intro j hj
    have a := (Weighed.imported g).1
    have reach := (Visit.exactDomain a.valid a.starts
      (Weight.labels (Import.load ks [0]).2)).mp hj
    have b := Visit.reachBound a.valid a.starts reach
    simpa [ks,Import.load,Import.merge,Import.compact,retained] using b
  exact permute (finalOrder ks [0]) (retained ks [0]) (origin ks [0]) xs bound

theorem fromPostorder (bytes : Inverse.Bytes raw)
    (ok : readMode m h back lim raw = some (cs,xs)) :
    Weighed.write h lim true true true cs [0] =
      some (external cs (fromImport cs (importedTable (cs.map Normal.key) [0] xs))) := by
  rw [observationOrder (sourceKeys bytes ok).1]
  exact automatic bytes ok

-- Compute shared lists once when materializing all source indices.
def indices (ks : List Record) (rs : List Nat) :=
  let post := (Import.walk ks rs).order
  let keep := retained ks rs
  (finalOrder ks rs).map fun i => (post[(keep[i]?).getD 0]?).getD 0

theorem indexAt (ks : List Record) (rs : List Nat) (j : Nat)
    (hj : j < (finalOrder ks rs).length) :
    (indices ks rs)[j]? = some (route ks rs j) := by
  simp only [indices,List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,
    route,Option.getD_some,pick,origin]

theorem indexTable (cs : List Item) (xs : List Child) :
    (indices (cs.map Normal.key) [0]).map (Normal.view xs) = reorderTable cs xs := by
  apply List.ext_getElem?
  intro j
  by_cases b : j < (finalOrder (cs.map Normal.key) [0]).length
  · simp only [reorderTable,List.getElem?_map,indexAt _ _ _ b,List.getElem?_range,b,Option.map_some]
  · rw [List.getElem?_eq_none (by simp [indices]; omega), List.getElem?_eq_none (by simp [reorderTable]; omega)]

def cachedOrder (ks : List Record) (rs : List Nat) :=
  let q := Import.post ks rs
  let a := Import.prepare q.2
  let last := (Weight.stages a.2).2.2
  (Visit.run a.2 (q.1.map (Reindex.slot a.1)) (fun i => last i == 0)).order

theorem cachedOrderEq (ks : List Record) (rs : List Nat) :
    cachedOrder ks rs = finalOrder ks rs := by
  simp only [cachedOrder,Import.prepareEq,Weight.stagesEq]
  rfl

def cachedIndices (ks : List Record) (rs : List Nat) :=
  let post := (Import.walk ks rs).order
  let keep := retained ks rs
  (cachedOrder ks rs).map fun i => (post[(keep[i]?).getD 0]?).getD 0

theorem cachedIndicesEq (ks : List Record) (rs : List Nat) :
    cachedIndices ks rs = indices ks rs := by
  simp only [cachedIndices,indices,cachedOrderEq]
end Cells.SharedGraph
#print axioms Cells.SharedGraph.retainedOrigin
#print axioms Cells.SharedGraph.picked
#print axioms Cells.SharedGraph.viaOrder
#print axioms Cells.SharedGraph.orderSize
#print axioms Cells.SharedGraph.selectedBound
#print axioms Cells.SharedGraph.routed
#print axioms Cells.SharedGraph.automatic
#print axioms Cells.SharedGraph.permute
#print axioms Cells.SharedGraph.observationOrder
#print axioms Cells.SharedGraph.fromPostorder
#print axioms Cells.SharedGraph.indexAt
#print axioms Cells.SharedGraph.indexTable
#print axioms Cells.SharedGraph.cachedOrderEq
#print axioms Cells.SharedGraph.cachedIndicesEq

-- Recover source indices when two references share one child or two equal leaves.
open Cells.SharedGraph in
#guard
  let ks := [ordinary [] [1] [1,1],ordinary [] [2] []].map Cells.Normal.key
  indices ks [0] == [0,1]
open Cells.SharedGraph in
#guard
  let ks := [ordinary [] [1] [1,2],ordinary [] [2] [],ordinary [] [2] []].map Cells.Normal.key
  indices ks [0] == [0,1]
