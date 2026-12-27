import Routes

namespace Cells.SharedGraph
open Cells.Union (Child)
open Layered (Item)
variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs seen : List Child}
  {ks : List Record} {rs raw : List Nat} {m : Mode} {back : Bool}

-- Check each local equation against the captured postorder. The checker
-- never uses the source table or the expected sequence.
def localCheck (h : Roots.Hash) (lim : Nat) (ds : List Record) (rows : List Child) :=
  (rows.length == ds.length) && (List.range ds.length).all fun i =>
    Normal.execute h lim (Visit.cell ds i) (Layered.lookup rows (Visit.edges ds i)) == rows[i]?

def compactRows (ks : List Record) (rs : List Nat) :=
  (Import.prepare (Import.post ks rs).2).2

def accepts (h : Roots.Hash) (lim : Nat) (ks : List Record)
    (rs : List Nat) (seen : List Child) :=
  localCheck h lim (compactRows ks rs) seen.reverse

theorem localIff (ds : List Record) (rows : List Child) :
    localCheck h lim ds rows = true ↔ Normal.Evaluated h lim ds rows := by
  simp only [localCheck,Normal.Evaluated,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range]

theorem acceptIff :
    accepts h lim ks rs seen = true ↔
    Normal.Evaluated h lim (Import.load ks rs).2 seen.reverse := by
  rw [accepts,localIff]
  rfl

theorem exactOrder (g : Forest.Good ks rs) (src : Normal.Evaluated h lim ks xs)
    {ys : List Child} (dst : Normal.Evaluated h lim (Import.load ks rs).2 ys) :
    importedTable ks rs xs = ys.reverse := by
  have l : ys.length = (retained ks rs).length := by
    rw [dst.1]
    simp [Import.load,Import.merge,Import.compact,retained]
  unfold importedTable
  apply congrArg List.reverse
  refine List.ext_getElem (by simp [l]) ?_
  intro j hj hy
  have b : j < (Import.load ks rs).2.length := by rwa [←dst.1]
  have k : j < (retained ks rs).length := by rwa [←l]
  obtain ⟨hi,e⟩ := picked g b
  have p := Normal.single g.valid (Weighed.imported g).1.valid src dst hi b e
  rw [List.getElem_map]
  simpa only [pick,List.getElem?_eq_getElem k,Option.getD_some,Normal.view,List.getElem?_eq_getElem hy] using p

theorem completeOrder (g : Forest.Good ks rs) (src : Normal.Evaluated h lim ks xs) :
    accepts h lim ks rs (importedTable ks rs xs) = true := by
  obtain ⟨a,live⟩ := Weighed.imported g
  have cover := Mixed.coverage g.valid a.valid g.starts a.starts (Forest.loaded g) live
  obtain ⟨ys,dst⟩ := Normal.transport g.valid a.valid src cover
  rw [acceptIff,exactOrder g src dst,List.reverse_reverse]
  exact dst

theorem uniqueOrder (g : Forest.Good ks rs) (src : Normal.Evaluated h lim ks xs) :
    accepts h lim ks rs seen = true ↔ seen = importedTable ks rs xs := by
  constructor
  · intro ok
    rw [exactOrder g src (acceptIff.mp ok),List.reverse_reverse]
  · rintro rfl
    exact completeOrder g src

theorem sourceOrder (bytes : Inverse.Bytes raw)
    (ok : readMode m h back lim raw = some (cs,xs)) :
    accepts h lim (cs.map Normal.key) [0] seen = true ↔
    seen = importedTable (cs.map Normal.key) [0] xs :=
  uniqueOrder (sourceKeys bytes ok).1 (sourceKeys bytes ok).2

theorem acceptedWrite (bytes : Inverse.Bytes raw)
    (ok : readMode m h back lim raw = some (cs,xs))
    (captured : accepts h lim (cs.map Normal.key) [0] seen = true) :
    Weighed.write h lim true true true cs [0] =
      some (external cs ((cachedOrder (cs.map Normal.key) [0]).map (Normal.view seen.reverse))) := by
  rw [(sourceOrder bytes ok).mp captured,cachedOrderEq]
  exact fromPostorder bytes ok
end Cells.SharedGraph
#print axioms Cells.SharedGraph.localIff
#print axioms Cells.SharedGraph.acceptIff
#print axioms Cells.SharedGraph.exactOrder
#print axioms Cells.SharedGraph.completeOrder
#print axioms Cells.SharedGraph.uniqueOrder
#print axioms Cells.SharedGraph.sourceOrder
#print axioms Cells.SharedGraph.acceptedWrite

-- One local equation with an opaque fixed reply and a missing-row control.
open Cells.SharedGraph in
#guard
  let ks := [ordinary [] [3] []].map Cells.Normal.key
  localCheck (fun _ => List.replicate 32 7) 8 ks [(0,[(0,List.replicate 32 7)])]
open Cells.SharedGraph in
#guard
  let ks := [ordinary [] [3] []].map Cells.Normal.key
  !(localCheck (fun _ => List.replicate 32 7) 8 ks [])
