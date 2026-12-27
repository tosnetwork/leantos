import ObservedOrder

namespace Cells.SharedGraph
open Replay (Event Walk)
open Layered (Item)
open Cells.Union (Child)
variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs : List Child}
  {ks : List Record} {rs raw : List Nat} {m : Mode} {back : Bool}
  {g : Replay.Graph} {t : Bool} {a b : Nat} {es : List Event}

def insertedName : Event → Option (List Nat)
  | .insert _ label _ _ => some label
  | _ => none

theorem emitted (w : Walk g t rs a b es) :
    es.filterMap insertedName = (es.filterMap Replay.added).map (Replay.name g) := by
  induction w with
  | empty => rfl
  | hit _ _ _ ih =>
    cases ‹Bool› <;> simp [List.filterMap_cons,Replay.mark,Replay.added,insertedName,ih]
  | miss _ _ _ _ l r =>
    cases ‹Bool› <;> simp [List.filterMap_cons,List.filterMap_append,Replay.mark,
      Replay.appendRow,Replay.added,insertedName,l,r]

theorem sequence (w : Walk g true rs 0 g.names.length es) :
    es.filterMap insertedName = g.names := by
  rw [emitted w,(Replay.inserted w).2,Nat.sub_zero,←List.range_eq_range']
  refine List.ext_getElem (by simp) ?_
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,Replay.name,List.getElem?_eq_getElem hj,Option.getD_some]

def getRow (xs : List Child) (key : List Nat) :=
  (xs.find? (fun x => Classes.top x == key)).getD (0,[])

def consistent (xs : List Child) :=
  xs.all fun x => getRow xs (Classes.top x) == x

def capturedRows (xs : List Child) (es : List Event) :=
  (es.filterMap insertedName).map (getRow xs)

def names (ks : List Record) (rs : List Nat) (xs : List Child) :=
  (importedTable ks rs xs).map Classes.top

def validEvents (ks : List Record) (rs : List Nat) (xs : List Child) (es : List Event) :=
  let labels := names ks rs xs
  consistent xs && decide labels.Nodup &&
    Replay.accept (Replay.graph (Generate.rows ks rs) labels) (Generate.roots ks rs) es

theorem inSource (good : Forest.Good ks rs) (e : Normal.Evaluated h lim ks xs)
    {x : Child} (mem : x ∈ importedTable ks rs xs) : x ∈ xs := by
  rw [importedTable,List.mem_reverse] at mem
  obtain ⟨i,p,rfl⟩ := List.mem_map.mp mem
  have b := (retainedOrigin good p).1
  rw [←e.1] at b
  rw [Normal.view,List.getElem?_eq_getElem b,Option.getD_some]
  exact List.getElem_mem b

theorem eventOrder (good : Forest.Good ks rs) (e : Normal.Evaluated h lim ks xs)
    (valid : validEvents ks rs xs es = true) :
    capturedRows xs es = importedTable ks rs xs := by
  simp only [validEvents,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨same,nd⟩,accept⟩ := valid
  have w := (Replay.exactTrace (g:=Replay.graph (Generate.rows ks rs) (names ks rs xs)) nd).mp accept
  rw [capturedRows,sequence w]
  change ((importedTable ks rs xs).map Classes.top).map (getRow xs) = _
  rw [List.map_map]
  exact List.map_congr_left (g:=id) (fun x hx => beq_iff_eq.mp
    (List.all_eq_true.mp same x (inSource good e hx))) |>.trans (List.map_id _)

theorem obtainable (g : Forest.Good ks rs) (same : consistent xs = true)
    (nd : (names ks rs xs).Nodup) : ∃ es, validEvents ks rs xs es = true := by
  have n : (names ks rs xs).length = (Import.load ks rs).2.length := by
    simp [names,importedTable,retained,Import.load,Import.merge,Import.compact]
  obtain ⟨log,_,ok,_⟩ := Generate.produced g nd n
  exact ⟨log,by simp only [validEvents,same,decide_eq_true nd,ok,Bool.and_true]⟩

theorem checkedImport (bytes : Inverse.Bytes raw)
    (ok : readMode m h back lim raw = some (cs,xs))
    (trace : validEvents (cs.map Normal.key) [0] xs es = true) :
    accepts h lim (cs.map Normal.key) [0] (capturedRows xs es) = true ∧
    Weighed.write h lim true true true cs [0] =
      some (external cs (fromImport cs (capturedRows xs es))) := by
  obtain ⟨good,e⟩ := sourceKeys bytes ok
  rw [eventOrder good e trace]
  exact ⟨completeOrder good e,fromPostorder bytes ok⟩

def checkLog (cs : List Item) (xs : List Child) (es : List Event) (ts : List Stages.Phase) :=
  let labels := names (cs.map Normal.key) [0] xs
  consistent xs && decide labels.Nodup && Output.captured cs [0] labels es ts

theorem traceParts {ts : List Stages.Phase}
    (checked : checkLog cs xs es ts = true) :
    validEvents (cs.map Normal.key) [0] xs es = true ∧
      Output.captured cs [0] (names (cs.map Normal.key) [0] xs) es ts = true := by
  simp only [checkLog,Bool.and_eq_true] at checked
  refine ⟨?_,checked.2⟩
  have events := checked.2
  simp only [Output.captured,Stages.check,Import.prepareEq,Stages.accept,Bool.and_eq_true] at events
  simp only [validEvents,Bool.and_eq_true]
  exact ⟨checked.1,events.1⟩

def fromEvents (cs : List Item) (xs : List Child) (es : List Event) (ts : List Stages.Phase) :=
  let a := Output.restored cs [0] ts
  let obs := (cachedOrder (cs.map Normal.key) [0]).map (Normal.view (capturedRows xs es).reverse)
  Normal.emit true true true a.starts (inject a obs)

theorem execution {ts : List Stages.Phase} (bytes : Inverse.Bytes raw)
    (ok : readMode m h back lim raw = some (cs,xs))
    (checked : checkLog cs xs es ts = true) :
    accepts h lim (cs.map Normal.key) [0] (capturedRows xs es) = true ∧
      Weighed.write h lim true true true cs [0] = some (fromEvents cs xs es ts) := by
  obtain ⟨tr,log⟩ := traceParts checked
  obtain ⟨proof,eq⟩ := checkedImport bytes ok tr
  have good := (Weighed.imported (sourceKeys bytes ok).1).1
  have same : Output.restored cs [0] ts = Weighed.arrange cs [0] := by
    rw [Weighed.schedule]
    exact Output.plan good (Output.suffixEq log)
  refine ⟨proof,?_⟩
  unfold fromEvents
  rw [same,cachedOrderEq]
  exact eq
end Cells.SharedGraph
#print axioms Cells.SharedGraph.emitted
#print axioms Cells.SharedGraph.sequence
#print axioms Cells.SharedGraph.inSource
#print axioms Cells.SharedGraph.eventOrder
#print axioms Cells.SharedGraph.obtainable
#print axioms Cells.SharedGraph.checkedImport
#print axioms Cells.SharedGraph.traceParts
#print axioms Cells.SharedGraph.execution

-- Equal rows with one name agree. A disagreement in depth is observable.
open Cells.SharedGraph in
#guard
  consistent [(0,[(1,[7])]),(0,[(1,[7])])]
open Cells.SharedGraph in
#guard
  !(consistent [(0,[(1,[7])]),(0,[(2,[7])])])
