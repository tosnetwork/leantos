import GraphModes
import Prefixes
namespace Cells.SharedGraph
open Layered (Item Wire)
open Cells.Union (Child)
variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs : List Child}
  {m : Mode} {raw : List Nat} {back : Bool}

theorem sourceKeys (bytes : Inverse.Bytes raw)
    (ok : readMode m h back lim raw = some (cs,xs)) :
    Forest.Good (cs.map Normal.key) [0] ∧ Normal.Evaluated h lim (cs.map Normal.key) xs := by
  obtain ⟨_,ne,_,_,⟨ws,g⟩,_⟩ := readWrite bytes ok
  obtain ⟨⟨rs,items⟩,p,e⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at e
  split at e
  · obtain ⟨wires,proj,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨table,built,e⟩ := Option.bind_eq_some_iff.mp e
    cases e
    have f : Layered.build h false lim 0 wires = some xs := by
      cases back
      · exact built
      rw [Layered.agree];exact built
    obtain ⟨v,q⟩ := Normal.keyed proj f
    refine ⟨⟨v,?_,?_,by simp⟩,q⟩
    · intro a ha; obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha;rfl
    · simp [Visit.starts,List.length_pos_iff,ne]
  contradiction

theorem guardedOrder (bytes : Inverse.Bytes raw)
    (ok : readMode m h back lim raw = some (cs,xs)) (label : Child → List Nat) :
    let a := Weighed.arrange cs [0]
    Classes.order cs [0] xs label = (a.starts,a.body) ∧
    Normal.normalize a.body a.starts = (a.starts,a.body) := by
  obtain ⟨g,e⟩ := sourceKeys bytes ok
  have e1 := Classes.sorted g e label
  have e2 := Weighed.canonical cs [0]
  have aux (z : List Nat × List Item) (eq : z = Normal.normalize cs [0]) :
      Classes.order cs [0] xs label = z ∧ Normal.normalize z.2 z.1 = z := by
    rw [eq];exact ⟨e1,Normal.twice g⟩
  exact aux _ e2

theorem transported (bytes : Inverse.Bytes raw)
    (ok : readMode m h back lim raw = some (cs,xs)) :
    let a := Weighed.arrange cs [0]
    ∃ ys ws, a.body.mapM Layered.project = some ws ∧
      Layered.build h false lim 0 ws = some ys ∧
      Layered.lookup xs [0] = Layered.lookup ys a.starts := by
  obtain ⟨g,e⟩ := sourceKeys bytes ok
  obtain ⟨dst,live⟩ := Index.active g
  have eq := Forest.canonical g
  have cov := Mixed.coverage g.valid dst.valid g.starts dst.starts eq live
  obtain ⟨ys,q⟩ := Normal.transport g.valid dst.valid e cov
  obtain ⟨ws,p,b⟩ := Normal.recovered (i:=0) dst.valid q
  simp only [List.drop_zero] at p b
  have obs := Normal.observations g dst e q eq
  change (Normal.normalize cs [0]).2.mapM Layered.project = some ws at p
  change Layered.lookup xs [0] = Layered.lookup ys (Normal.normalize cs [0]).1 at obs
  rw [← Weighed.canonical] at p obs
  exact ⟨ys,ws,p,b,obs⟩

open Weighed in
theorem editedRead {items : List Item} {rs : List Nat} {ws : List Wire}
    (starts : Forest.Good (items.map Normal.key) rs)
    (fit : Layered.fits (Normal.width rs items) (Normal.offset true rs items) rs items)
    (p : items.mapM Layered.project = some ws) (b : Layered.build h false lim 0 ws = some xs)
    (flags : List Bool) :
    ∃ out wires, decorate h lim items flags = some out ∧
      out.map Normal.key = items.map Normal.key ∧
      Layered.parse true true true (Normal.width rs out) (Normal.offset true rs out)
        (Normal.emit true true true rs out) = some (rs,out) ∧
      out.mapM Layered.project = some wires ∧
      ∀ back, Layered.build h back lim 0 wires = some xs := by
  let w := Normal.width rs items
  let f := StoredGraph.supply (selected flags) xs
  let edited := StoredGraph.put f 0 items
  let off := Normal.offset true rs edited
  have eq : edited.length = items.length := (StoredGraph.shape _ _).1
  have weq : Normal.width rs edited = w := by simp only [Normal.width,eq,w]
  have agreed := StoredGraph.supplied (selected flags) xs
  obtain ⟨a,d,_,_,n,nr,_,refs,v⟩ := fit
  have good : ∀ x ∈ edited, Layered.valid w x :=
    fun x mem => (StoredGraph.preserve p b v f agreed x mem).1
  have volumeBound := volume good d
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil rs starts.nonempty
  have pos : j < items.length := by simpa only [List.length_map] using starts.starts _ hj
  have mini := Layered.minSize w edited
  have bound := (Width.capacity _ 4).mp (Nat.le_trans ((Width.capacity _ w).mpr n) d)
  have size : 0 < Normal.lengthOf true rs edited ∧ Normal.lengthOf true rs edited < 256^8 := by
    unfold Normal.lengthOf Normal.scale
    rw [weq]
    simp only [ite_true]
    omega
  have lo : 0 < off := Width.positive size.1
  have hi : off ≤ 8 := (Width.capacity _ _).mpr size.2
  have body : (edited.flatMap (Layered.wire w)).length < 256^off := by
    have q := Width.fit (Normal.lengthOf true rs edited)
    change Normal.lengthOf true rs edited < 256^off at q
    unfold Normal.lengthOf Normal.scale at q
    rw [weq] at q
    simp only [ite_true] at q
    omega
  have dst : Layered.fits w off rs edited := ⟨a,d,lo,hi,eq ▸ n,nr,body,refs,good⟩
  refine ⟨edited,StoredGraph.rows f 0 ws,?_,(StoredGraph.shape _ _).2.1,?_,
    StoredGraph.projection p f 0,?_⟩
  · simp only [decorate,p,b,Option.bind_eq_bind,Option.bind_some];rfl
  · unfold Normal.emit
    rw [weq]
    exact Layered.roundtrip _ _ _ _ _ _ _ dst
  · intro dir
    have q := StoredGraph.rebuild b f
    rw [show StoredGraph.agrees f 0 xs = true from agreed] at q
    cases dir
    · exact q
    rw [←Layered.agree];exact q

theorem canonicalRead (bytes : Inverse.Bytes raw)
    (ok : readMode m h back lim raw = some (cs,xs)) :
    let a := Weighed.arrange cs [0]
    ∃ out wires ys, Weighed.write h lim true true true cs [0] =
        some (Normal.emit true true true a.starts out) ∧
      out.map Normal.key = a.body.map Normal.key ∧
      Layered.parse true true true (Normal.width a.starts out) (Normal.offset true a.starts out)
        (Normal.emit true true true a.starts out) = some (a.starts,out) ∧
      out.mapM Layered.project = some wires ∧
      (∀ dir, Layered.build h dir lim 0 wires = some ys) ∧
      Layered.lookup xs [0] = Layered.lookup ys a.starts := by
  obtain ⟨_,_,count,_,⟨_,g⟩,_⟩ := readWrite bytes ok
  obtain ⟨ys,ws,p,b,o⟩ := transported bytes ok
  have good := (sourceKeys bytes ok).1
  have available := Normal.available good
  have fit := Normal.fits available (Normal.outputLegal (cache:=true) good (fitsGraph g count))
  rw [←Weighed.canonical] at available fit
  obtain ⟨edited,wires,d,k,r,t,q⟩ := editedRead available fit p b (Weighed.arrange cs [0]).flags
  exact ⟨edited,wires,ys,by simp only [Weighed.write,d,Option.bind_eq_bind,Option.bind_some];rfl,
    k,r,t,q,o⟩
end Cells.SharedGraph
#print axioms Cells.SharedGraph.sourceKeys
#print axioms Cells.SharedGraph.guardedOrder
#print axioms Cells.SharedGraph.transported
#print axioms Cells.SharedGraph.editedRead
#print axioms Cells.SharedGraph.canonicalRead

-- A shared child survives normalization. A duplicate leaf is coalesced.
open Cells.SharedGraph in
#guard
  let a := Cells.Weighed.arrange [ordinary [] [1] [1,1], ordinary [] [2] []] [0]
  (a.body.length == 2 && a.starts == [0])
open Cells.SharedGraph in
#guard
  let xs := [ordinary [] [1] [1,2], ordinary [] [2] [], ordinary [] [2] []]
  (Cells.Weighed.arrange xs [0]).body.length == 2
