import Canonical

namespace Cells.SharedGraph
open Layered (Item Wire)
open Cells.Union (Child)
variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs : List Child}
  {m : Mode} {raw : List Nat} {back : Bool}

def inject (a : Weighed.Plan) (observed : List Child) :=
  StoredGraph.put (StoredGraph.supply (Weighed.selected a.flags) observed) 0 a.body

def external (cs : List Item) (observed : List Child) :=
  let a := Weighed.arrange cs [0]
  Normal.emit true true true a.starts (inject a observed)

theorem sameKeys {ds : List Item} {ys : List Child}
    (v : Depth.Valid (cs.map Normal.key))
    (src : Normal.Evaluated h lim (cs.map Normal.key) xs)
    (dst : Normal.Evaluated h lim (ds.map Normal.key) ys)
    (keys : cs.map Normal.key = ds.map Normal.key) : xs = ys := by
  rw [←keys] at dst
  refine List.ext_getElem (src.1.trans dst.1.symm) ?_
  intro i hi hj
  have j : i < (cs.map Normal.key).length := by rwa [←src.1]
  simpa [Normal.view,hi,hj] using Normal.single v v src dst j j rfl

theorem suppliedWrite (bytes : Inverse.Bytes raw)
    (ok : readMode m h back lim raw = some (cs,xs))
    (keys : cs.map Normal.key = (Weighed.arrange cs [0]).body.map Normal.key) :
    Weighed.write h lim true true true cs [0] = some (external cs xs) := by
  obtain ⟨g,src⟩ := sourceKeys bytes ok
  obtain ⟨ys,ws,p,b,_⟩ := transported bytes ok
  have e := sameKeys g.valid src (Normal.keyed p b).2 keys
  subst ys
  simp only [Weighed.write,Weighed.decorate,p,b,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem exactEnvelope {data : List Nat} {items : List Item} {rs : List Nat} {w z : Nat}
    (bytes : Inverse.Bytes data) (widths : Inverse.Widths w z)
    (p : Layered.parse true true true w z data = some (rs,items)) :
    Layered.fits w z rs items := by
  unfold Layered.parse at p
  split at p
  · rename_i roots' items' q
    split at p
    · cases p
      exact Normal.candidateFit bytes widths q
    contradiction
  contradiction

theorem rejectPrefix {data : List Nat} {items : List Item} {rs : List Nat} {w z n : Nat}
    (bytes : Inverse.Bytes data) (widths : Inverse.Widths w z)
    (p : Layered.parse true true true w z data = some (rs,items))
    (lt : n < data.length) (k : Boundary.Reader) :
    Boundary.isolate k true true w z (data.take n) = none := by
  have fit := exactEnvelope bytes widths p
  have partialBytes : Inverse.Bytes (data.take n) :=
    fun a ha => bytes a (List.mem_of_mem_take ha)
  exact Prefixes.cut fit partialBytes
    ((List.take_append_drop n data).trans (Layered.exactFrame _ _ _ _ _ _ _ _ p).symm)
    (by rw [← List.length_pos_iff,List.length_drop];omega) k

def bounded (n : Nat) (rs : List Nat) (items : List Item) :=
  let off := Normal.offset true rs items
  let dst := Normal.emit true true true rs items
  Normal.width rs items = 1 ∧ 0 < off ∧ off ≤ 3 ∧ items.length ≤ n ∧
    dst.length ≤ 17 + 285*n ∧ Inverse.Bytes dst ∧
    ∀ i < dst.length, ∀ k, Boundary.isolate k true true 1 off (dst.take i) = none

theorem measure {n : Nat} {rs : List Nat} {items : List Item}
    (total : n ≤ 255) (count : items.length ≤ n) (arity : rs.length = 1) (roots : ∀ j ∈ rs, j < 256)
    (valid : ∀ x ∈ items, Layered.valid 1 x ∧ Inverse.Bytes x.2.2)
    (nonempty : 0 < items.length) : bounded n rs items := by
  have width : Normal.width rs items = 1 := by
    unfold Normal.width
    have p := Width.positive (n:=max items.length rs.length) (by omega)
    have q := (Width.capacity (max items.length rs.length) 1).mpr (by simp;omega)
    omega
  have good := fun x hx => (valid x hx).1
  have vol := Weighed.volume good (by decide)
  have lower := Layered.minSize 1 items
  let off := Normal.offset true rs items
  have scale : Normal.lengthOf true rs items = 2*(items.flatMap (Layered.wire 1)).length := by
    simp only [Normal.lengthOf,Normal.scale,width,ite_true]
  have z : 0 < off := Width.positive (by rw [scale];omega)
  have cap : off ≤ 3 := (Width.capacity _ _).mpr (by rw [scale];omega)
  have data : (items.flatMap (Layered.wire 1)).length < 256^off := by
    have fit := Width.fit (Normal.lengthOf true rs items)
    change Normal.lengthOf true rs items < 256^off at fit
    rw [scale] at fit
    omega
  have f : Layered.fits 1 off rs items := by
    refine ⟨by decide,by decide,z,by omega,?_,by simp [arity],data,?_,good⟩
    · omega
    · intro j hj
      exact roots j hj
  have bytes : Inverse.Bytes (Layered.frame true true true 1 off rs items) :=
    Overlay.boundedFrame f (fun x hx => (valid x hx).2)
  unfold bounded Normal.emit
  simp only [width]
  refine ⟨trivial,z,cap,count,?_,bytes,?_⟩
  · change (Layered.frame true true true 1 off rs items).length ≤ _
    simp only [Layered.frame,ite_true,List.length_append,Frames.checksumLength,
      List.length_cons,List.length_nil,Frame.emitLength,Frames.manyLength,Layered.indexLength,arity]
    have mul := Nat.mul_le_mul_left items.length cap
    omega
  · intro i hi k
    exact rejectPrefix bytes ⟨by decide,by decide,z,by omega⟩
      (Layered.roundtrip _ _ _ _ _ _ _ f) hi k

theorem limitOutput (bytes : Inverse.Bytes raw)
    (ok : readMode m h back lim raw = some (cs,xs)) :
    let a := Weighed.arrange cs [0]
    ∃ out, Weighed.write h lim true true true cs [0] =
        some (Normal.emit true true true a.starts out) ∧ bounded cs.length a.starts out := by
  obtain ⟨_,_,cap,_,⟨_,g⟩,_⟩ := readWrite bytes ok
  obtain ⟨ys,ws,p,b,_⟩ := transported bytes ok
  let a := Weighed.arrange cs [0]
  have src := (sourceKeys bytes ok).1
  have smaller : (Normal.normalize cs [0]).2.length ≤ cs.length := by
    simpa [Normal.normalize] using Normal.smaller src
  have len : [0].length = (Normal.normalize cs [0]).1.length := Mixed.arity (Forest.canonical src)
  have available := Normal.available src
  have fit := Normal.fits available (Normal.outputLegal (cache:=true) src (fitsGraph g cap))
  rw [← Weighed.canonical] at smaller len available fit
  change a.body.length ≤ cs.length at smaller
  change 1 = a.starts.length at len
  have start : ∀ j ∈ a.starts, j < a.body.length :=
    fun j hj => by simpa only [List.length_map] using available.starts j hj
  have w : Normal.width a.starts a.body = 1 := by
    unfold Normal.width
    have q := (Width.capacity (max a.body.length a.starts.length) 1).mpr (by omega)
    have u := Width.positive (n:=max a.body.length a.starts.length) (by omega)
    omega
  have valid : ∀ x ∈ a.body, Layered.valid 1 x := by
    rw [←w];exact fit.2.2.2.2.2.2.2.2
  let f := StoredGraph.supply (Weighed.selected a.flags) ys
  have props := StoredGraph.preserve p b valid f (StoredGraph.supplied _ _)
  have eq : (inject a ys).length = a.body.length := (StoredGraph.shape f _).1
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil a.starts available.nonempty
  have pos := start j hj
  refine ⟨inject a ys,?_,measure cap (by omega) len.symm
    (fun i hi => Nat.lt_of_lt_of_le (start i hi) (by omega)) props (by omega)⟩
  simp only [Weighed.write,Weighed.decorate,p,b,Option.bind_eq_bind,Option.bind_some]
  rfl

-- Moving or merging rows only requires witnesses for selected observations.
theorem routedWrite (bytes : Inverse.Bytes raw)
    (ok : readMode m h back lim raw = some (cs,xs)) (supplied : List Child)
    (route : ∀ j, Weighed.selected (Weighed.arrange cs [0]).flags j = true →
      j < (Weighed.arrange cs [0]).body.length ∧ ∃ i < cs.length,
        Forest.term (cs.map Normal.key) i =
          Forest.term ((Weighed.arrange cs [0]).body.map Normal.key) j ∧
        Normal.view supplied j = Normal.view xs i) :
    Weighed.write h lim true true true cs [0] = some (external cs supplied) := by
  obtain ⟨g,src⟩ := sourceKeys bytes ok
  obtain ⟨ys,ws,p,b,_⟩ := transported bytes ok
  obtain ⟨v,dst⟩ := Normal.keyed p b
  let a := Weighed.arrange cs [0]
  have matchFields : StoredGraph.supply (Weighed.selected a.flags) ys =
      StoredGraph.supply (Weighed.selected a.flags) supplied := by
    funext j
    unfold StoredGraph.supply
    split
    · rename_i active
      obtain ⟨hj,i,hi,e,r⟩ := route j active
      have pair := Normal.single g.valid v src dst (i:=i) (j:=j)
        (by simpa only [List.length_map]) (by simpa only [List.length_map]) e
      have same := r.trans pair
      exact congrArg (fun x : Child => Special.fields x.2) same.symm
    · rfl
  simp only [Weighed.write,Weighed.decorate,p,b,Option.bind_eq_bind,Option.bind_some]
  unfold a at matchFields
  rw [matchFields]
  rfl
end Cells.SharedGraph
#print axioms Cells.SharedGraph.sameKeys
#print axioms Cells.SharedGraph.suppliedWrite
#print axioms Cells.SharedGraph.exactEnvelope
#print axioms Cells.SharedGraph.rejectPrefix
#print axioms Cells.SharedGraph.measure
#print axioms Cells.SharedGraph.limitOutput
#print axioms Cells.SharedGraph.routedWrite

-- A forced storage flag adds a full level. Without selection a leaf ignores the supplied table.
open Cells.SharedGraph in
#guard
  let a := Cells.Weighed.arrange [ordinary [] [5] []] [0]
  let rows := inject { a with flags := [true] } [(0,[(0,List.replicate 32 7)])]
  rows.map (fun x => x.2.2.length) == [34]
open Cells.SharedGraph in
#guard
  let a := [ordinary [] [5] []]
  external a [(0,[(0,List.replicate 32 7)])] == external a []
