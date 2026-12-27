import EntryTrace

namespace Cells.SharedGraph.Multiple
open Layered (Item Wire)
open Cells.Union (Child)
open Replay (Event)
open Stages (Phase)

variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs : List Child}
  {raw dst : List Nat} {back : Bool} {es : List Event} {ts : List Phase}

variable {rs : List Nat} {j : Nat}

def external (rs : List Nat) (cs : List Item) (observed : List Child) :=
  let a := Weighed.arrange cs rs
  Normal.emit true true true a.starts (inject a observed)

theorem orderSize (cs : List Item) :
    (Weighed.arrange cs rs).body.length = (finalOrder (cs.map Normal.key) rs).length := by
  rw [Weighed.schedule]
  simp only [Weighed.plan,Weight.stagesEq,Visit.rewrite,List.length_map]
  rfl

theorem selectedBound (cs : List Item)
    (flag : Weighed.selected (Weighed.arrange cs rs).flags j = true) :
    j < (Weighed.arrange cs rs).body.length := by
  rw [Weighed.schedule] at flag ⊢
  apply Nat.lt_of_not_ge;intro bad
  unfold Weighed.selected at flag
  rw [List.getElem?_eq_none (by rw [Weighed.flags];omega)] at flag
  contradiction

theorem routed (g : Forest.Good (cs.map Normal.key) rs)
    (hj : j < (Weighed.arrange cs rs).body.length) :
    let i := route (cs.map Normal.key) rs j
    i < cs.length ∧ Forest.term (cs.map Normal.key) i =
      Forest.term ((Weighed.arrange cs rs).body.map Normal.key) j := by
  rw [orderSize] at hj
  obtain ⟨hi,eq⟩ := viaOrder g hj
  have keys := Normal.canonicalKeys g
  rw [←Weighed.canonical] at keys
  dsimp only at keys ⊢
  rw [keys]
  exact ⟨by simpa using hi,eq⟩

def reorderTable (rs : List Nat) (cs : List Item) (xs : List Child) :=
  let keys := cs.map Normal.key
  (List.range (finalOrder keys rs).length).map fun j => Normal.view xs (route keys rs j)

def fromImport (rs : List Nat) (cs : List Item) (seen : List Child) :=
  (finalOrder (cs.map Normal.key) rs).map (Normal.view seen.reverse)

theorem observationOrder (g : Forest.Good (cs.map Normal.key) rs) :
    fromImport rs cs (importedTable (cs.map Normal.key) rs xs) = reorderTable rs cs xs := by
  let ks := cs.map Normal.key
  have bound : ∀ j ∈ finalOrder ks rs, j < (retained ks rs).length := by
    intro j hj
    have a := (Weighed.imported g).1
    have reach := (Visit.exactDomain a.valid a.starts
      (Weight.labels (Import.load ks rs).2)).mp hj
    have b := Visit.reachBound a.valid a.starts reach
    simpa [ks,Import.load,Import.merge,Import.compact,retained] using b
  exact permute (finalOrder ks rs) (retained ks rs) (origin ks rs) xs bound

def checkLog (rs : List Nat) (cs : List Item) (xs : List Child) (es : List Event) (ts : List Stages.Phase) :=
  let labels := names (cs.map Normal.key) rs xs
  consistent xs && decide labels.Nodup && Output.captured cs rs labels es ts

theorem traceParts {ts : List Stages.Phase}
    (checked : checkLog rs cs xs es ts = true) :
    validEvents (cs.map Normal.key) rs xs es = true ∧
      Output.captured cs rs (names (cs.map Normal.key) rs xs) es ts = true := by
  simp only [checkLog,Bool.and_eq_true] at checked
  refine ⟨?_,checked.2⟩
  have events := checked.2
  simp only [Output.captured,Stages.check,Import.prepareEq,Stages.accept,Bool.and_eq_true] at events
  simp only [validEvents,Bool.and_eq_true]
  exact ⟨checked.1,events.1⟩

def fromEvents (rs : List Nat) (cs : List Item) (xs : List Child) (es : List Event) (ts : List Stages.Phase) :=
  let a := Output.restored cs rs ts
  let obs := (cachedOrder (cs.map Normal.key) rs).map (Normal.view (capturedRows xs es).reverse)
  Normal.emit true true true a.starts (inject a obs)

theorem checkIff :
    checkLog rs cs xs es ts = true ↔
      validEvents (cs.map Normal.key) rs xs es = true ∧
      ts = Stages.suffix (Import.load (cs.map Normal.key) rs).2
        (Import.load (cs.map Normal.key) rs).1 es := by
  simp only [checkLog,validEvents,Output.captured,Stages.check,Import.prepareEq,
    Stages.accept,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => decide_eq_true_eq.to_iff

theorem admission (g : Forest.Good (cs.map Normal.key) rs) :
    checkLog rs cs xs es ts = true ↔ schedule (cs.map Normal.key) rs xs = some (es,ts) := by
  rw [checkIff]
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨l,p,h,u,rfl⟩ := scheduled g (Bool.and_eq_true_iff.mp v).1
    rw [eventUnique v u]
    exact h
  · intro e
    have ok : ready (cs.map Normal.key) rs xs = true := by
      by_cases no : ready (cs.map Normal.key) rs xs = true
      · exact no
      simp [schedule,no] at e
    obtain ⟨l,p,h,u,r⟩ := scheduled g ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans h))
    exact ⟨u,r⟩

def decode (h : Roots.Hash) (back : Bool) (lim : Nat) (raw : List Nat) := do
  let (x,_) ← Prefixes.parseGeneric raw
  let (rs,items) ← Layered.parse x.idx x.crc x.cache x.w x.z raw
  if rs.isEmpty || !(rs.all (· < items.length)) || x.cache && !x.idx || x.w == 0 || x.w > 4 ||
      x.z == 0 || x.z > 8 ||
      (x.idx && !(Layered.entries x.cache x.w (rs ++ items.flatMap (fun (a : Item) => a.1.refs)) 0 0 items).all
        (· < 256^x.z)) then none else
  let wires ← items.mapM Layered.project
  let ys ← Layered.build h back lim 0 wires
  return (rs,items,ys)

def run (h : Roots.Hash) (back : Bool) (lim : Nat) (raw : List Nat) := do
  let (rs,items,table) ← decode h back lim raw
  let (events,phases) ← schedule (items.map Normal.key) rs table
  return (events,phases,fromEvents rs items table events phases)

theorem keys (ok : decode h back lim raw = some (rs,cs,xs)) :
    Forest.Good (cs.map Normal.key) rs ∧ Normal.Evaluated h lim (cs.map Normal.key) xs := by
  obtain ⟨⟨x,_⟩,_,e⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨roots,items⟩,_,e⟩ := Option.bind_eq_some_iff.mp e
  dsimp only at e
  split at e
  · contradiction
  next guard =>
    obtain ⟨wires,proj,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨table,built,e⟩ := Option.bind_eq_some_iff.mp e
    cases e
    have ne : rs ≠ [] := by intro r;subst rs;simp at guard
    have valid : rs.all (· < cs.length) = true := by
      by_cases good : rs.all (· < cs.length) = true
      · exact good
      simp [good] at guard
    have f : Layered.build h false lim 0 wires = some xs := by
      cases back
      · exact built
      rw [Layered.agree];exact built
    obtain ⟨v,q⟩ := Normal.keyed proj f
    refine ⟨⟨v,?_,?_,ne⟩,q⟩
    · intro a ha; obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha;rfl
    · intro i hi;simpa using List.all_eq_true.mp valid i hi

theorem transported (ok : decode h back lim raw = some (rs,cs,xs)) :
    let a := Weighed.arrange cs rs
    ∃ ys ws, a.body.mapM Layered.project = some ws ∧
      Layered.build h false lim 0 ws = some ys ∧
      Layered.lookup xs rs = Layered.lookup ys a.starts := by
  obtain ⟨g,e⟩ := keys ok
  obtain ⟨dst,live⟩ := Index.active g
  have eq := Forest.canonical g
  have cov := Mixed.coverage g.valid dst.valid g.starts dst.starts eq live
  obtain ⟨ys,q⟩ := Normal.transport g.valid dst.valid e cov
  obtain ⟨ws,p,b⟩ := Normal.recovered (i:=0) dst.valid q
  simp only [List.drop_zero] at p b
  have obs := Normal.observations g dst e q eq
  change (Normal.normalize cs rs).2.mapM Layered.project = some ws at p
  change Layered.lookup xs rs = Layered.lookup ys (Normal.normalize cs rs).1 at obs
  rw [← Weighed.canonical] at p obs
  exact ⟨ys,ws,p,b,obs⟩


theorem routedWrite (ok : decode h back lim raw = some (rs,cs,xs)) (supplied : List Child)
    (route : ∀ j, Weighed.selected (Weighed.arrange cs rs).flags j = true →
      j < (Weighed.arrange cs rs).body.length ∧ ∃ i < cs.length,
        Forest.term (cs.map Normal.key) i =
          Forest.term ((Weighed.arrange cs rs).body.map Normal.key) j ∧
        Normal.view supplied j = Normal.view xs i) :
    Weighed.write h lim true true true cs rs = some (external rs cs supplied) := by
  obtain ⟨g,src⟩ := keys ok
  obtain ⟨ys,ws,p,b,_⟩ := transported ok
  obtain ⟨v,dst⟩ := Normal.keyed p b
  let a := Weighed.arrange cs rs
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

theorem automatic (ok : decode h back lim raw = some (rs,cs,xs)) :
    Weighed.write h lim true true true cs rs = some (external rs cs (reorderTable rs cs xs)) := by
  apply routedWrite ok
  intro j flag
  have bound := selectedBound cs flag
  have t := routed (keys ok).1 bound
  refine ⟨bound,_,t.1,t.2,?_⟩
  rw [orderSize] at bound
  dsimp only [reorderTable]
  simp only [Normal.view,List.getElem?_map,List.getElem?_range,bound,Option.map_some,
    Option.getD_some]


theorem fromPostorder (ok : decode h back lim raw = some (rs,cs,xs)) :
    Weighed.write h lim true true true cs rs =
      some (external rs cs (fromImport rs cs (importedTable (cs.map Normal.key) rs xs))) := by
  rw [observationOrder (keys ok).1]
  exact automatic ok


theorem checkedImport (ok : decode h back lim raw = some (rs,cs,xs))
    (trace : validEvents (cs.map Normal.key) rs xs es = true) :
    accepts h lim (cs.map Normal.key) rs (capturedRows xs es) = true ∧
    Weighed.write h lim true true true cs rs =
      some (external rs cs (fromImport rs cs (capturedRows xs es))) := by
  obtain ⟨good,e⟩ := keys ok
  rw [eventOrder good e trace]
  exact ⟨completeOrder good e,fromPostorder ok⟩


theorem execution {ts : List Stages.Phase} (ok : decode h back lim raw = some (rs,cs,xs))
    (checked : checkLog rs cs xs es ts = true) :
    accepts h lim (cs.map Normal.key) rs (capturedRows xs es) = true ∧
      Weighed.write h lim true true true cs rs = some (fromEvents rs cs xs es ts) := by
  obtain ⟨tr,log⟩ := traceParts checked
  obtain ⟨proof,eq⟩ := checkedImport ok tr
  have good := (Weighed.imported (keys ok).1).1
  have same : Output.restored cs rs ts = Weighed.arrange cs rs := by
    rw [Weighed.schedule]
    exact Output.plan good (Output.suffixEq log)
  refine ⟨proof,?_⟩
  unfold fromEvents
  rw [same,cachedOrderEq]
  exact eq

theorem rawIff {dst : List Nat} (read : decode h back lim raw = some (rs,cs,xs)) :
    run h back lim raw = some (es,ts,dst) ↔
    checkLog rs cs xs es ts = true ∧ dst = fromEvents rs cs xs es ts := by
  rw [admission (keys read).1]
  unfold run
  rw [read]
  cases eq : schedule (cs.map Normal.key) rs xs with
  | none => simp [eq]
  | some pair =>
    obtain ⟨a,b⟩ := pair
    simp [eq]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩;exact ⟨⟨rfl,rfl⟩,rfl⟩
    · rintro ⟨⟨rfl,rfl⟩,rfl⟩;exact ⟨rfl,rfl,rfl⟩

theorem entryTotal (read : decode h back lim raw = some (rs,cs,xs))
    (labels : ready (cs.map Normal.key) rs xs = true) :
    ∃ log phases dst, run h back lim raw = some (log,phases,dst) ∧
      checkLog rs cs xs log phases = true ∧
      accepts h lim (cs.map Normal.key) rs (capturedRows xs log) = true ∧
      Weighed.write h lim true true true cs rs = some dst := by
  have g := (keys read).1
  obtain ⟨l,p,eq,_⟩ := scheduled g labels
  have ok := (admission g).mpr eq
  exact ⟨l,p,_,(rawIff read).mpr ⟨ok,rfl⟩,ok,execution read ok⟩

theorem rawUnique (read : decode h back lim raw = some (rs,cs,xs))
    {dst : List Nat} :
    run h back lim raw = some (es,ts,dst) ↔
      checkLog rs cs xs es ts = true ∧
      Weighed.write h lim true true true cs rs = some dst := by
  rw [rawIff read]
  refine and_congr_right fun c => ?_
  rw [(execution read c).2,Option.some.injEq,eq_comm]

theorem domain :
    (∃ result, run h back lim raw = some result) ↔
      ∃ roots items table, decode h back lim raw = some (roots,items,table) ∧
        ready (items.map Normal.key) roots table = true := by
  constructor
  · rintro ⟨⟨a,b,d⟩,ok⟩
    cases read : decode h back lim raw with
    | none => simp [run,read] at ok
    | some pair =>
      obtain ⟨roots,items,table⟩ := pair
      have c := ((rawIff read).mp ok).1
      exact ⟨roots,items,table,rfl,(Bool.and_eq_true_iff.mp c).1⟩
  · rintro ⟨roots,items,table,read,labels⟩
    obtain ⟨_,_,_,e,_⟩ := entryTotal read labels
    exact ⟨_,e⟩


theorem rootOrder (checked : checkLog rs cs xs es ts = true) :
    es.filterMap Replay.finished = Generate.roots (cs.map Normal.key) rs ∧
      ts.filterMap Stages.start = es.filterMap Replay.finished := by
  obtain ⟨valid,suffix⟩ := checkIff.mp checked
  simp only [validEvents,Bool.and_eq_true,decide_eq_true_eq] at valid
  have walk := (Replay.exactTrace (g:=Replay.graph (Generate.rows (cs.map Normal.key) rs)
    (names (cs.map Normal.key) rs xs)) valid.1.2).mp valid.2
  have done : es.filterMap Replay.finished = Generate.roots (cs.map Normal.key) rs :=
    Replay.roots walk
  rw [Stages.begins suffix,done]
  exact ⟨rfl,rfl⟩

theorem strictGate (ok : decode h back lim raw = some (rs,cs,xs)) :
    ∃ x rest, Prefixes.parseGeneric raw = some (x,rest) ∧
      Layered.frame x.idx x.crc x.cache x.w x.z rs cs = raw ∧
      Layered.load h back lim x.idx x.crc x.cache x.w x.z raw =
        (if (Layered.lookup xs rs).all (fun y => y.1 == 0)
         then some (Layered.lookup xs rs) else none) := by
  obtain ⟨g,eval⟩ := keys ok
  have links : Layered.children 0 xs rs = some (Layered.lookup xs rs) := by
    simp [Layered.linkIff,eval.1,Layered.lookup]
    simpa [Visit.starts] using g.starts
  obtain ⟨⟨x,rest⟩,header,e⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨roots,items⟩,p,e⟩ := Option.bind_eq_some_iff.mp e
  dsimp only at e
  split at e
  · contradiction
  next guard =>
    obtain ⟨wires,proj,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨table,built,e⟩ := Option.bind_eq_some_iff.mp e
    cases e
    refine ⟨x,rest,header,Layered.exactFrame _ _ _ _ _ _ _ _ p,?_⟩
    unfold Layered.load
    rw [p]
    simp only [Option.bind_eq_bind,Option.bind_some]
    split
    · rename_i bad
      simp only [Bool.or_eq_true,not_or] at guard bad
      exact False.elim (by grind)
    have ne : rs.isEmpty = false := by cases rs with
      | nil => exact False.elim (g.nonempty rfl)
      | cons => rfl
    simp [proj,Layered.roots,built,links]
    rw [ne]
    rfl

theorem rootCount (checked : checkLog rs cs xs es ts = true) :
    (es.filterMap Replay.finished).length = rs.length ∧
    (ts.filterMap Stages.start).length = rs.length := by
  obtain ⟨f,s⟩ := rootOrder checked
  rw [s,f]
  simp [Generate.roots,Import.load,Import.merge,Import.post,Visit.rewrite]

end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.orderSize
#print axioms Cells.SharedGraph.Multiple.selectedBound
#print axioms Cells.SharedGraph.Multiple.routed
#print axioms Cells.SharedGraph.Multiple.observationOrder
#print axioms Cells.SharedGraph.Multiple.traceParts
#print axioms Cells.SharedGraph.Multiple.checkIff
#print axioms Cells.SharedGraph.Multiple.admission
#print axioms Cells.SharedGraph.Multiple.keys
#print axioms Cells.SharedGraph.Multiple.transported
#print axioms Cells.SharedGraph.Multiple.routedWrite
#print axioms Cells.SharedGraph.Multiple.automatic
#print axioms Cells.SharedGraph.Multiple.fromPostorder
#print axioms Cells.SharedGraph.Multiple.checkedImport
#print axioms Cells.SharedGraph.Multiple.execution
#print axioms Cells.SharedGraph.Multiple.rawIff
#print axioms Cells.SharedGraph.Multiple.entryTotal
#print axioms Cells.SharedGraph.Multiple.rawUnique
#print axioms Cells.SharedGraph.Multiple.domain
#print axioms Cells.SharedGraph.Multiple.rootOrder
#print axioms Cells.SharedGraph.Multiple.strictGate
#print axioms Cells.SharedGraph.Multiple.rootCount

-- Preserve the declared root order. Reject an out-of-range root.
open Cells.SharedGraph in
#guard
  let raw := Cells.Normal.emit false false false [1,0] [ordinary [] [7] [],ordinary [] [8] []]
  (Multiple.decode (fun _ => List.replicate 32 0) false 8 raw).map Prod.fst == some [1,0]
open Cells.SharedGraph in
#guard
  let raw := Cells.Normal.emit false false false [1] [ordinary [] [7] []]
  (Multiple.decode (fun _ => List.replicate 32 0) true 8 raw).isNone
