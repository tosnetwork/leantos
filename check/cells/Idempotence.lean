import R13Readback

namespace Cells.SharedGraph.Multiple
open Layered (Item)
open Cells.Union (Child)
variable {h : Roots.Hash} {lim : Nat} {cs out : List Item} {xs ys : List Child}
  {raw dst rs ss : List Nat} {back : Bool} {es : List Replay.Event} {ts : List Stages.Phase}
  {ks ds : List Record}

theorem reload (g : Forest.Good (cs.map Normal.key) rs)
    (same : out.map Normal.key = (Weighed.arrange cs rs).body.map Normal.key) :
    Import.load (out.map Normal.key) (Weighed.arrange cs rs).starts =
      Import.load (cs.map Normal.key) rs := by
  have k := Normal.canonicalKeys g
  rw [← Weighed.canonical] at k
  rw [same,k]
  have a : (Weighed.arrange cs rs).starts = (Fixed.canonical (cs.map Normal.key) rs).1 :=
    congrArg Prod.fst (Weighed.canonical cs rs)
  rw [a]
  exact Fixed.fixedImport g.valid g.plain g.starts g.nonempty
    (Weight.labels (Import.load (cs.map Normal.key) rs).2)

theorem sameWriter (eq : Import.load (out.map Normal.key) ss = Import.load (cs.map Normal.key) rs) :
    Weighed.write h lim true true true out ss = Weighed.write h lim true true true cs rs := by
  simp only [Weighed.write,Weighed.schedule,eq]

theorem subtable (src : Normal.Evaluated h lim (cs.map Normal.key) xs)
    (g : Forest.Good (cs.map Normal.key) rs)
    (same : out.map Normal.key = (Weighed.arrange cs rs).body.map Normal.key)
    (d : Forest.Good (out.map Normal.key) ss)
    (dstEval : Normal.Evaluated h lim (out.map Normal.key) ys) :
    ∀ x ∈ ys, x ∈ xs := by
  intro x hx
  obtain ⟨j,hj,hx⟩ := List.mem_iff_getElem.mp hx
  have b : j < (out.map Normal.key).length := by rwa [← dstEval.1]
  have len := b
  rw [same,List.length_map] at len
  obtain ⟨hi,e⟩ := routed g len
  rw [← same] at e
  have rel := Normal.single g.valid d.valid src dstEval (by simpa using hi) b e
  have bound : route (cs.map Normal.key) rs j < xs.length := by
    rw [src.1,List.length_map];exact hi
  rw [Normal.view,Normal.view,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem bound,
    Option.getD_some,Option.getD_some] at rel
  rw [← hx,← rel]
  exact List.getElem_mem bound

theorem restrict (ok : consistent xs = true) (sub : ∀ x ∈ ys, x ∈ xs) :
    consistent ys = true := by
  apply List.all_eq_true.mpr
  intro y hy
  have present : ∃ t, ys.find? (fun x => Classes.top x == Classes.top y) = some t := by
    cases e : ys.find? (fun x => Classes.top x == Classes.top y) with
    | none =>
      have f := List.find?_eq_none.mp e _ hy
      simp at f
    | some a => exact ⟨_,rfl⟩
  obtain ⟨x,hx⟩ := present
  have idX := beq_iff_eq.mp (List.all_eq_true.mp ok x (sub x (List.mem_of_find?_eq_some hx)))
  have idY := beq_iff_eq.mp (List.all_eq_true.mp ok y (sub y hy))
  have f := List.find?_some hx
  have same : Classes.top x = Classes.top y := beq_iff_eq.mp f
  change getRow xs (Classes.top x) = x at idX
  rw [same] at idX
  simp only [getRow,hx,Option.getD_some,beq_iff_eq]
  exact idX.symm.trans idY

theorem sameNames (g : Forest.Good ks rs) (d : Forest.Good ds ss)
    (src : Normal.Evaluated h lim ks xs) (target : Normal.Evaluated h lim ds ys)
    (eq : Import.load ds ss = Import.load ks rs) :
    names ds ss ys = names ks rs xs := by
  have evaluated := acceptIff.mp (completeOrder d target)
  rw [eq] at evaluated
  have same := (uniqueOrder g src).mp (acceptIff.mpr evaluated)
  exact congrArg (List.map Classes.top) same

theorem sameGraph (eq : Import.load ds ss = Import.load ks rs) (labels : List (List Nat)) :
    Replay.graph (Generate.rows ds ss) labels = Replay.graph (Generate.rows ks rs) labels := by
  have e := congrArg Prod.snd eq
  simp only [Import.load,Import.merge] at e
  simp only [Replay.graph,Generate.rows,Import.prepareEq,e]

theorem sameTrace (eq : Import.load (out.map Normal.key) ss = Import.load (cs.map Normal.key) rs)
    (labels : names (out.map Normal.key) ss ys = names (cs.map Normal.key) rs xs)
    (sub : ∀ x ∈ ys, x ∈ xs) (checked : checkLog rs cs xs es ts = true) :
    checkLog ss out ys es ts = true := by
  rw [checkIff] at checked ⊢
  simp only [validEvents,Bool.and_eq_true] at checked ⊢
  rw [labels,sameGraph eq,Generate.roots,eq]
  exact ⟨⟨⟨restrict checked.1.1.1 sub,checked.1.1.2⟩,checked.1.2⟩,checked.2⟩

theorem idempotent (bytes : Inverse.Bytes raw) (ok : run h back lim raw = some (es,ts,dst)) :
    ∀ dir, run h dir lim dst = some (es,ts,dst) := by
  obtain ⟨roots,items,table,read,_⟩ := domain.mp ⟨_,ok⟩
  obtain ⟨out,ys,same,r,_⟩ := preserved bytes read ok
  obtain ⟨g,src⟩ := keys read
  obtain ⟨checked,wr⟩ := (rawUnique read).mp ok
  have eq := reload g same
  intro dir
  obtain ⟨d,tgt⟩ := keys (r dir)
  have sub := subtable src g same d tgt
  have labels := sameNames g d src tgt eq
  exact (rawUnique (r dir)).mpr ⟨sameTrace eq labels sub checked,(sameWriter eq).trans wr⟩

-- Each pass consumes exactly the bytes returned by its predecessor.
abbrev Result := List Replay.Event × List Stages.Phase × List Nat

def rewriteAll (h : Roots.Hash) (lim : Nat) : List Bool → Result → Option Result
  | [], r => some r
  | dir :: dirs, r => (run h dir lim r.2.2).bind (rewriteAll h lim dirs)

theorem repeated (bytes : Inverse.Bytes raw) (ok : run h back lim raw = some (es,ts,dst))
    (dirs : List Bool) :
    rewriteAll h lim dirs (es,ts,dst) = some (es,ts,dst) := by
  induction dirs with
  | nil => rfl
  | cons dir dirs ih =>
    simp only [rewriteAll,idempotent bytes ok dir,Option.bind_some,ih]

theorem pipeline (bytes : Inverse.Bytes raw) (dirs : List Bool) :
    (run h back lim raw).bind (rewriteAll h lim dirs) = run h back lim raw := by
  cases e : run h back lim raw with
  | none => rfl
  | some r =>
    obtain ⟨a,b,c⟩ := r
    exact repeated bytes e dirs
end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.repeated
#print axioms Cells.SharedGraph.Multiple.pipeline
#print axioms Cells.SharedGraph.Multiple.reload
#print axioms Cells.SharedGraph.Multiple.sameWriter
#print axioms Cells.SharedGraph.Multiple.subtable
#print axioms Cells.SharedGraph.Multiple.restrict
#print axioms Cells.SharedGraph.Multiple.sameNames
#print axioms Cells.SharedGraph.Multiple.sameGraph
#print axioms Cells.SharedGraph.Multiple.sameTrace
#print axioms Cells.SharedGraph.Multiple.idempotent

-- Exercise repeated rewriting with both traversal directions.
open Cells.SharedGraph in
#guard
  let h := fun _ : List Nat => List.replicate 32 0
  let raw := Cells.Normal.emit false false false [0] [ordinary [] [8] []]
  match Multiple.run h true 8 raw with
  | some r => (Multiple.rewriteAll h 8 [false,true] r).map (fun t => t.2.2) == some r.2.2
  | none => false
open Cells.SharedGraph in
#guard
  (Multiple.rewriteAll (fun _ => List.replicate 32 0) 8 [true] ([],[],[])).isNone
