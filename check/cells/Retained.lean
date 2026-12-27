import CanonicalOrder

namespace Cells.SharedGraph.Multiple
open Layered (Item)
open Cells.Union (Child)
variable {h : Roots.Hash} {lim : Nat} {cs ds : List Item} {xs ys : List Child}
  {raw alt dst other rs ss : List Nat} {back dir : Bool}
  {es fs : List Replay.Event} {ts us : List Stages.Phase} {ks : List Record}

def liveSchedule (ks : List Record) (rs : List Nat) (xs : List Child) := do
  if (names ks rs xs).Nodup then
    let (_,events) ← Generate.make ks rs (names ks rs xs)
    let pre := Import.post ks rs
    let cache := Import.prepare pre.2
    let q := (pre.1.map (Reindex.slot cache.1),cache.2)
    return (events,Stages.suffix q.2 q.1 events)
  else none

def liveRun (h : Roots.Hash) (back : Bool) (lim : Nat) (raw : List Nat) := do
  let (roots,items,table) ← decode h back lim raw
  let (events,phases) ← liveSchedule (items.map Normal.key) roots table
  let rows := importedTable (items.map Normal.key) roots table
  return (events,phases,fromEvents roots items rows events phases)

theorem distinctLookup (ok : (xs.map Classes.top).Nodup) :
    (xs.map Classes.top).map (getRow xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at ok
    rw [List.map_cons,List.map_cons]
    congr 1
    · simp [getRow]
    · refine Eq.trans (List.map_congr_left ?_) (ih ok.2)
      intro y hy
      have ne : Classes.top x ≠ y := by intro e;rw [← e] at hy;exact ok.1 hy
      simp [getRow,ne]

theorem liveTotal (g : Forest.Good ks rs) (nd : (names ks rs xs).Nodup) :
    ∃ log phases, liveSchedule ks rs xs = some (log,phases) ∧
      log.filterMap insertedName = names ks rs xs ∧
      phases = Stages.suffix (Import.load ks rs).2 (Import.load ks rs).1 log := by
  have len : (names ks rs xs).length = (Import.load ks rs).2.length := by
    simp [names,importedTable,retained,Import.load,Import.merge,Import.compact]
  obtain ⟨log,e,yes,_⟩ := Generate.produced g nd len
  have w := (Replay.exactTrace (g:=Replay.graph (Generate.rows ks rs) (names ks rs xs)) nd).mp yes
  exact ⟨log,_,by simp [liveSchedule,nd,e,Import.prepareEq,Import.load,Import.merge],sequence w,rfl⟩

theorem liveResult (read : decode h back lim raw = some (rs,cs,xs))
    (nd : (names (cs.map Normal.key) rs xs).Nodup) :
    ∃ log phases bytes, liveRun h back lim raw = some (log,phases,bytes) ∧
      Weighed.write h lim true true true cs rs = some bytes := by
  obtain ⟨log,phases,s,inserted,suffix⟩ := liveTotal (keys read).1 nd
  let rows := importedTable (cs.map Normal.key) rs xs
  refine ⟨log,phases,fromEvents rs cs rows log phases,?_,?_⟩
  · simp [liveRun,read,s,rows]
  have same : Output.restored cs rs phases = Weighed.arrange cs rs := by
    rw [Weighed.schedule]
    exact Output.plan (Weighed.imported (keys read).1).1 suffix
  have cap : capturedRows rows log = rows := by
    rw [capturedRows,inserted]
    exact distinctLookup nd
  rw [fromEvents,same,cachedOrderEq,cap]
  exact fromPostorder read

theorem agrees (ok : run h back lim raw = some (es,ts,dst)) :
    liveRun h back lim raw = some (es,ts,dst) := by
  obtain ⟨roots,items,table,read,readyOk⟩ := domain.mp ⟨_,ok⟩
  have nd := of_decide_eq_true (Bool.and_eq_true_iff.mp readyOk).2
  obtain ⟨log,phases,s,_⟩ := liveTotal (keys read).1 nd
  have eq : schedule (items.map Normal.key) roots table = some (log,phases) := by
    simpa only [schedule,readyOk,liveSchedule,nd,ite_true] using s
  have pair := (admission (keys read).1).mp ((rawUnique read).mp ok).1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans pair))
  obtain ⟨_,_,_,res,w⟩ := liveResult read nd
  rw [((rawUnique read).mp ok).2] at w
  cases w
  simp [liveRun,read,s] at res ⊢
  exact res.2.2

theorem liveDomain (read : decode h back lim raw = some (rs,cs,xs)) :
    (∃ v, liveRun h back lim raw = some v) ↔ (names (cs.map Normal.key) rs xs).Nodup := by
  constructor
  · rintro ⟨v,ok⟩
    by_cases nd : (names (cs.map Normal.key) rs xs).Nodup
    · exact nd
    simp [liveRun,read,liveSchedule,nd] at ok
  · intro nd
    obtain ⟨_,_,_,r,_⟩ := liveResult read nd
    exact ⟨_,r⟩

theorem liveWrite (read : decode h back lim raw = some (rs,cs,xs))
    (ok : liveRun h back lim raw = some (es,ts,dst)) :
    Weighed.write h lim true true true cs rs = some dst := by
  obtain ⟨_,_,_,r,w⟩ := liveResult read ((liveDomain read).mp ⟨_,ok⟩)
  rw [ok] at r
  cases r
  exact w

theorem liveEquivalent (left : decode h back lim raw = some (rs,cs,xs))
    (right : decode h dir lim alt = some (ss,ds,ys))
    (same : forest cs rs = forest ds ss) :
    liveRun h back lim raw = liveRun h dir lim alt := by
  obtain ⟨g,src⟩ := keys left
  obtain ⟨d,tgt⟩ := keys right
  have eq := (Forest.sameLoad d g).mp same.symm
  have labels := sameNames g d src tgt eq
  have makeEq : Generate.make (ds.map Normal.key) ss (names (ds.map Normal.key) ss ys) =
      Generate.make (cs.map Normal.key) rs (names (cs.map Normal.key) rs xs) := by
    change Generate.generate (Replay.graph (Generate.rows (ds.map Normal.key) ss) _)
        (Generate.roots (ds.map Normal.key) ss) =
      Generate.generate (Replay.graph (Generate.rows (cs.map Normal.key) rs) _)
        (Generate.roots (cs.map Normal.key) rs)
    rw [labels,sameGraph eq,Generate.roots,eq];rfl
  by_cases nd : (names (cs.map Normal.key) rs xs).Nodup
  · obtain ⟨l,p,b,r,w⟩ := liveResult left nd
    obtain ⟨l',p',b',r',w'⟩ := liveResult right (by rwa [labels])
    have sl : liveSchedule (ds.map Normal.key) ss ys = liveSchedule (cs.map Normal.key) rs xs := by
      rw [labels] at makeEq
      simp only [liveSchedule,makeEq,labels,Import.prepareEq]
      have a := congrArg Prod.fst eq
      have c := congrArg Prod.snd eq
      simp only [Import.load,Import.merge] at a c
      rw [a,c]
    have e := sameWriter (h:=h) (lim:=lim) eq
    rw [w,w'] at e
    cases e
    rw [r,r']
    simp only [liveRun,left,right,sl,Option.bind_eq_bind,Option.bind_some] at r r'
    cases s : liveSchedule (cs.map Normal.key) rs xs with
    | none => simp [s] at r
    | some pair =>
      obtain ⟨u,v⟩ := pair
      simp [s] at r r'
      rw [←r.1,←r.2.1,←r'.1,←r'.2.1]
  · simp [liveRun,left,right,liveSchedule,labels,nd]

theorem livePreserved (bytes : Inverse.Bytes raw)
    (read : decode h back lim raw = some (rs,cs,xs))
    (runOK : liveRun h back lim raw = some (es,ts,dst)) :
    let a := Weighed.arrange cs rs
    ∃ out ys, out.map Normal.key = a.body.map Normal.key ∧
      (∀ dir, decode h dir lim dst = some (a.starts,out,ys)) ∧
      Layered.lookup ys a.starts = Layered.lookup xs rs := by
  obtain ⟨_,_,fit⟩ := parsedFit bytes read
  obtain ⟨ys,ws,p,b,o⟩ := transported read
  have good := (keys read).1
  have available := Normal.available good
  have valid := Normal.fits available (Normal.outputLegal (cache:=true) good fit)
  rw [← Weighed.canonical] at available valid
  obtain ⟨out,wires,d,k,f,t,q⟩ := editsFit available valid p b (Weighed.arrange cs rs).flags
  have wr := liveWrite read runOK
  simp only [Weighed.write,d,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq] at wr
  refine ⟨out,ys,k,?_,o.symm⟩
  intro dir
  rw [← wr]
  rw [← k] at available
  exact reenter available f t (q dir)

theorem liveDecode (ok : liveRun h back lim raw = some (es,ts,dst)) :
    ∃ roots items table, decode h back lim raw = some (roots,items,table) := by
  cases q : decode h back lim raw with
  | none => simp [liveRun,q] at ok
  | some r => obtain ⟨_,_,_⟩ := r;exact ⟨_,_,_,rfl⟩

theorem liveForest (bytes : Inverse.Bytes raw)
    (read : decode h back lim raw = some (rs,cs,xs))
    (ok : liveRun h back lim raw = some (es,ts,dst)) (direction : Bool) :
    ∃ roots out table, decode h direction lim dst = some (roots,out,table) ∧
      forest out roots = forest cs rs := by
  obtain ⟨out,ys,k,r,_⟩ := livePreserved bytes read ok
  have g := (keys read).1
  have d := (keys (r direction)).1
  exact ⟨_,_,_,r direction,(Forest.sameLoad d g).mpr (reload g k)⟩

theorem liveFixed (bytes : Inverse.Bytes raw)
    (ok : liveRun h back lim raw = some (es,ts,dst)) (direction : Bool) :
    liveRun h direction lim dst = some (es,ts,dst) := by
  obtain ⟨_,_,_,r⟩ := liveDecode ok
  obtain ⟨_,_,_,s,e⟩ := liveForest bytes r ok direction
  exact (liveEquivalent s r e).trans ok

theorem liveCanonical (bytes : Inverse.Bytes raw) (bytes' : Inverse.Bytes alt)
    (a : liveRun h back lim raw = some (es,ts,dst))
    (b : liveRun h dir lim alt = some (fs,us,other)) :
    dst = other ↔ meaning h back lim raw = meaning h dir lim alt := by
  obtain ⟨_,_,_,p⟩ := liveDecode a
  obtain ⟨_,_,_,q⟩ := liveDecode b
  simp only [meaning,p,q,Option.map_some,Option.some.injEq]
  constructor
  · rintro rfl
    obtain ⟨_,_,_,r,e⟩ := liveForest bytes p a false
    obtain ⟨_,_,_,s,f⟩ := liveForest bytes' q b false
    rw [r] at s
    cases s
    exact e.symm.trans f
  · intro e
    have same := liveEquivalent p q e
    rw [a,b] at same
    cases same
    rfl
end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.distinctLookup
#print axioms Cells.SharedGraph.Multiple.liveTotal
#print axioms Cells.SharedGraph.Multiple.liveResult
#print axioms Cells.SharedGraph.Multiple.agrees
#print axioms Cells.SharedGraph.Multiple.liveDomain
#print axioms Cells.SharedGraph.Multiple.liveWrite
#print axioms Cells.SharedGraph.Multiple.liveEquivalent
#print axioms Cells.SharedGraph.Multiple.livePreserved
#print axioms Cells.SharedGraph.Multiple.liveDecode
#print axioms Cells.SharedGraph.Multiple.liveForest
#print axioms Cells.SharedGraph.Multiple.liveFixed
#print axioms Cells.SharedGraph.Multiple.liveCanonical

-- A repeated root reuses its row. Two retained rows need distinct names.
open Cells.SharedGraph in
#guard
  let raw := Cells.Normal.emit false false false [0,0] [ordinary [] [7] [],ordinary [] [8] []]
  (Multiple.liveRun (fun _ => List.replicate 32 0) true 8 raw).isSome
open Cells.SharedGraph in
#guard
  let raw := Cells.Normal.emit false false false [0,1] [ordinary [] [7] [],ordinary [] [8] []]
  (Multiple.liveRun (fun _ => List.replicate 32 0) false 8 raw).isNone
