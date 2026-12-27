import VisitOrder

namespace Cells.SharedGraph
open Replay (Event)
open Layered (Item)
open Cells.Union (Child)
open Stages (Phase)

variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs : List Child}
  {ks : List Record} {rs raw : List Nat} {m : Mode} {back : Bool}
  {es : List Event} {ts : List Phase}

def ready (ks : List Record) (rs : List Nat) (xs : List Child) :=
  consistent xs && decide (names ks rs xs).Nodup

-- No input trace, destination bytes, or fuel obtained from an observer.
def schedule (ks : List Record) (rs : List Nat) (xs : List Child) := do
  if ready ks rs xs then
    let (_,events) ← Generate.make ks rs (names ks rs xs)
    let pre := Import.post ks rs
    let cache := Import.prepare pre.2
    let q := (pre.1.map (Reindex.slot cache.1),cache.2)
    return (events,Stages.suffix q.2 q.1 events)
  else none

theorem scheduled (good : Forest.Good ks rs) (ok : ready ks rs xs = true) :
    ∃ log phases, schedule ks rs xs = some (log,phases) ∧
      validEvents ks rs xs log = true ∧
      phases = Stages.suffix (Import.load ks rs).2 (Import.load ks rs).1 log := by
  obtain ⟨same,nd⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨log,v⟩ := obtainable good same (of_decide_eq_true nd)
  have yes := (Bool.and_eq_true_iff.mp v).2
  have w := (Replay.exactTrace (g:=Replay.graph (Generate.rows ks rs) (names ks rs xs))
    (of_decide_eq_true nd)).mp yes
  have e : Generate.make ks rs (names ks rs xs) = some ((names ks rs xs).length,log) :=
    (Generate.total (of_decide_eq_true nd) w).2
  exact ⟨log,_,by simp [schedule,ok,e,Import.prepareEq,Import.load,Import.merge],v,rfl⟩

theorem eventUnique (a : validEvents ks rs xs es = true)
    {other : List Event} (b : validEvents ks rs xs other = true) : es = other := by
  simp only [validEvents,Bool.and_eq_true,decide_eq_true_eq] at a b
  exact (Replay.unique a.1.2 ((Replay.exactTrace a.1.2).mp a.2)
    ((Replay.exactTrace a.1.2).mp b.2)).2

theorem checkIff :
    checkLog cs xs es ts = true ↔
      validEvents (cs.map Normal.key) [0] xs es = true ∧
      ts = Stages.suffix (Import.load (cs.map Normal.key) [0]).2
        (Import.load (cs.map Normal.key) [0]).1 es := by
  simp only [checkLog,validEvents,Output.captured,Stages.check,Import.prepareEq,
    Stages.accept,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => decide_eq_true_eq.to_iff

theorem admission (g : Forest.Good (cs.map Normal.key) [0]) :
    checkLog cs xs es ts = true ↔ schedule (cs.map Normal.key) [0] xs = some (es,ts) := by
  rw [checkIff]
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨l,p,h,u,rfl⟩ := scheduled g (Bool.and_eq_true_iff.mp v).1
    rw [eventUnique v u]
    exact h
  · intro e
    have ok : ready (cs.map Normal.key) [0] xs = true := by
      by_cases no : ready (cs.map Normal.key) [0] xs = true
      · exact no
      simp [schedule,no] at e
    obtain ⟨l,p,h,u,r⟩ := scheduled g ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans h))
    exact ⟨u,r⟩

def entry (m : Mode) (h : Roots.Hash) (back : Bool) (lim : Nat) (raw : List Nat) := do
  let (items,table) ← readMode m h back lim raw
  let (events,phases) ← schedule (items.map Normal.key) [0] table
  return (events,phases,fromEvents items table events phases)

theorem rawIff {dst : List Nat} (bytes : Inverse.Bytes raw)
    (read : readMode m h back lim raw = some (cs,xs)) :
    entry m h back lim raw = some (es,ts,dst) ↔
    checkLog cs xs es ts = true ∧ dst = fromEvents cs xs es ts := by
  rw [admission (sourceKeys bytes read).1]
  unfold entry
  rw [read]
  cases eq : schedule (cs.map Normal.key) [0] xs with
  | none => simp [eq]
  | some pair =>
    obtain ⟨a,b⟩ := pair
    simp [eq]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩;exact ⟨⟨rfl,rfl⟩,rfl⟩
    · rintro ⟨⟨rfl,rfl⟩,rfl⟩;exact ⟨rfl,rfl,rfl⟩

theorem entryTotal (bytes : Inverse.Bytes raw)
    (read : readMode m h back lim raw = some (cs,xs))
    (labels : ready (cs.map Normal.key) [0] xs = true) :
    ∃ log phases dst, entry m h back lim raw = some (log,phases,dst) ∧
      checkLog cs xs log phases = true ∧
      accepts h lim (cs.map Normal.key) [0] (capturedRows xs log) = true ∧
      Weighed.write h lim true true true cs [0] = some dst := by
  have g := (sourceKeys bytes read).1
  obtain ⟨l,p,eq,_⟩ := scheduled g labels
  have ok := (admission g).mpr eq
  exact ⟨l,p,_,(rawIff bytes read).mpr ⟨ok,rfl⟩,ok,execution bytes read ok⟩

theorem rawUnique (bytes : Inverse.Bytes raw)
    (read : readMode m h back lim raw = some (cs,xs))
    {dst : List Nat} :
    entry m h back lim raw = some (es,ts,dst) ↔
      checkLog cs xs es ts = true ∧
      Weighed.write h lim true true true cs [0] = some dst := by
  rw [rawIff bytes read]
  refine and_congr_right fun c => ?_
  rw [(execution bytes read c).2,Option.some.injEq,eq_comm]

theorem domain (bytes : Inverse.Bytes raw) :
    (∃ result, entry m h back lim raw = some result) ↔
      ∃ items table, readMode m h back lim raw = some (items,table) ∧
        ready (items.map Normal.key) [0] table = true := by
  constructor
  · rintro ⟨⟨a,b,d⟩,ok⟩
    cases read : readMode m h back lim raw with
    | none => simp [entry,read] at ok
    | some pair =>
      obtain ⟨items,table⟩ := pair
      have c := ((rawIff bytes read).mp ok).1
      exact ⟨items,table,rfl,(Bool.and_eq_true_iff.mp c).1⟩
  · rintro ⟨items,table,read,labels⟩
    obtain ⟨_,_,_,e,_⟩ := entryTotal bytes read labels
    exact ⟨_,e⟩
end Cells.SharedGraph
#print axioms Cells.SharedGraph.scheduled
#print axioms Cells.SharedGraph.eventUnique
#print axioms Cells.SharedGraph.checkIff
#print axioms Cells.SharedGraph.admission
#print axioms Cells.SharedGraph.rawIff
#print axioms Cells.SharedGraph.entryTotal
#print axioms Cells.SharedGraph.rawUnique
#print axioms Cells.SharedGraph.domain

-- Run a leaf through scheduling and writing, then reject a truncated frame.
open Cells.SharedGraph in
#guard
  let m : Mode := ⟨false,false,false,by decide⟩
  let raw := encode m [ordinary [] [3] []]
  match entry m (fun _ => List.replicate 32 7) false 8 raw with
  | some (es,ts,bs) => !es.isEmpty && !ts.isEmpty && !bs.isEmpty
  | none => false
open Cells.SharedGraph in
#guard
  let m : Mode := ⟨true,true,true,by decide⟩
  let raw := encode m [ordinary [] [3] []]
  (entry m (fun _ => List.replicate 32 7) true 8 raw.dropLast).isNone
