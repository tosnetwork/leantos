import QueueKinds

namespace QueueReadback
open QueueKinds NeighborQueue

-- Two independent views. Record times come from the import descriptors.
-- Visited positions and envelopes come from the projected neighbour queues.
abbrev Timed := Record × Nat
abbrev Visit := Msg × Nat

def records (rows : List Timed) := rows.map Prod.fst
def seen (vs : List Visit) := vs.map Prod.fst

def fetch (rows : List Timed) (id : Nat) :=
  rows.find? (fun x => x.1.id == id)

def receipt (rows : List Timed) (m : Msg) :=
  ((fetch rows m.key.hash).getD (⟨0,0,.other⟩,0)).1

def stampOf (rows : List Timed) (r : Record) :=
  ((fetch rows r.id).getD (⟨0,0,.other⟩,0)).2

def envelope (vs : List Visit) (m : Msg) :=
  ((vs.find? (fun v => v.1.key == m.key)).getD (m,0)).2

def agree (rows : List Timed) (vs : List Visit) (v : Visit) :=
  match fetch rows v.1.key.hash with
  | some (r,t) =>
    counted r && t == v.1.key.time && r.envelope == v.2 && envelope vs v.1 == v.2
  | none => false

def inputs (rows : List Timed) (vs : List Visit) :=
  decide (((seen vs).map Msg.key).Nodup) &&
    (vs.filter (fun v => fresh v.1)).all (agree rows vs)

theorem matched {rows vs v} (ok : agree rows vs v = true) :
    let r := receipt rows v.1
    r ∈ charges (records rows) ∧ r.id = v.1.key.hash ∧
    stampOf rows r = v.1.key.time ∧ r.envelope = v.2 ∧ envelope vs v.1 = v.2 := by
  unfold agree at ok
  cases h : fetch rows v.1.key.hash with
  | none => simp [h] at ok
  | some x =>
    obtain ⟨r,t⟩ := x
    simp only [h,Bool.and_eq_true,beq_iff_eq] at ok
    have mem : (r,t) ∈ rows := List.mem_of_find?_eq_some h
    have key : r.id = v.1.key.hash := by
      have keyEq := List.find?_some (p := fun x : Timed => x.1.id == v.1.key.hash) h
      exact eq_of_beq keyEq
    have get : receipt rows v.1 = r := by simp [receipt,h]
    dsimp only
    rw [get]
    exact ⟨List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,mem,rfl⟩,ok.1.1.1⟩,key,
      by simp [stampOf,key,h,ok.1.1.2],ok.1.2,ok.2⟩

theorem observed {rows vs} (ok : inputs rows vs = true) {m}
    (mem : m ∈ (seen vs).filter fresh) :
    let r := receipt rows m
    r ∈ charges (records rows) ∧ r.id = m.key.hash ∧
      stampOf rows r = m.key.time ∧ r.envelope = envelope vs m := by
  obtain ⟨member,f⟩ := List.mem_filter.mp mem
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp member
  have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 v
    (List.mem_filter.mpr ⟨vm,f⟩)
  obtain ⟨has,key,t,env,eq⟩ := matched test
  exact ⟨has,key,t,env.trans eq.symm⟩

theorem bound {rows vs} (ok : inputs rows vs = true) :
    Bound (seen vs) (records rows) (receipt rows) (stampOf rows) (envelope vs) where
  distinct := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  found _ h := (observed ok h).1
  key _ h := (observed ok h).2.1
  atTime _ h := (observed ok h).2.2.1
  exactEnvelope _ h := (observed ok h).2.2.2

-- Within one block, even two different queue times cannot justify two
-- fresh charges for the same identifier. Both must match the same lookup.
theorem distinctDue {rows vs} (ok : inputs rows vs = true) :
    (due (seen vs)).Nodup := by
  have d := (bound ok).distinct
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at d
  unfold due
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply (d.filter fresh).imp_of_mem
  intro x y hx hy ne eq
  apply ne
  have same : receipt rows x = receipt rows y := by simp [receipt,eq]
  have t : x.key.time = y.key.time := by
    rw [← (bound ok).atTime x hx,same,(bound ok).atTime y hy]
  have ext : ∀ a b : Place, a.time = b.time → a.hash = b.hash → a = b := by
    rintro ⟨_,_⟩ ⟨_,_⟩ ht hk
    exact congr (congrArg Place.mk ht) hk
  exact ext _ _ t eq

private instance : DecidableEq Msg := by
  intro a b
  cases a; cases b
  simp only [Msg.mk.injEq]
  infer_instance

def audit (c : Place) (rows : List Timed) (vs : List Visit) (n : Nat) :=
  let xs := seen vs
  inputs rows vs && n == (records rows).foldl increment 0 &&
    (early c xs n || (walk c xs n && decide (visits c xs n = xs)))

theorem receiptChain {c rows vs n} (ok : audit c rows vs n = true) :
    n = (charges (records rows)).length ∧
    Closed c (seen vs) n ∧
    (charges (records rows)).Perm (consumed (seen vs) (receipt rows)) := by
  simp only [audit,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq,accumulated,Nat.zero_add] at ok
  obtain ⟨⟨test,rfl⟩,finish⟩ := ok
  exact ⟨rfl,finish,blockReceipts (bound test) finish⟩


def clock (emitted created : Option Nat) := emitted.or created

theorem sourceTime (e t : Option Nat) (n : Nat) :
    clock e t = some n ↔ e = some n ∨ (e = none ∧ t = some n) := by
  cases e <;> simp [clock,Option.or]

structure Block where
  claim : Place
  descriptors : List Timed
  prefixRead : List Visit
  counter : Nat

def admitted (x : Block) := audit x.claim x.descriptors x.prefixRead x.counter
def importsOf (x : Block) := charges (records x.descriptors)
def observedOf (x : Block) := consumed (seen x.prefixRead) (receipt x.descriptors)

theorem acrossBlocks (bs : List Block) (ok : bs.all admitted = true) :
    (bs.flatMap importsOf).Perm (bs.flatMap observedOf) := by
  induction bs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨head,tail⟩ := ok
    exact (receiptChain (c := x.claim) (rows := x.descriptors) (vs := x.prefixRead)
      (n := x.counter) head).2.2.append (ih tail)

-- Restart reads from the first uncommitted block of the same immutable
-- sequence. The committed prefix keeps its existing order and multiplicity.
theorem resumeAt (bs : List Block) (cut : Nat) (ok : bs.all admitted = true) :
    (bs.take cut).flatMap importsOf ++ (bs.drop cut).flatMap importsOf =
      bs.flatMap importsOf ∧
    ((bs.take cut).flatMap importsOf ++ (bs.drop cut).flatMap importsOf).Perm
      (bs.flatMap observedOf) := by
  rw [← List.flatMap_append,List.take_append_drop]
  exact ⟨rfl,acrossBlocks bs ok⟩

#print axioms distinctDue
#print axioms matched
#print axioms observed
#print axioms bound
#print axioms receiptChain
#print axioms sourceTime
#print axioms acrossBlocks
#print axioms resumeAt

#guard clock (some 23) (some 17) == some 23
#guard clock none (some 17) == some 17
#guard clock none none == none

namespace Sample
def row : Timed := (⟨3,7,.final⟩,23)
def visit : Visit := (⟨⟨23,3⟩,false,true,true⟩,7)
#guard audit ⟨23,3⟩ [row] [visit] 1
#guard !audit ⟨23,3⟩ [(row.1,17)] [visit] 1
#guard !audit ⟨23,3⟩ [row] [(visit.1,8)] 1
#guard !audit ⟨23,3⟩ [row] [visit,visit] 2
#guard !audit ⟨23,3⟩ [row] [visit] 0
end Sample
end QueueReadback
