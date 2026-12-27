import RepeatRead

open PairedHistory PairedHistory.Readback PairedHistory.Readback.Receipts
open PairedHistory.Readback.Receipts.Reopen
namespace Materialize
open Cells.SharedGraph.Multiple
open SharedView (Agreement view target)
open Reencode (Packet)

-- Restricted ordinary unsplit shard state header, full shard only.
def word (a : List Nat) (i : Nat) := ((a.drop i).take 4).foldl (fun x y => 256*x+y) 0

def position (v : SharedView.View) (i : Nat) : Option (Nat × Nat) := do
  let (_,odd,key,refs) ← v.read (i,[])
  let p := key.drop 2
  guard (key.take 2 == [0,0] && !p.isEmpty && refs > 0 && p.length ≥ 25 &&
    word p 0 == 0x9023afe2 && p[8]? == some 0 &&
    word p 13 == 0 && word p 17 == 0 &&
    (word p 9 == 0 || word p 9 == 0xffffffff))
  guard ((v.read (i,[0])).isSome && (!odd || p.length > 25))
  return (if word p 9 == 0 then 1 else 0,word p 21)

structure Meta where
  inclusion : Nat
  label : String
  rows : List Row
  deriving DecidableEq

structure Source where
  frame : Packet
  root : Nat
  ticket : Meta
  queues : List (Nat × List String)

def item (s : Source) : Option (Block × List Row) := do
  let (w,h) ← position (view s.frame) s.root
  let k ← target s.frame s.root [0]
  let q ← s.queues.lookup k
  let m := s.ticket
  return (⟨(m.inclusion,w,h,m.label),m.rows.map Row.tx,m.rows.filterMap credit,q⟩,m.rows)

def snapshot (inputs : List Source) : Option Snapshot := do
  let xs ← inputs.mapM item
  return ⟨xs.map Prod.fst,xs.flatMap Prod.snd⟩

def Related (s t : Source) : Prop :=
  ∃ h : Agreement s.frame t.frame, s.root = t.root ∧ s.ticket = t.ticket ∧
    ∀ k, target s.frame s.root [0] = some k →
      s.queues.lookup k = t.queues.lookup (Cells.Reindex.slot h.toRight k)

def link (s t : Source) (cert : Agreement s.frame t.frame) : Option (PLift (Related s t)) :=
  if r : s.root = t.root then
    if m : s.ticket = t.ticket then
      match e : target s.frame s.root [0] with
      | none => none
      | some i =>
        if h : s.queues.lookup i = t.queues.lookup (Cells.Reindex.slot cert.toRight i) then
          some ⟨⟨cert,r,m,by
            intro k x
            rw [e] at x
            cases x
            exact h⟩⟩
        else none
    else none
  else none

theorem rowEq {s t : Source} (h : Related s t) : item s = item t := by
  obtain ⟨cert,r,m,tab⟩ := h
  unfold item
  rw [←r,←m,←SharedView.identical cert,SharedView.route cert.right]
  cases e : target s.frame s.root [0] with
  | none => rfl
  | some k => simp [tab k e,bind,Option.bind]

inductive Matched : List Source → List Source → Prop where
  | nil : Matched [] []
  | cons {x y xs ys} : Related x y → Matched xs ys → Matched (x::xs) (y::ys)

theorem entries {xs ys : List Source} (h : Matched xs ys) :
    xs.mapM item = ys.mapM item := by
  induction h with
  | nil => rfl
  | cons pair _ ih => simp only [List.mapM_cons,rowEq pair,ih]

theorem snapshotEq {xs ys : List Source} (h : Matched xs ys) :
    snapshot xs = snapshot ys := by
  unfold snapshot
  rw [entries h]

theorem repeatRead {xs ys : List Source} (h : Matched xs ys)
    {p : Snapshot} (ok : snapshot xs = some p) (x : Snapshot) (before after : List Snapshot) :
    ∃ q, snapshot ys = some q ∧
      scan x (before ++ p::q::after) = scan x (before ++ p::after) :=
  ⟨p,(snapshotEq h).symm.trans ok,duplicate x p before after⟩

end Materialize
#print axioms Materialize.rowEq
#print axioms Materialize.entries
#print axioms Materialize.snapshotEq
#print axioms Materialize.repeatRead
