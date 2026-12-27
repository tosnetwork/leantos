import Project

namespace Materialize.Inclusion
open PairedHistory.Readback.Receipts
open Cells.SharedGraph.Multiple
open Reencode (Packet)
open SharedView (Agreement view)
abbrev Schedule := List Nat

-- Descriptors are the workchain tips from successive masterchain blocks starting at 1.
def first (h : Nat) : Schedule → Option Nat
  | [] => none
  | x::xs => if h ≤ x then some 1 else (first h xs).map Nat.succ

theorem earliest {h n : Nat} {xs : Schedule} (hit : first h xs = some n) :
    ∃ a x b, xs = a ++ x::b ∧ n = a.length+1 ∧ h ≤ x ∧ ∀ y ∈ a, y < h := by
  induction xs generalizing n with
  | nil => contradiction
  | cons x xs ih =>
    rw [first] at hit
    split at hit
    · cases hit
      exact ⟨[],x,xs,rfl,rfl,by assumption,by simp⟩
    · rename_i low
      cases e : first h xs with
      | none => simp [e] at hit
      | some j =>
        simp [e] at hit
        obtain ⟨a,y,b,rfl,rfl,g,t⟩ := ih e
        exact ⟨x::a,y,b,rfl,by simp [←hit],g,by simp [Nat.lt_of_not_ge low];exact t⟩

theorem stable {h n : Nat} {xs : Schedule} (hit : first h xs = some n) (extra : Schedule) :
    first h (xs ++ extra) = some n := by
  induction xs generalizing n with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.cons_append,first]
    rw [first] at hit
    split
    · simpa [*] using hit
    · rename_i low
      simp only [low,↓reduceIte] at hit
      cases e : first h xs with
      | none => simp [e] at hit
      | some j => rw [ih e];simpa [e] using hit

structure Catalog where
  tips : Schedule
  blocks : List ((Nat × Nat) × (String × List Row))

def ticket (c : Catalog) (v : SharedView.View) (i : Nat) : Option Meta := do
  let (w,h) ← position v i
  guard (h > 0)
  let n ← if w == 0 then some h else first h c.tips
  guard (n ≤ c.tips.length)
  let (label,rows) ← c.blocks.lookup (w,h)
  return ⟨n,label,rows⟩

theorem ticketEq (c : Catalog) {p q : Packet} (cert : Agreement p q) (i : Nat) :
    ticket c (view p) i = ticket c (view q) i := by
  rw [SharedView.identical cert]

theorem linked (c : Catalog) {s t : Materialize.Source} (cert : Agreement s.frame t.frame)
    (root : s.root = t.root) (a : ticket c (view s.frame) s.root = some s.ticket)
    (b : ticket c (view t.frame) t.root = some t.ticket)
    (queue : ∀ k, SharedView.target s.frame s.root [0] = some k →
      s.queues.lookup k = t.queues.lookup (Cells.Reindex.slot cert.toRight k)) :
    Related s t := by
  rw [ticketEq c cert,root,b] at a
  exact ⟨cert,root,(Option.some.inj a).symm,queue⟩
end Materialize.Inclusion
#print axioms Materialize.Inclusion.earliest
#print axioms Materialize.Inclusion.stable
#print axioms Materialize.Inclusion.ticketEq
#print axioms Materialize.Inclusion.linked
