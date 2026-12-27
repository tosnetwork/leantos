import Continuation
namespace Cells.SharedGraph.Multiple
open Layered (Item)
open Cells.Union (Child)
variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs : List Child}
  {raw dst rs : List Nat} {back : Bool}

def uses (xs : List Nat) (i : Nat) := xs.count i

def release (rc : Nat → Nat) (i : Nat) : Nat → Nat :=
  fun j => if i = j then rc j - 1 else rc j

theorem decrement (pending refs : List Nat) :
    refs.foldl release (uses (pending ++ refs)) = uses pending := by
  induction refs with
  | nil => simp
  | cons i refs ih =>
    have step : release (uses (pending ++ i::refs)) i = uses (pending ++ refs) := by
      funext j
      by_cases e : i = j
      · subst j; simp [release,uses,List.count_append]
      · simp [release,uses,List.count_append,e]
    rw [List.foldl_cons,step,ih]

theorem lastRelease (pending refs : List Nat) (i : Nat) (present : i ∈ refs) :
    0 < uses (pending ++ refs) i ∧
    (refs.foldl release (uses (pending ++ refs)) i = 0 ↔ i ∉ pending) := by
  rw [decrement]
  unfold uses
  rw [List.count_pos_iff]
  exact ⟨List.mem_append_right _ present,by rw [←List.count_pos_iff];omega⟩

def billed (w : Nat) (cs : List Item) (i : Nat) :=
  ((cs[i]?).map (fun x => (Layered.wire w x).length)).getD 0

-- Charge a single row after returning a credit for each last child use.
def credit (cost : Nat → Nat) (s : (Nat → Nat) × Nat) (i : Nat) :=
  (release s.1 i,if s.1 i = 1 then s.2 - cost i else s.2)

theorem creditState (cost : Nat → Nat) (refs : List Nat) (rc : Nat → Nat) (n : Nat) :
    let result := refs.foldl (credit cost) (rc,n)
    result.1 = refs.foldl release rc ∧ result.2 ≤ n := by
  induction refs generalizing rc n with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons i refs ih =>
    rw [List.foldl_cons,List.foldl_cons]
    obtain ⟨first,le⟩ := ih (credit cost (rc,n) i).1 (credit cost (rc,n) i).2
    exact ⟨first,Nat.le_trans le (by simp [credit];split <;> omega)⟩

def usage (cost : Nat → Nat) (rc : Nat → Nat) (n : Nat) : List Item → List Nat
  | [] => []
  | x::xs =>
    let after := x.1.refs.foldl (credit cost) (rc,n)
    let now := after.2 + cost xs.length
    now :: usage cost after.1 now xs

def traceBytes (w : Nat) (rs : List Nat) (cs : List Item) :=
  usage (billed w cs) (uses (rs ++ cs.flatMap (fun x => x.1.refs))) 0 cs.reverse

def peak : List Nat → Nat
  | [] => 0
  | x::xs => max x (peak xs)

theorem traceBound (w : Nat) (cs : List Item) (rc : Nat → Nat) (n : Nat)
    (cost : Nat → Nat) (same : ∀ i, i < cs.length → cost i = billed w cs i) :
    let tr := usage cost rc n cs.reverse
    tr.length = cs.length ∧ peak tr ≤ n + (cs.flatMap (Layered.wire w)).length := by
  generalize e : cs.reverse = ys
  induction ys generalizing cs n rc with
  | nil => simp at e;subst cs;simp [usage,peak]
  | cons x ys ih =>
    have eq : cs = ys.reverse ++ [x] := by simpa using congrArg List.reverse e
    subst cs
    let cs := ys.reverse
    change ∀ i, i < (cs ++ [x]).length → cost i = billed w (cs ++ [x]) i at same
    have keep (i : Nat) (hi : i < cs.length) : cost i = billed w cs i := by
      rw [same i (by simp;omega)]
      simp [billed,List.getElem?_append_left hi]
    have endCost : cost cs.length = (Layered.wire w x).length := by
      rw [same _ (by simp)]
      simp [billed]
    let r := x.1.refs.foldl (credit cost) (rc,n)
    have le : r.2 ≤ n := (creditState cost x.1.refs rc n).2
    obtain ⟨l,p⟩ := ih cs r.1 (r.2 + cost cs.length) keep (List.reverse_reverse _)
    change (usage cost rc n (x :: ys)).length = (cs ++ [x]).length ∧ peak (usage cost rc n (x :: ys)) ≤ n + ((cs ++ [x]).flatMap (Layered.wire w)).length
    have eq2 : ys.length = cs.length := by simp [cs]
    simp only [eq2,usage,List.length_cons,peak,List.flatMap_append,List.flatMap_singleton,List.length_append]
    change (usage cost r.1 (r.2 + cost cs.length) ys).length + 1 = _ ∧ max (r.2 + cost cs.length) (peak (usage cost r.1 (r.2 + cost cs.length) ys)) ≤ _
    exact ⟨by rw [l];rfl,by omega⟩

def accepted (cap : Nat) (tr : List Nat) :=
  tr.all fun b => cap == 0 || decide (b ≤ cap)

theorem passIff (cap : Nat) (tr : List Nat) :
    accepted cap tr = true ↔ cap = 0 ∨ peak tr ≤ cap := by
  induction tr with
  | nil => simp [accepted,peak]
  | cons x xs ih =>
    unfold accepted at ih ⊢
    rw [List.all_cons,Bool.and_eq_true,ih,peak,Nat.max_le]
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
    grind

theorem firstRefusal (cap x : Nat) (pre post : List Nat) (pos : 0 < cap)
    (ok : peak pre ≤ cap) (bad : cap < x) :
    (pre ++ x::post).takeWhile (fun b => cap == 0 || decide (b ≤ cap)) = pre := by
  induction pre with
  | nil => simp [Nat.ne_of_gt pos,show ¬ x ≤ cap by omega]
  | cons a pre ih =>
    rw [peak,Nat.max_le] at ok
    simp [ok.1,ih ok.2]

def tables (n : Nat) := (n+1)*8 + n*4 + n*8

theorem outputBound (bytes : Inverse.Bytes raw)
    (read : decode h back lim raw = some (rs,cs,xs))
    (ok : structural h back lim raw = some dst) :
    ∃ ss out ys, let x := comesFrom ss out
      let trace := traceBytes x.w ss out
      (∀ dir, decode h dir lim dst = some (ss,out,ys)) ∧
      trace.length = out.length ∧ peak trace ≤ x.data ∧
      accepted x.data trace = true ∧
      tables out.length = 20*out.length+8 ∧ tables out.length < 2^64 ∧
      x.data < 2^64 := by
  obtain ⟨ss,out,ys,_,fit,_,_,_,_,d,_⟩ := produced bytes read ok
  refine ⟨ss,out,ys,d,?_⟩
  let x := comesFrom ss out
  have b := traceBound x.w out (uses (ss ++ out.flatMap (fun c => c.1.refs))) 0
    (billed x.w out) (fun _ _ => rfl)
  have bound : peak (traceBytes x.w ss out) ≤ x.data := by
    have a := b.2
    rw [Nat.zero_add] at a
    exact a
  have size : out.length < 256^4 :=
    Nat.lt_of_lt_of_le fit.2.2.2.2.1 (Nat.pow_le_pow_right (by decide) fit.2.1)
  refine ⟨b.1,bound,(passIff _ _).mpr (Or.inr bound),by unfold tables;omega,
    by unfold tables;omega,?_⟩
  exact Nat.lt_of_lt_of_le fit.2.2.2.2.2.2.1
    (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 256) fit.2.2.2.1) (by decide))
end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.decrement
#print axioms Cells.SharedGraph.Multiple.lastRelease
#print axioms Cells.SharedGraph.Multiple.creditState
#print axioms Cells.SharedGraph.Multiple.traceBound
#print axioms Cells.SharedGraph.Multiple.passIff
#print axioms Cells.SharedGraph.Multiple.firstRefusal
#print axioms Cells.SharedGraph.Multiple.outputBound

open Cells.SharedGraph in
#guard (Multiple.release (Multiple.uses [2,2,3]) 2) 2 == 1
open Cells.SharedGraph in
#guard (Multiple.release (Multiple.uses [2,2,3]) 3) 2 == 2
