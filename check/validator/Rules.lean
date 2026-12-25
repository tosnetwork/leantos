import Simplex.Protocol
import Simplex.Release

open Simplex

namespace LEANTOS

/-- Conflict classification independent of the mutable slot index. -/
def incompatible [DecidableEq H] (a b : SlotVote H) : Bool :=
  match a, b with
  | .skip, .finalize _ | .finalize _, .skip => true
  | .skip, _ | _, .skip => false
  | .notarize x, .notarize y | .notarize x, .finalize y
  | .finalize x, .notarize y | .finalize x, .finalize y => decide (x ≠ y)

theorem conflict_iff [DecidableEq H] (a b : SlotVote H) (s : Nat) :
    incompatible a b = true ↔ Conflict (a.at s) (b.at s) := by
  cases a <;> cases b <;> simp [incompatible, Conflict, SlotVote.at]

/-- Lower bound of the open interval after the parent. -/
def afterParent (parent : Option (Cand H)) : Nat :=
  parent.elim 0 (fun c => c.slot + 1)

/-- The certificate and skipped-interval decomposition, for arbitrary slots. -/
theorem ready_iff {Y : Simplex.System H} (S : Y.State) (p : Option (Cand H)) (slot : Nat) :
    Simplex.System.ParentReady S p slot ↔
      afterParent p ≤ slot ∧
      (∀ c, p = some c → Simplex.System.Cert S (.notarize c) ∨ Simplex.System.Cert S (.finalize c)) ∧
      ∀ i, afterParent p ≤ i → i < slot → Simplex.System.Cert S (.skip i) := by
  cases p <;> simp [Simplex.System.ParentReady, afterParent, Nat.succ_le_iff]

/-- 0 ready, 1 wait, 2 reject. first is one past the last finalization.
    evidence refers to that finalization at the boundary, else notarization. -/
def parent (slot after first occupied evidence mask : Nat) : Nat :=
  let covered := (List.range (slot - after)).all (fun i => mask.testBit i)
  if slot < first ∨ after > slot ∨ after < first ∨ occupied ≠ 0 then 2
  else if after ≠ 0 ∧ (evidence = 2 ∨ (after = first ∧ evidence ≠ 1)) then 2
  else if (after = 0 ∨ evidence = 1) ∧ covered then 0
  else 1

theorem parent_zero (slot after first occupied evidence mask : Nat) :
    parent slot after first occupied evidence mask = 0 ↔
      first ≤ after ∧ after ≤ slot ∧ occupied = 0 ∧ (after = 0 ∨ evidence = 1) ∧
      ∀ i < slot - after, mask.testBit i = true := by
  simp only [parent, List.all_eq_true, List.mem_range]
  split <;> simp_all <;> first | omega | split <;> simp_all <;> first | omega

/-- Partial one-decision projection of Journal/Release. Invalid edges return
    a refusal marker (9), not an additional persistent phase. -/
def step (p e : Nat) : Nat :=
  match p, e with
  | _, 10 => p
  | _, 9 => if p = 5 ∨ p = 6 then 6 else if p = 0 ∨ p = 1 ∨ p = 7 then 0 else 3
  | 0, 0 => 1
  | 1, 1 => 2
  | 2, 2 => 3
  | 3, 3 => 4
  | 4, 4 => 5
  | 5, 5 | 6, 6 => 6
  | 1, 7 => 7
  | 2, 7 | 7, 1 => 8
  | 1, 8 | 2, 8 => 0
  | _, _ => 9

theorem guards : ∀ p : Fin 9,
    (step p 3 < 9 ↔ p.val = 3) ∧ (step p 6 < 9 ↔ p.val = 6) ∧
    step p 10 = p ∧ step (step p 9) 9 = step p 9 ∧
    (step p 9 = 6 ↔ p.val = 5 ∨ p.val = 6) := by decide

-- Interpret a phase using facts about one decision in the imported signer.
-- We assume an isolated decision with no competing requests.
def projects {D S : Type} (n : Release.Signer D S) (d : D) (p : Fin 9) : Prop :=
  (n.log.disk d ↔ p.val ∈ [2, 3, 4, 5, 6, 8]) ∧
  (n.log.known d ↔ p.val ∈ [3, 4, 5, 6]) ∧
  (n.log.stopped = true ↔ p.val ∈ [7, 8]) ∧
  ((n.stored d).isSome = true ↔ p.val ∈ [5, 6]) ∧
  ((n.pending d).isSome = true ↔ p.val ∈ [4, 5]) ∧
  ((n.known d).isSome = true ↔ p.val = 6)

theorem gates {D S : Type} [DecidableEq D] (conflict : D → D → Prop)
    {n : Release.Signer D S} {d : D} {p : Fin 9} (h : projects n d p) (s : S) :
    (step p 3 < 9 → ∃ m, Release.Step conflict n m ∧ m.pending d = some s) ∧
    (step p 6 < 9 → ∃ m t, Release.Step conflict n m ∧ m.released d t) ∧
    (step p 9 = 6 ↔ (n.stored d).isSome = true) := by
  obtain ⟨_, hk, hs, hd, hp, hn⟩ := h
  obtain ⟨sign, send, _, _, restart⟩ := guards p
  refine ⟨fun a => ?_, fun b => ?_, ?_⟩
  · simp [sign.mp a] at hk hs hp hn
    exact ⟨_, .sign d s hs hk hn hp, by simp [Release.set]⟩
  · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hn.mpr (send.mp b))
    exact ⟨_, t, .release ht, Or.inr ⟨rfl, rfl⟩⟩
  · simpa [hd] using restart

-- The abstract release guarantees are inherited from the imported model.
theorem release_safe {D S : Type} [DecidableEq D] {conflict : D → D → Prop}
    {n : Release.Signer D S} (h : Release.Reachable conflict n)
    {d : D} {s : S} (hr : n.released d s) :
    n.stored d = some s ∧ ∀ t, n.released d t → s = t :=
  ⟨Release.released_is_stored h hr, fun _ ht => Release.released_once h hr ht⟩

end LEANTOS

#print axioms LEANTOS.conflict_iff
#print axioms LEANTOS.ready_iff
#print axioms LEANTOS.parent_zero
#print axioms LEANTOS.guards
#print axioms LEANTOS.release_safe
#print axioms LEANTOS.gates
