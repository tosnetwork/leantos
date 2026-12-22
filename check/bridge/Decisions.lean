-- Appended to the generated shared terms by check/decision_map.py.
open Simplex RATOS

def kind {H : Type} : SlotVote H → Nat
  | .notarize _ => 0
  | .finalize _ => 1
  | .skip => 2

def same {H : Type} [DecidableEq H] : SlotVote H → SlotVote H → Bool
  | .skip, _ | _, .skip => false
  | .notarize x, .notarize y | .notarize x, .finalize y
  | .finalize x, .notarize y | .finalize x, .finalize y => decide (x = y)

theorem vote {H : Type} [DecidableEq H] (x y : SlotVote H) :
    common_pair (kind x) (kind y) (same x y) =
    (if incompatible x y then 2 else if x = y then 1 else 0) := by
  cases x <;> cases y <;> simp [common_pair,kind,same,incompatible] <;> grind

-- through covers the slot precisely when the full open interval is marked.
theorem mapped (slot a f e t mask : Nat) (o : Bool)
    (he : e ≤ 2) (hc : (slot ≤ t) ↔ (List.range (slot-a)).all (fun i => mask.testBit i) = true) :
    common_parent slot a f o e t = RATOS.parent slot a f o.toNat e mask := by
  unfold common_parent RATOS.parent
  cases o <;> simp only [Bool.toNat] <;> grind

theorem recover : ∀ p : Fin 9, common_recover p = RATOS.step p 9 := by decide

theorem step : ∀ p : Fin 9, ∀ e : Fin 11, common_step p e = RATOS.step p e := by decide

theorem restart : ∀ p : Fin 9, ∀ b : Bool,
    common_action (common_recover p) b = Restart.action p b := by decide

theorem advance (d i n : Nat) (linked durable : Bool) :
    common_next d i n linked durable = Recovery.advance n d ⟨i,linked,durable⟩ := by
  unfold common_next Recovery.advance
  grind
end DecisionMap
#print axioms DecisionMap.vote
#print axioms DecisionMap.mapped
#print axioms DecisionMap.recover
#print axioms DecisionMap.step
#print axioms DecisionMap.restart
#print axioms DecisionMap.advance
