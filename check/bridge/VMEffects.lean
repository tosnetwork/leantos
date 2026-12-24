namespace VMMap
open Machine

theorem actionLegal (k m : Nat) : common_actionLegal k m = Action.valid k m := by
  unfold common_actionLegal Action.valid
  grind

theorem actionAppend (k m : Nat) : common_actionAppend k m = Action.append k m := by
  unfold common_actionAppend Action.append
  grind

theorem actionMode (k m : Nat) : common_actionMode k m = Action.mode k m := rfl

theorem actionFee (k x : Nat) : common_actionFee k x = Action.fee k x := by
  unfold common_actionFee Action.fee
  grind

theorem actionFault (k m x t : Nat) (amountIndex : x ≤ 6) :
    common_actionFault k (common_actionLegal k m) x t = Action.fault k m x t := by
  have overflow : Action.amount x ≥ 2^120 ↔ x = 5 := by
    have : ∀ y : Fin 7, Action.amount y.val ≥ 2^120 ↔ y.val = 5 := by decide
    exact this ⟨x,by omega⟩
  simp only [common_actionFault,actionLegal,Action.fault,overflow]
  grind

theorem actionTag (k : Nat) : common_actionTag k = Action.tag k := by
  unfold common_actionTag Action.tag
  grind

theorem actionBytes (k m x t : Nat) (op : k = 1 ∨ k = 2) (amountIndex : x ≤ 6)
    (success : Action.fault k m x t = 0) :
    common_actionBytes x = Action.reserveSize k x := by
  rw [← actionFault k m x t amountIndex] at success
  have : x < 5 := by unfold common_actionFault at success; grind
  have lengths : ∀ y : Fin 5, common_actionBytes y.val =
      if y.val ≠ 0 then Action.size y.val else 0 := by decide
  simpa [Action.reserveSize,op] using lengths ⟨x,this⟩

theorem actionDepth (k m x : Nat) :
    let n := common_actionDepth k x
    Action.costs k m x =
      (if n = 0 then [] else [100,25]) ++ (if n = 2 then [100] else []) ++
        (if common_actionAppend k m then [500] else []) ++ [5] := by
  simp only [Action.costs,common_actionDepth,actionAppend]
  by_cases h : k = 6 <;> by_cases b : x = 2 <;> simp [h,b]

theorem childBase (k : Nat) : common_childBase k = Child.base k := rfl

theorem childReject (m t : Nat) : common_childReject m t = Child.reject m t := by
  unfold common_childReject Child.reject
  grind

theorem childLimit (m l left : Nat) : common_childLimit m l left = Child.limit m l left := by
  unfold common_childLimit Child.limit
  grind

theorem childSpent (lim t : Nat) : common_childSpent lim t = Child.spent lim t := rfl

theorem childCharge (lim spent : Nat) : common_childCharge lim spent = Child.debit lim spent := by
  unfold common_childCharge Child.debit
  grind

theorem childExtra (m : Nat) :
    (if common_childExtra m then [10,11,0,7] else [10,11,7]) = Child.values m := by
  simp [common_childExtra,Child.values]

theorem childStatus (m r t lim actual : Nat) :
    let count := (Child.values m).length
    common_childStatus lim actual t (if m ≥ 256 then r else count) count =
      (Child.result m r t lim actual).1 := by
  simp only [common_childStatus,Child.result]
  grind

theorem childSlots (m : Nat) : common_childSlots m = Child.slots m := rfl

-- The following relations observe only fixture selectors, public result
-- tags, VM charges and operand handling. All algorithm outputs are external.
theorem digestRoute (k : Nat) : common_digestRoute k = Digests.route k := by
  unfold common_digestRoute Digests.route
  grind

theorem digestError (k x t : Nat) : common_digestError k x t = Digests.error k x t := by
  unfold common_digestError Digests.error
  grind

theorem digestSetup (k s t : Nat) :
    List.replicate (common_digestSetup k s t) 18 = Digests.setup k s t := by
  have bit : s/4%2 = 0 ∨ s/4%2 = 1 := by omega
  rcases bit with h|h <;> simp [common_digestSetup,Digests.setup,h] <;> grind

theorem digestWidth (k s : Nat) :
    common_digestWidth s = (Digests.layout k s)[3]?.getD 0 := rfl

theorem digestReverse (k s : Nat) :
    common_digestReverse s = (Digests.layout k s)[1]?.getD 0 := rfl

theorem digestAppend (k s : Nat) :
    common_digestAppend s = (Digests.layout k s)[2]?.getD 0 := rfl

theorem digestSnake (bytes : Nat) : [100,common_digestSnake bytes] = Digests.snake bytes := rfl

theorem digestBase (k s x t g : Nat) :
    let e := common_digestError k x t
    (Digests.run k s x t g).2.1 =
      Page.charge g 0 (Digests.setup k s t ++ [common_digestBase k] ++
        Digests.costs k x t e ++ [if e = 0 then 5 else 50]) := by
  simp only [Digests.run,common_digestBase,digestError]
  grind

theorem publicOp (k : Nat) : common_publicOp k = PublicOps.op k := by
  unfold common_publicOp PublicOps.op
  grind

theorem publicBase (k : Nat) : common_publicBase k = PublicOps.base k := by
  unfold common_publicBase PublicOps.base
  grind

theorem publicOperand (k t : Nat) : common_publicOperand k t = PublicOps.operand k t := by
  unfold common_publicOperand PublicOps.operand
  grind

theorem publicGas :
    ∀ k : Fin 18, common_publicGas (common_publicOp k.val) = PublicOps.price k.val := by decide

theorem publicBad (k t : Nat) :
    common_publicBad (common_publicOp k) t = PublicOps.bad k t := by
  rw [publicOp]
  unfold common_publicBad PublicOps.bad
  grind

theorem publicPoint :
    ∀ (k : Fin 18) (t : Fin 6), 6 ≤ k.val → PublicOps.bad k.val t.val = false →
      common_publicPoint (common_publicOp k.val) t.val = PublicOps.point k.val t.val := by decide

theorem publicKey (k t : Nat) (op : k < 6) :
    common_publicKey k t = (PublicOps.layout k t).headD 0 := by
  simp [PublicOps.layout,common_publicKey,op]
  grind

theorem publicFlag (k t : Nat) :
    common_publicFlag k (if k < 6 then t != 1 else !PublicOps.bad k t) =
      (PublicOps.layout k t)[1]?.getD 0 := by
  by_cases h : k < 6 <;> simp [PublicOps.layout,common_publicFlag,h] <;> grind

theorem blsError (k t g : Nat) :
    let e := common_blsError t
    PairingOps.run k t g =
      let used := Page.charge g 0 [34,PairingOps.price k t,if e = 0 then 5 else 50]
      if g < used then (14,used,[used]) else if e ≠ 0 then (e,used,[0])
      else (0,used,[PairingOps.kind k t,PairingOps.price k t]) := rfl

theorem blsEarly (k t : Nat) : common_blsEarly k t = PairingOps.early k t := by
  simp [common_blsEarly,PairingOps.early]
  grind

theorem blsBatch (k n : Nat) : common_blsBatch k n = PairingOps.batch k n := by
  simp [common_blsBatch,PairingOps.batch,Nat.mul_comm]

theorem blsVerify :
    ∀ (k : Fin 24) (t : Fin 4), (k.val < 4 ∨ k.val ≥ 22) → k.val ≠ 1 →
      PairingOps.early k.val t.val = false →
      common_blsVerify k.val = PairingOps.price k.val t.val := by decide

theorem blsGroup :
    ∀ (k : Fin 24) (t : Fin 4), 4 ≤ k.val → k.val < 22 → k.val ≠ 8 → k.val ≠ 17 →
      PairingOps.early k.val t.val = false →
      common_blsGroup ((k.val-4)%9) (decide (k.val ≥ 13)) = PairingOps.price k.val t.val := by decide

theorem blsFlag :
    ∀ (k : Fin 24) (t : Fin 2), (k.val < 4 ∨ k.val = 22) → k.val ≠ 1 →
      common_blsFlag k.val t.val = PairingOps.kind k.val t.val := by decide

theorem blsPoint :
    ∀ (k : Fin 24) (t : Fin 2), 4 ≤ k.val → k.val < 22 → (k.val-4)%9 < 6 →
      (if k.val ≥ 13 then 6 else 3) + common_blsPoint ((k.val-4)%9) t.val =
        PairingOps.kind k.val t.val := by decide

theorem blsMap :
    ∀ (k : Fin 24) (t : Fin 2), 4 ≤ k.val → k.val < 22 → (k.val-4)%9 = 6 →
      common_blsMap (decide (k.val ≥ 13)) = PairingOps.kind k.val t.val := by decide

theorem extML :
    ∀ t : Fin 2, common_extML (t.val == 1) = VMExtensions.price 0 t.val ∧
      common_extML false = VMExtensions.price 2 t.val := by decide

theorem extFalcon :
    ∀ t : Fin 2, common_extFalcon (t.val == 1) = VMExtensions.price 1 t.val := by decide

theorem extLMS : ∀ t : Fin 2, common_extLMS 24 1067 = VMExtensions.price 3 t.val := by decide

theorem extPoseidon :
    ∀ (k : Fin 7) (t : Fin 2), 4 ≤ k.val →
      common_extPoseidon (k.val == 6) = VMExtensions.price k.val t.val := by decide

theorem extWidth (k t g : Nat) (valid : t < 2) (paid : 39 + VMExtensions.price k t ≤ g) :
    (VMExtensions.run k t g).2.2 = [VMExtensions.tag k t,common_extWidth k] := by
  simp [VMExtensions.run,Page.charge,common_extWidth,show t ≠ 2 by omega]
  grind

theorem extOutput (k t : Nat) (op : k < 7) (valid : t < 2) :
    common_extOutput k (t == 1) = VMExtensions.tag k t := by
  unfold common_extOutput VMExtensions.tag
  grind

theorem extBudget (k t g : Nat) :
    common_extBudget (t == 2) (VMExtensions.price k t) g = VMExtensions.admissible k t g := by
  by_cases h : t = 2
  · simp [h,common_extBudget,VMExtensions.admissible,VMExtensions.price]
    omega
  simp [common_extBudget,VMExtensions.admissible,h]
  grind

theorem extTerminal (k t g : Nat) (supported : VMExtensions.admissible k t g = true) :
    (VMExtensions.run k t g).2.1 =
      if g < 34 then 34 else 34 + VMExtensions.price k t + common_extTerminal (t == 2) := by
  rw [VMExtensions.domain] at supported
  simp [VMExtensions.run,Page.charge,common_extTerminal]
  grind

end VMMap

#print axioms VMMap.actionLegal
#print axioms VMMap.actionAppend
#print axioms VMMap.actionMode
#print axioms VMMap.actionFee
#print axioms VMMap.actionFault
#print axioms VMMap.actionTag
#print axioms VMMap.actionBytes
#print axioms VMMap.actionDepth
#print axioms VMMap.childBase
#print axioms VMMap.childReject
#print axioms VMMap.childLimit
#print axioms VMMap.childSpent
#print axioms VMMap.childCharge
#print axioms VMMap.childExtra
#print axioms VMMap.childStatus
#print axioms VMMap.childSlots
#print axioms VMMap.digestRoute
#print axioms VMMap.digestError
#print axioms VMMap.digestSetup
#print axioms VMMap.digestWidth
#print axioms VMMap.digestReverse
#print axioms VMMap.digestAppend
#print axioms VMMap.digestSnake
#print axioms VMMap.digestBase
#print axioms VMMap.publicOp
#print axioms VMMap.publicBase
#print axioms VMMap.publicOperand
#print axioms VMMap.publicGas
#print axioms VMMap.publicBad
#print axioms VMMap.publicPoint
#print axioms VMMap.publicKey
#print axioms VMMap.publicFlag
#print axioms VMMap.blsError
#print axioms VMMap.blsEarly
#print axioms VMMap.blsBatch
#print axioms VMMap.blsVerify
#print axioms VMMap.blsGroup
#print axioms VMMap.blsFlag
#print axioms VMMap.blsPoint
#print axioms VMMap.blsMap
#print axioms VMMap.extML
#print axioms VMMap.extFalcon
#print axioms VMMap.extLMS
#print axioms VMMap.extPoseidon
#print axioms VMMap.extWidth
#print axioms VMMap.extOutput
#print axioms VMMap.extBudget
#print axioms VMMap.extTerminal
