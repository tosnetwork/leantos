namespace VMMap
open Machine

theorem queryError (k a : Nat) : common_queryError k a = ConfigQuery.error k a := by
  unfold common_queryError ConfigQuery.error
  grind

theorem queryLoad (k a e : Nat) :
    common_queryLoad k a e =
      (if e = 0 ∧ ((k ≤ 1 ∧ a ≠ 4) ∨ k = 12) then [100] else []).sum := by
  unfold common_queryLoad
  grind

theorem queryWidth (k p a x g : Nat) (mc : Bool) :
    let e := common_queryError k a
    let load := if common_queryLoad k a e = 0 then [] else [common_queryLoad k a e]
    (ConfigQuery.run k p a x mc g).2.1 =
      Page.charge g 0 ([common_queryWidth k] ++ load ++ [if e = 0 then 5 else 50]) := by
  have w : common_queryWidth k = if 2 ≤ k ∧ k ≤ 4 then 34 else 26 := by
    unfold common_queryWidth
    grind
  by_cases l : ConfigQuery.error k a = 0 ∧ ((k ≤ 1 ∧ a ≠ 4) ∨ k = 12) <;>
    simp [ConfigQuery.run,queryError,queryLoad,w,l] <;> grind

theorem queryForm (k p a x : Nat) (mc : Bool) :
    common_queryForm k (decide (a = 0 ∧ x = 19)) =
      (ConfigQuery.output k p a x mc).headD 0 := by
  simp only [common_queryForm,ConfigQuery.output]
  grind [List.headD]

theorem queryGas (x : Nat) (mc simple : Bool) :
    common_queryGas x mc simple = ConfigQuery.gasPrice x mc simple := by
  cases simple <;> simp [common_queryGas,ConfigQuery.gasPrice,ConfigQuery.rounded]

theorem queryStorage (n b delta : Nat) (mc : Bool) :
    common_queryStorage n b delta mc = ConfigQuery.storage n b delta mc := rfl

theorem queryForward (n b : Nat) (mc simple : Bool) :
    common_queryForward n b mc simple = ConfigQuery.forward n b mc simple := rfl

theorem queryOriginal (x : Nat) (mc : Bool) :
    common_queryOriginal x mc = ConfigQuery.original x mc := by
  cases mc <;> rfl

theorem readMode (k i : Nat) : common_readMode k i = DictRead.mode k i := by
  unfold common_readMode DictRead.mode
  grind

theorem readRank (m x : Nat) :
    (common_readRank m x : Int) = DictRead.number m x + (if m = 1 then 128 else 0) := by
  unfold common_readRank DictRead.number
  repeat
    first | split | omega

theorem readAllowed (k i x v : Nat) (byte : x < 256) :
    let m := common_readMode k i
    common_readAllowed k i (common_readRank m x) (common_readRank m (DictRead.key v)) =
      DictRead.eligible k i x v := by
  have eq : ∀ m, common_readRank m x = common_readRank m (DictRead.key v) ↔ x = DictRead.key v := by
    intro m
    unfold common_readRank DictRead.key
    repeat
      first | split | omega
  have lt (m x y : Nat) : common_readRank m x < common_readRank m y ↔
      DictRead.number m x < DictRead.number m y := by
    have := readRank m x
    have := readRank m y
    omega
  have same (m : Nat) : DictRead.number m x = DictRead.number m (DictRead.key v) ↔ x = DictRead.key v := by
    have := eq m
    have := readRank m x
    have := readRank m (DictRead.key v)
    omega
  simp only [readMode,common_readAllowed,DictRead.eligible,eq,lt]
  have := same (DictRead.mode k i)
  apply Bool.eq_iff_iff.mpr
  have ite (p : Prop) [Decidable p] (a b : Bool) : ((if p then a else b) = true) ↔
      (p ∧ a = true) ∨ (¬p ∧ b = true) := by by_cases h : p <;> simp [h]
  simp only [ite,decide_eq_true_eq,beq_iff_eq]
  grind

theorem readOrder (k i : Nat) :
    common_readOrder k i = !(if k = 4 then decide (i%4 ≥ 2) else decide (k%2 = 0)) := by
  unfold common_readOrder
  grind

theorem readChoose (k i n x : Nat) :
    let allowed := fun v => DictRead.present n v && DictRead.eligible k i x v
    common_readChoose (allowed 1) (allowed 2) (common_readOrder k i != (common_readMode k i == 1)) =
      DictRead.pick k i n x := by
  have select (f : Nat → Bool) (s : Bool) (d : Prop) [Decidable d] :
      common_readChoose (f 1) (f 2) ((!decide d) != s) =
        let l := if s then [2,1] else [1,2]
        ((if d then l.reverse else l).filter f).headD 0 := by
    cases a : f 1 <;> cases b : f 2 <;> cases s <;> by_cases h : d <;>
      simp [common_readChoose,h,a,b]
  simp only [DictRead.pick,DictRead.candidates,readOrder,readMode]
  by_cases h : k = 4
  · simp only [ite_eq_left h]
    exact select (fun v => DictRead.present n v && DictRead.eligible k i x v)
      (DictRead.mode k i == 1) (i%4 ≥ 2)
  · simp only [ite_eq_right h]
    exact select (fun v => DictRead.present n v && DictRead.eligible k i x v)
      (DictRead.mode k i == 1) (k%2 = 0)

theorem readMask (k n v : Nat) (hn : n ≤ 2) :
    common_readMask n v (DictRead.removes k).toNat = DictRead.root k n v := by
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with rfl|rfl|rfl <;> cases h : DictRead.removes k <;>
    simp [common_readMask,DictRead.root,h]

theorem readNeighbor (i n x v : Nat) (hit : v ≠ 0) :
    DictRead.reads 4 i n x v =
      List.replicate n 100 ++
      (if common_readNeighbor n x (DictRead.key v) = 0 then [] else [common_readNeighbor n x (DictRead.key v)]) ++
      (if DictRead.mode 4 i = 0 then [500] else []) := by
  simp [DictRead.reads,DictRead.removes,hit,common_readNeighbor]
  grind

theorem readRoute (k i v : Nat) : common_readRoute k i v = DictRead.route k i v := rfl

theorem updateHit (n x : Nat) : common_updateHit n x = DictWrite.has n x := by
  unfold common_updateHit DictWrite.has
  grind

theorem updateApply (a : Nat) (hit : Bool) :
    common_updateApply a hit = DictWrite.allow a hit := by
  unfold common_updateApply DictWrite.allow
  grind

theorem updateMask (n x : Nat) (put del : Bool) :
    common_updateMask n x put del = DictWrite.mask n x put del := by
  cases put <;> cases del <;> simp [common_updateMask,DictWrite.mask,DictWrite.contains,DictWrite.has] <;>
    grind

theorem updateNodes (n : Nat) (hit put del : Bool) :
    common_updateNodes n hit put del = DictWrite.nodes n hit put del := by
  unfold common_updateNodes DictWrite.nodes
  grind

theorem updateOld (k i : Nat) (hit : Bool) :
    common_updateOld k i hit = DictWrite.old k i hit := by
  unfold common_updateOld DictWrite.old
  grind

theorem updateFlag (a : Nat) (hit : Bool) :
    common_updateFlag a hit = DictWrite.flag a hit := by
  cases hit <;> simp [common_updateFlag,DictWrite.flag] <;> grind

theorem updateBuilder (k t : Nat) :
    (if common_updateBuilder k t then [18,18,18] else []) = DictWrite.setup k t := by
  unfold common_updateBuilder DictWrite.setup
  grind

theorem updateError (t : Nat) : common_updateError t = DictWrite.fault t := by
  unfold common_updateError DictWrite.fault
  grind

theorem trieMatch (n : Nat) (s : List Nat) :
    let top := if s.take 3 = [0,1,0] then 2 else if s.take 3 = [1,1,0] then 6 else 0
    common_trieMatch n s.length top = DictPrefix.lookup n s := by
  by_cases h : s.length < 3
  · simp [common_trieMatch,h,DictPrefix.insufficient n s h]
  simp [common_trieMatch,h,DictPrefix.lookup]
  grind

theorem trieEdit (k n x : Nat) :
    common_trieEdit k n x = DictPrefix.change k n x := by
  unfold common_trieEdit DictPrefix.change
  grind

theorem trieCells (k n x : Nat) (bound : n ≤ 2) :
    common_trieCells k n x (common_trieEdit k n x) = ((DictPrefix.modify k n x).count 500) := by
  have size : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  simp only [trieEdit,common_trieCells,DictPrefix.modify]
  cases DictPrefix.change k n x <;> rcases size with rfl|rfl|rfl <;>
    simp <;> grind

theorem trieBase (k : Nat) : common_trieBase k = DictPrefix.base k := by
  unfold common_trieBase DictPrefix.base
  grind

theorem trieFault (k t hit : Nat) :
    common_trieFault k t hit = DictPrefix.error k t hit := by
  unfold common_trieFault DictPrefix.error
  grind

theorem trieRoute (k hit : Nat) : common_trieRoute k hit = DictPrefix.route k hit := by
  unfold common_trieRoute DictPrefix.route
  grind

theorem trieCut (k n x : Nat) (sub : 10 ≤ k) :
    DictPrefix.cost k n x 0 0 =
      List.replicate n 100 ++ (if common_trieCut n x (k == 11) then [500] else []) := by
  simp [common_trieCut,DictPrefix.cost]
  grind

theorem trieUsed (k n x : Nat) (op : 4 ≤ k ∧ k ≤ 9 ∧ k ≠ 8) :
    let h := DictPrefix.lookup n (DictPrefix.bits x)
    DictPrefix.layout k n x = [h,common_trieUsed h,common_trieRoute k h] := by
  simp only [DictPrefix.layout,common_trieUsed,trieRoute]
  grind

end VMMap

#print axioms VMMap.queryError
#print axioms VMMap.queryLoad
#print axioms VMMap.queryWidth
#print axioms VMMap.queryForm
#print axioms VMMap.queryGas
#print axioms VMMap.queryStorage
#print axioms VMMap.queryForward
#print axioms VMMap.queryOriginal
#print axioms VMMap.readMode
#print axioms VMMap.readRank
#print axioms VMMap.readAllowed
#print axioms VMMap.readOrder
#print axioms VMMap.readChoose
#print axioms VMMap.readMask
#print axioms VMMap.readNeighbor
#print axioms VMMap.readRoute
#print axioms VMMap.updateHit
#print axioms VMMap.updateApply
#print axioms VMMap.updateMask
#print axioms VMMap.updateNodes
#print axioms VMMap.updateOld
#print axioms VMMap.updateFlag
#print axioms VMMap.updateBuilder
#print axioms VMMap.updateError
#print axioms VMMap.trieMatch
#print axioms VMMap.trieEdit
#print axioms VMMap.trieCells
#print axioms VMMap.trieBase
#print axioms VMMap.trieFault
#print axioms VMMap.trieRoute
#print axioms VMMap.trieCut
#print axioms VMMap.trieUsed
