namespace VMMap
open Machine

theorem varPrefix (k : Nat) : common_varPrefix k = VarInteger.width k := by
  unfold common_varPrefix VarInteger.width
  grind

theorem varBytes (s : Bool) (w m : Nat) (x : Int) :
    VarInteger.lengthFor s w x = some m ↔
      (s = true ∨ 0 ≤ x) ∧ m = common_varBytes (Bits.width s x) ∧ m < 2^w := by
  simp only [VarInteger.shortest, ← widthRange, common_varBytes]
  constructor
  · rintro ⟨⟨sign,fit⟩,limit,smallest⟩
    have ge : m ≤ (Bits.width s x + 7) / 8 := by
      apply Nat.le_of_not_gt
      intro lt
      exact smallest _ lt ⟨sign,by omega⟩
    exact ⟨sign, by omega, limit⟩
  · rintro ⟨sign,rfl,limit⟩
    exact ⟨⟨sign, by omega⟩, limit, by intro j hj; omega⟩

theorem varSpan (s : Bool) (k r m : Nat) (bits : List Nat)
    (size : Numbers.big (bits.take (VarInteger.width k)) = m)
    (ok : common_varSpan k m ≤ bits.length) :
    VarInteger.read s (VarInteger.width k) r bits =
      (0,Numbers.encode (Numbers.value false s (8*m) (bits.drop (VarInteger.width k))) ++
      [Int.ofNat (common_varSpan k m), Int.ofNat bits.length, 0, Int.ofNat r]) := by
  simp only [common_varSpan,varPrefix] at ok ⊢
  exact VarInteger.remainder _ _ _ _ _ size ok

theorem varLimit (k m : Nat) :
    8*m ≤ common_varLimit k ↔ m < 2^(VarInteger.width k) := by
  by_cases hk : k < 4 <;> simp [common_varLimit,VarInteger.width,hk] <;> omega

theorem varRead (s : Bool) (k r : Nat) (bits : List Nat) :
    let w := VarInteger.width k
    let bytes := if w ≤ bits.length then Numbers.big (bits.take w) else 0
    common_varRead bits.length (common_varSpan k bytes) =
      (VarInteger.read s (VarInteger.width k) r bits).1 := by
  simp only [common_varRead,common_varSpan,varPrefix,VarInteger.read]
  grind

theorem varWrite (s : Bool) (k used : Nat) (x : Int) :
    let m := VarInteger.lengthFor s (VarInteger.width k) x
    common_varWrite m.isSome used (common_varSpan k (common_varBytes (Bits.width s x))) =
      (VarInteger.store s (VarInteger.width k) used x).1 := by
  cases h : VarInteger.lengthFor s (VarInteger.width k) x with
  | none => simp [common_varWrite,VarInteger.store,h]
  | some m =>
    have eq := ((varBytes ..).mp h).2.1
    simp [common_varWrite,common_varSpan,varPrefix,VarInteger.store,h,← eq,Nat.add_assoc] <;> grind

theorem pageIndex (x : Nat) :
    (common_pageIndex x : Int) = 16 + Page.immediate x := by
  unfold Page.immediate common_pageIndex
  split <;> omega

theorem pageDebug (x : Nat) (byte : x < 256) :
    common_pageDebug x = Page.payload x := by
  unfold common_pageDebug Page.payload
  split <;> split <;> omega

theorem pageBody (x tag n : Nat) (byte : x < 256) :
    common_pageBody x n = Page.fault x tag n := by
  simp [common_pageBody,pageDebug x byte,Page.fault,byte]

theorem pageSelect (x tag n : Nat) (direct : x ≠ 240) :
    common_pageSelect x = Page.fault (256+x) tag n := by
  have := pageIndex x
  unfold common_pageSelect Page.fault
  rw [Nat.add_sub_cancel_left]
  grind

theorem pageStack (tag x : Nat) :
    common_pageStack tag x = Page.fault 496 tag x := by
  simp [Page.fault,Page.stackPage,common_pageStack]
  grind

theorem pageFinish (op tag x g : Nat) (bad : tag = 4 → Page.fault op tag x ≠ 0) :
    let f := Page.fault op tag x
    let out := Page.run op tag x g
    (common_pageCode g (tag == 4) (tag == 5) f, common_pageCost g (tag == 4) (tag == 5) f) =
      (out.1,out.2.1) := by
  by_cases nan : tag = 4
  · have fail := bad nan
    subst tag
    simp [common_pageCode,common_pageCost,Page.run,Page.charge,fail] <;> grind
  by_cases last : tag = 5
  · subst tag
    by_cases fail : Page.fault op 5 x = 0 <;>
      simp [common_pageCode,common_pageCost,Page.run,fail,Page.charge] <;> grind
  by_cases fail : Page.fault op tag x = 0 <;>
    simp [common_pageCode,common_pageCost,Page.run,nan,last,fail,Page.charge] <;> grind

theorem catchInputs (k : Nat) (op : k ≤ 256) :
    common_catchInputs k = CatchFlow.params k := by
  unfold common_catchInputs CatchFlow.params
  grind

theorem catchCount (k n : Nat) (op : k ≤ 256) :
    common_catchCount k n = CatchFlow.arity k n := by
  unfold common_catchCount CatchFlow.arity
  grind

theorem catchSetup (m : Nat) : common_catchSetup m = CatchFlow.added m := by
  unfold common_catchSetup CatchFlow.added
  grind

theorem catchEntry (k n m : Nat) (op : k ≤ 256) :
    common_catchEntry k n m = CatchFlow.entry k n m := by
  simp [common_catchEntry,catchSetup,catchInputs k op,CatchFlow.entry]

theorem catchSaved (k n : Nat) (op : k ≤ 256) :
    common_catchSaved k n = CatchFlow.saved k n := by
  simp only [common_catchSaved,catchInputs k op,CatchFlow.saved]
  grind

theorem catchReason (k n m : Nat) (op : k ≤ 256) (valid : CatchFlow.entry k n m = 0)
    (body : m ≠ 2) :
    let count := (((CatchFlow.stack n).drop (CatchFlow.saved k n)) ++ [7]).length
    common_catchReason k m =
      if m = 1 ∨ m = 4 then 11 else if CatchFlow.arity k count > count then 2 else 0 := by
  have small : m < 5 := by unfold CatchFlow.entry at valid; grind
  have ok := (CatchFlow.valid k n m small).mp valid
  by_cases fixed : k < 256
  · simp only [common_catchReason,catchCount k 0 op,catchInputs k op,
      CatchFlow.bodySize k n fixed ok,CatchFlow.arity,ite_eq_left fixed]
    grind
  · have : k = 256 := by omega
    subst k
    simp [common_catchReason,common_catchCount,common_catchInputs,CatchFlow.arity]
    grind

theorem catchExit (k n m : Nat) (op : k ≤ 256) (valid : CatchFlow.entry k n m = 0) :
    common_catchExit k m = (CatchFlow.execute k n m).1 := by
  have small : m < 5 := by unfold CatchFlow.entry at valid; grind
  by_cases nested : m = 2
  · subst m; simp [common_catchExit,CatchFlow.execute,valid,CatchFlow.protectedBody]
  simp only [common_catchExit,catchReason k n m op valid nested,catchCount k 3 op,
    CatchFlow.execute,valid,CatchFlow.protectedBody, CatchFlow.handler, ite_eq_right nested]
  grind

theorem closureLiteral (x : Nat) :
    common_closureLiteral x = (ClosureFlow.literal x).sum := by
  simp only [common_closureLiteral,ClosureFlow.literal]
  by_cases miss : x = 259 <;> by_cases cheap : x ≤ 10 ∨ (256 ≤ x ∧ x ≤ 258) <;>
    simp [miss,cheap] <;> grind

theorem closureOperand (x cap : Nat) :
    common_closureOperand x cap = ClosureFlow.operand x cap := by
  unfold common_closureOperand ClosureFlow.operand
  grind

theorem closurePair (k p r m n : Nat) (present : p ≠ 259)
    (available : ¬ (k = 4 ∧ m = 1 ∧ n = 0)) (err : common_closurePair p r ≠ 0) :
    common_closurePair p r = ClosureFlow.entry k p r m n := by
  simp only [common_closurePair,closureOperand,ClosureFlow.entry] at *
  grind

theorem closureBind (k p r m n : Nat) (present : p ≠ 259)
    (available : ¬ (k = 4 ∧ m = 1 ∧ n = 0)) (ok : common_closurePair p r = 0) :
    common_closureBind p m n = ClosureFlow.entry k p r m n := by
  simp only [common_closureBind,common_closurePair,closureOperand,ClosureFlow.entry] at *
  grind

theorem closureNeed (p r m n : Nat) :
    common_closureNeed p r m n = ClosureFlow.need p r m n := by
  unfold common_closureNeed ClosureFlow.need
  grind

theorem closureSpill (n : Nat) :
    common_closureSpill n = ClosureFlow.spill n := by
  unfold common_closureSpill ClosureFlow.spill
  grind

theorem closureJump (k p r m n : Nat) (ok : ClosureFlow.entry k p r m n = 0)
    (jump : ClosureFlow.returning k = false) (fits : ClosureFlow.need p r m n ≤ n-p) :
    (ClosureFlow.execute k p r m n).2.1 =
      ClosureFlow.setup k p r m n ++ [ClosureFlow.spill p,18,
        common_closureJump p (ClosureFlow.need p r m n) n,18,5] := by
  simp [ClosureFlow.execute,ok,jump,Nat.not_lt.mpr fits,common_closureJump,closureSpill]
  grind

theorem closureReturn (k p r m n : Nat) (ok : ClosureFlow.entry k p r m n = 0)
    (ret : ClosureFlow.returning k = true) :
    (ClosureFlow.execute k p r m n).2.1 =
      ClosureFlow.setup k p r m n ++
        (if n = p then [18,5] else [ClosureFlow.spill (n-p),18,5,common_closureReturn p n]) ∧
        (n = p → common_closureReturn p n = 0) := by
  simp [ClosureFlow.execute,ok,ret,common_closureReturn,closureSpill]
  grind

theorem sizeType (op t : Nat) :
    common_sizeType op t = (if (if op < 2 then t ≠ 1 ∧ t ≠ 3 else t ≠ 4) then 7 else 0) := by
  unfold common_sizeType
  grind

theorem sizeEntry (op t x : Nat) :
    common_sizeEntry op t x = DataSize.entry op t x := by
  simp only [common_sizeEntry,sizeType,DataSize.entry]
  grind

theorem sizeBranches (s d : Nat) (shape : s ≤ 8) :
    common_sizeBranches s = DataSize.distinct s d := by
  by_cases small : s < 6
  · simp [common_sizeBranches,small,DataSize.ordinary s d small]
  have last : s = 6 ∨ s = 7 ∨ s = 8 := by omega
  rcases last with rfl | rfl | rfl <;>
    simp [common_sizeBranches,DataSize.differentChildren,DataSize.equalChildren,
      DataSize.repeatedChildren]

theorem sizeCells (t s d : Nat) (shape : s ≤ 8) :
    common_sizeCells t s d = DataSize.cells t s d := by
  simp [common_sizeCells,sizeBranches s d shape,DataSize.cells,Nat.add_comm]

theorem sizeBits (t s w d : Nat) (shape : s ≤ 8) :
    common_sizeBits t s w = DataSize.bits t s w d := by
  simp [common_sizeBits,sizeBranches s d shape,DataSize.bits]

theorem sizeLinks (s d : Nat) :
    common_sizeLinks s = (DataSize.rootRefs s d).length := by
  by_cases few : s < 5
  · simp [common_sizeLinks,DataSize.rootRefs,few]
  by_cases four : s = 5
  · simp [common_sizeLinks,DataSize.rootRefs,four]
  simp [common_sizeLinks,DataSize.rootRefs,few,four,DataSize.branches,
    show ¬ s < 6 by omega]
  grind

theorem sizeRefs (t s d : Nat) (shape : s ≤ 8) :
    common_sizeRefs t s d = DataSize.refs t s d := by
  simp [common_sizeRefs,sizeBranches s d shape,sizeLinks s d,DataSize.refs]

theorem sizeVisits (n x : Nat) : common_sizeVisits n x = DataSize.visits n x := by
  unfold common_sizeVisits DataSize.visits
  simp only [Nat.min_def]
  grind

theorem gasPrefix (p : Nat) : common_gasPrefix p = (GasFlow.prelude p).sum := by
  by_cases zero : p = 0 <;> by_cases one : p = 1 <;>
    simp [common_gasPrefix,GasFlow.prelude,zero,one]

theorem gasOperand (p x : Nat) : common_gasOperand p x = GasFlow.operand p x := by
  unfold common_gasOperand GasFlow.operand
  grind

theorem gasBound (x m g : Nat) : common_gasBound x m = GasFlow.budget 1 x g m := by
  simp [common_gasBound,GasFlow.budget,Nat.min_def]
  grind

theorem gasBudget (op x g m : Nat) :
    common_gasBudget op x g m = GasFlow.budget op x g m := by
  simp only [common_gasBudget,gasBound x m g,GasFlow.budget]
  grind

theorem gasEarlyCommit (op x p t g m : Nat)
    (paid : common_gasPrefix p + 26 ≤ g)
    (valid : op = 1 → GasFlow.operand p x = 0) :
    GasFlow.run op x p t g m =
      if common_gasPrefix p + 26 > GasFlow.budget op x g m then
        GasFlow.outOfGas (common_gasPrefix p + 26) (common_gasEarlyCommit p op)
      else GasFlow.suffix t (common_gasPrefix p + 26) (GasFlow.budget op x g m)
        (common_gasEarlyCommit p op) (if op = 2 then [common_gasPrefix p + 26] else []) := by
  have h : Page.charge g 0 (GasFlow.prelude p) = common_gasPrefix p := by
    by_cases zero : p = 0 <;> by_cases one : p = 1 <;>
      simp [common_gasPrefix,GasFlow.prelude,Page.charge,zero,one] at paid ⊢ <;> grind
  simp only [GasFlow.run,h,common_gasEarlyCommit,GasFlow.budget]
  grind

theorem gasSuffix (t n b c : Nat) (stack : List Nat)
    (paid : n + common_gasSuffix t ≤ b) :
    GasFlow.suffix t n b c stack =
      GasFlow.finish t (n + common_gasSuffix t) b (if t = 4 then 1 else c)
        (if t = 0 ∨ t = 2 ∨ t = 4 then stack else stack ++ [n+26]) := by
  simp only [common_gasSuffix,GasFlow.suffix] at *
  grind

theorem gasFinish (t n b c : Nat) (stack : List Nat)
    (reached : 2 ≤ t → n+26 ≤ b) :
    (GasFlow.finish t n b c stack).2.1 = n + common_gasFinish t := by
  simp only [GasFlow.finish,GasFlow.raise,GasFlow.outOfGas,common_gasFinish]
  grind

theorem gasFault (t n b c : Nat) (stack : List Nat) (fault : 2 ≤ t) :
    common_gasFault n b = (GasFlow.finish t n b c stack).2.1 := by
  simp only [GasFlow.finish,GasFlow.raise,GasFlow.outOfGas,common_gasFault]
  grind

end VMMap

#print axioms VMMap.varPrefix
#print axioms VMMap.varBytes
#print axioms VMMap.varSpan
#print axioms VMMap.varLimit
#print axioms VMMap.varRead
#print axioms VMMap.varWrite
#print axioms VMMap.pageIndex
#print axioms VMMap.pageDebug
#print axioms VMMap.pageBody
#print axioms VMMap.pageSelect
#print axioms VMMap.pageStack
#print axioms VMMap.pageFinish
#print axioms VMMap.catchInputs
#print axioms VMMap.catchCount
#print axioms VMMap.catchSetup
#print axioms VMMap.catchEntry
#print axioms VMMap.catchSaved
#print axioms VMMap.catchReason
#print axioms VMMap.catchExit
#print axioms VMMap.closureLiteral
#print axioms VMMap.closureOperand
#print axioms VMMap.closurePair
#print axioms VMMap.closureBind
#print axioms VMMap.closureNeed
#print axioms VMMap.closureSpill
#print axioms VMMap.closureJump
#print axioms VMMap.closureReturn
#print axioms VMMap.sizeType
#print axioms VMMap.sizeEntry
#print axioms VMMap.sizeBranches
#print axioms VMMap.sizeCells
#print axioms VMMap.sizeBits
#print axioms VMMap.sizeLinks
#print axioms VMMap.sizeRefs
#print axioms VMMap.sizeVisits
#print axioms VMMap.gasPrefix
#print axioms VMMap.gasOperand
#print axioms VMMap.gasBound
#print axioms VMMap.gasBudget
#print axioms VMMap.gasEarlyCommit
#print axioms VMMap.gasSuffix
#print axioms VMMap.gasFinish
#print axioms VMMap.gasFault
