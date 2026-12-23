namespace VMMap
open Machine

theorem prefixWidth (n tag top refs : Nat) (q : Bool) (data field : List Nat) :
    field.length < common_prefixWidth n ↔
      (Begins.step true q n tag top refs data field).1 = 6 := by
  simp only [common_prefixWidth, Begins.step, Begins.check]
  grind

theorem prefixCut (data pat : List Nat) (q : Bool) (refs : Nat)
    (ok : (Begins.check q data pat refs).1 = 0) :
    (Begins.check q data pat refs).2.head? =
      some (common_prefixCut (pat.isPrefixOf data) pat.length : Int) := by
  cases q <;> by_cases h : pat.isPrefixOf data <;>
    simp [common_prefixCut, Begins.check, h] at *

theorem refFault (load : Bool) (i refs bits : Nat) :
    common_refFault i refs = (Reads.reference load i refs bits).1 := by
  simp [common_refFault, Reads.reference]; grind

theorem runStep (want b n : Nat) :
    common_runStep n b want = Reads.leading want (List.replicate n want ++ [b]) := by
  by_cases h : b = want
  · subst b
    rw [show List.replicate n want ++ [want] = List.replicate (n+1) want by
      rw [List.replicate_succ']]
    simp [common_runStep, Reads.allEqual]
  · simpa [common_runStep,h] using (Reads.firstChange n want b [] h).symm

theorem loadWidth (n refs field : Nat) (pre q : Bool) (ok : field ≤ 255) :
    Loads.step false pre q 2 n refs field = Loads.split pre q n refs (common_loadWidth field) := by
  simp [Loads.step, common_loadWidth, Nat.not_lt.mpr ok]

theorem loadSlices (pre q : Bool) (n r w : Nat) (ok : w ≤ n ∨ q) :
    (Loads.split pre q n r w).2.length =
      4 * common_loadSlices pre (decide (w ≤ n)) + q.toNat := by
  by_cases h : w ≤ n <;> cases pre <;> cases q <;>
    simp [Loads.split, common_loadSlices, h] at *

theorem integerLimit (k r t : Nat) (bits : List Nat) (hk : k < 8) (nonempty : t ≠ 0) :
    Numbers.step k 2 r t bits =
      let a := Capacity.arg t (common_integerLimit (k%2 == 0))
      if a ≠ 0 then (a,[]) else
        Numbers.load false (k%2 == 0) (k%8%4 ≥ 2) (k%8 ≥ 4) (t-3) r bits := by
  simp only [Numbers.step, common_integerLimit]
  grind

theorem paddedWidth (i refs : Nat) (bits : List Nat) (h : i < 8) :
    Numbers.step (16+i) 2 refs 0 bits =
      (0,[0,Int.ofNat bits.length,0,Int.ofNat refs] ++
        Numbers.encode (Numbers.value false false (common_paddedWidth i) bits)) := by
  simp [Numbers.step, common_paddedWidth,show 16 + i < 24 by omega,show 16+i-15=i+1 by omega]
  grind

-- Position inside the reversed byte order used by Numbers.little.
theorem littleSource (bits : List Nat) (bytes byte bit : Nat)
    (valid : byte < bytes) (inside : bit < 8) :
    bits[common_littleSource (8*bytes) byte bit]? =
      ((bits.drop (8*(bytes-1-byte))).take 8)[bit]? := by
  simp [common_littleSource,inside,List.getElem?_drop]
  congr 1
  omega

theorem cellLevel (m : Nat) : common_cellLevel m = Metadata.level m := by
  simp only [common_cellLevel,Metadata.level]
  grind

theorem depthStep (child : Nat) (rest : List Nat) :
    common_depthStep (Metadata.sliceDepth rest) child = Metadata.sliceDepth (child::rest) := by
  simp [common_depthStep,Metadata.sliceDepth,Nat.max_def]
  grind

theorem slotStep (mask bit level : Nat) :
    common_slotStep (Metadata.rank mask (min bit level)) bit level (mask.testBit bit) =
      Metadata.rank mask (min (bit+1) level) := by
  by_cases h : bit < level
  · simp [common_slotStep,h, Nat.min_eq_left (show bit ≤ level by omega),
          Nat.min_eq_left (show bit+1 ≤ level by omega), Metadata.rank, List.range_succ]
    cases hm : mask.testBit bit <;> simp_all
  · simp [common_slotStep,h, Nat.min_eq_right (show level ≤ bit by omega),
          Nat.min_eq_right (show level ≤ bit+1 by omega)]

theorem coldCost (c g f : Nat) (b : Bool) (xs : List Int) :
    let r := Literal.run (common_coldCost c g b) g (f,none)
    let s := OpenCell.run c g (b,f,xs)
    (r.1,r.2.1) = (s.1,s.2.1) := by
  cases b <;> by_cases h : g < c <;> simp [common_coldCost,OpenCell.run,h]

theorem endFault (n r : Nat) (e : Bool) :
    common_endFault n r = (OpenCell.step 0xd1 2 n r e).2.1 := rfl

theorem quietItems (n r : Nat) (e : Bool) :
    common_quietItems (!e) = (OpenCell.step 0x3b 3 n r e).2.2.length := by
  cases e <;> rfl

theorem builderFits (n r x y : Nat) :
    common_builderFits n r x y = true ↔ Builder.fits n r x y := by
  simp only [common_builderFits,Builder.fits]
  grind

theorem builderFault (n r x y : Nat) (q : Bool) :
    common_builderFault q (common_builderFits n r x y) =
      (Builder.check q n r x y).1 := by
  simp only [common_builderFault,common_builderFits,Builder.check,Builder.fits]
  grind

theorem builderFree (n r : Nat) :
    Builder.step 0x37 2 n r 0 0 =
      (0,[Int.ofNat (common_builderFree 1023 n),Int.ofNat (common_builderFree 4 r)]) := by
  simp [Builder.step,common_builderFree]

theorem builderCharge (g c : Nat) (alloc : Bool) :
    common_allocate c (alloc && decide (c ≤ g)) =
      Builder.spend g 0 ([c] ++ if alloc then [500] else []) := by
  cases alloc <;> simp [Builder.spend,common_allocate] <;> grind

theorem storeBits (k n r x y : Nat) (rev q : Bool) (ok : Store.room k n r x y) :
    (Store.store k rev q n r x y).2[1]? = some (Int.ofNat (n+common_storeBits k x)) := by
  cases q <;> by_cases h : k < 2 <;> simp [Store.store,ok,h,common_storeBits]

theorem storeRefs (k n r x y : Nat) (rev q : Bool) (ok : Store.room k n r x y) :
    (Store.store k rev q n r x y).2[2]? = some (Int.ofNat (r+common_storeRefs k y)) := by
  cases q <;> by_cases h : k < 2 <;> simp [Store.store,ok,h,common_storeRefs]

theorem storeAlloc (k n r x y : Nat) :
    Store.allocation k 3 n r x y =
      if common_storeAlloc k (decide (Store.room k n r x y)) then [500] else [] := by
  simp [common_storeAlloc,Store.allocation];grind

theorem restoreIndex (rev : Bool) :
    Store.rollback rev = [Int.ofNat (common_restoreIndex rev false),Int.ofNat (common_restoreIndex rev true),-1] := by
  cases rev <;> rfl

local instance (s : Bool) (w : Nat) (x : Int) : Decidable (Bits.fits s w x) := by
  unfold Bits.fits
  split <;> infer_instance

theorem storeFailure (n w : Nat) (x : Int) (rev le s nan : Bool) :
    common_storeFailure (decide (n+w ≤ 1023)) (decide (¬ nan ∧ Bits.fits s w x)) =
      (IntegerStore.write false rev le s nan n w x).1 := by
  simp only [common_storeFailure,IntegerStore.write,IntegerStore.reject]
  grind

theorem writeFault (q rev : Bool) (code : Nat) :
    common_writeFault q code = (IntegerStore.reject q rev code).1 := by
  cases q <;> rfl

theorem writeIndex (w i : Nat) :
    common_writeIndex w i = IntegerStore.index false w i := by
  simp [common_writeIndex,IntegerStore.index]
  omega

theorem littleIndex (b pos w : Nat) (h : pos < 8) :
    common_littleIndex b pos = IntegerStore.index true w (8*b+pos) := by
  simp [common_littleIndex,IntegerStore.index]
  omega

theorem inlineWidth (words raw : Nat) :
    BitStore.literal words raw =
      BitStore.trim ((List.range (common_inlineWidth words)).reverse.map
        fun i => if raw.testBit i then 1 else 0) := rfl

theorem markStep (xs : List Int) (b : Bool) :
    common_markStep (BitStore.trim xs).length xs.length b =
      (BitStore.trim (xs ++ [if b then 1 else 0])).length := by
  cases b <;> simp [common_markStep,BitStore.trim]

theorem repeatFault (t limit : Nat) :
    common_repeatFault t limit = BitStore.valueFault t limit := by
  simp only [common_repeatFault,BitStore.valueFault]
  grind

theorem repeatBit (k n r x y : Nat) (hx : BitStore.valueFault x 1023 = 0)
    (hy : k = 66 → BitStore.valueFault y 1 = 0) :
    BitStore.fill k 2 n r x y =
      BitStore.append n r 0 (List.replicate (x-2) (if common_repeatBit k y then 1 else 0)) := by
  simp only [BitStore.fill,common_repeatBit]
  grind

theorem inlineFault (k tag n r x y z raw : Nat) :
    common_inlineFault (decide (k ≠ 128 ∨ raw < 2^(common_inlineWidth x))) z
      (if k = 128 then y else k-31) = 6 ↔ (BitStore.inline k tag n r x y z raw).1 = 6 := by
  simp only [common_inlineFault,common_inlineWidth,BitStore.inline,BitStore.append]
  grind

theorem endOperand (tag flag : Nat) :
    common_endOperand tag flag = (SpecialEnd.outcome tag flag (some 0)).1 := by
  simp only [common_endOperand,SpecialEnd.outcome]
  grind

theorem prunedWidth (n r m : Nat) (xs : List Nat) :
    SpecialEnd.pruned n r m xs = true ↔
      (r = 0 ∧ 1 ≤ m ∧ m ≤ 7 ∧ n = common_prunedWidth (SpecialEnd.count m)) ∧
      SpecialEnd.depths (xs.drop (32*SpecialEnd.count m)) := by
  simp [common_prunedWidth,SpecialEnd.pruned]

theorem merkleWidth (n r k : Nat) (xs hashes : List Nat) :
    SpecialEnd.merkle n r k xs hashes = true ↔
      r = k ∧ n = common_merkleWidth k ∧ xs = hashes ++ List.replicate (2*k) 0 := by
  simp [common_merkleWidth,SpecialEnd.merkle]

theorem depthOk (hi lo : Nat) (xs : List Nat) :
    SpecialEnd.depths (hi::lo::xs) = (common_depthOk hi lo && SpecialEnd.depths xs) := by
  simp [common_depthOk,SpecialEnd.depths,Nat.mul_comm hi 256]
  grind

theorem specialFault (flag : Nat) (h : flag ≠ 0) (v : Option Nat) :
    common_specialFault (decide (flag ≠ 1)) v.isSome = (SpecialEnd.outcome 4 flag v).1 := by
  cases v <;> simp [common_specialFault,SpecialEnd.outcome,h] <;> grind

theorem dataHeader (k b c : Nat) :
    common_dataHeader k = (DataPush.layout k b c).1 := by
  simp only [common_dataHeader,DataPush.layout]
  grind

theorem dataRefs (k b c : Nat) :
    common_dataRefs k b = (DataPush.layout k b c).2.2 := by
  simp only [common_dataRefs,DataPush.layout]
  grind

theorem dataOctets (k b c : Nat) (hc : c < 256) :
    common_dataOctets k b c = (DataPush.layout k b c).2.1 := by
  simp only [common_dataOctets,DataPush.layout]
  repeat' first | split | (simp only <;> omega)

theorem dataFault (g refs : Nat) (code : List Nat) (k b c head size count : Nat)
    (hk : code[0]?.getD 0 = k) (hb : code[1]?.getD 0 = b) (hc : code[2]?.getD 0 = c)
    (hl : DataPush.layout k b c = (head,size,count)) (hr : count ≤ 4)
    (budget : 10 + head + 50 ≤ g) :
    common_dataFault code.length size refs count = 6 ↔
      DataPush.run g refs code = some (6,10 + head + 50,[0]) := by
  by_cases short : code.length < size ∨ refs < count
  · have fault : common_dataFault code.length size refs count = 6 := by
      unfold common_dataFault
      grind
    simp only [DataPush.run,hk,hb,hc,hl,show ¬count > 4 by omega,short,fault]
    simp [Builder.spend,show ¬ 10 + head > g by omega, show ¬ 10 + head + 50 > g by omega]
  · have fault : common_dataFault code.length size refs count ≠ 6 := by
      unfold common_dataFault
      grind
    simp only [DataPush.run,hk,hb,hc,hl,show ¬count > 4 by omega,short,fault]
    have unreachable (p : Prop) [Decidable p] (n : Nat) (xs : List Nat) :
        (if p then some (14,n,[n]) else some (0,n,xs)) ≠ some (6,10 + head + 50,[0]) := by
      split <;> simp
    simp [unreachable]

theorem dataCold (g refs : Nat) (code : List Nat) (k b c head size : Nat)
    (hk : code[0]?.getD 0 = k) (hb : code[1]?.getD 0 = b) (hc : code[2]?.getD 0 = c)
    (hl : DataPush.layout k b c = (head,size,refs)) (hr : refs ≤ 4) (hs : code.length = size) :
    (DataPush.run g refs code).map (fun t => t.2.1) =
      some (Builder.spend g 0 ([10+head] ++ (if common_dataCold k then [100] else []) ++ [5])) := by
  have load : common_dataCold k = true ↔ k = 137 ∨ k = 138 := by
    unfold common_dataCold
    grind
  simp [DataPush.run,hk,hb,hc,hl,show ¬ refs > 4 by omega,hs,load,-Option.map_eq_some_iff]
  rw [apply_ite (Option.map _)]
  simp

end VMMap

#print axioms VMMap.prefixWidth
#print axioms VMMap.prefixCut
#print axioms VMMap.refFault
#print axioms VMMap.runStep
#print axioms VMMap.loadWidth
#print axioms VMMap.loadSlices
#print axioms VMMap.integerLimit
#print axioms VMMap.paddedWidth
#print axioms VMMap.littleSource
#print axioms VMMap.cellLevel
#print axioms VMMap.depthStep
#print axioms VMMap.slotStep
#print axioms VMMap.coldCost
#print axioms VMMap.endFault
#print axioms VMMap.quietItems
#print axioms VMMap.builderFits
#print axioms VMMap.builderFault
#print axioms VMMap.builderFree
#print axioms VMMap.builderCharge
#print axioms VMMap.storeBits
#print axioms VMMap.storeRefs
#print axioms VMMap.storeAlloc
#print axioms VMMap.restoreIndex
#print axioms VMMap.storeFailure
#print axioms VMMap.writeFault
#print axioms VMMap.writeIndex
#print axioms VMMap.littleIndex
#print axioms VMMap.inlineWidth
#print axioms VMMap.markStep
#print axioms VMMap.repeatFault
#print axioms VMMap.repeatBit
#print axioms VMMap.inlineFault
#print axioms VMMap.endOperand
#print axioms VMMap.prunedWidth
#print axioms VMMap.merkleWidth
#print axioms VMMap.depthOk
#print axioms VMMap.specialFault
#print axioms VMMap.dataHeader
#print axioms VMMap.dataRefs
#print axioms VMMap.dataOctets
#print axioms VMMap.dataFault
#print axioms VMMap.dataCold
