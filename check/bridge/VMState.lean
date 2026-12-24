namespace VMMap
open Machine

theorem paramSlot (k : Nat) : common_paramSlot k = ParamRead.slot k := by
  unfold common_paramSlot ParamRead.slot
  grind

theorem paramCost (k : Nat) : common_paramCost k = ParamRead.price k := by
  unfold common_paramCost ParamRead.price
  grind

theorem paramOuter (k s : Nat) :
    let outer := if s = 0 then 5 else if s = 1 ∨ s = 2 then 7 else if s = 3 then 5 else 0
    common_paramOuter s = outer ∧
      (s < 4 → ParamRead.read k (ParamRead.input k s) = .error outer) := by
  by_cases invalid : s < 4
  · have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;>
      simp [common_paramOuter,ParamRead.input,ParamRead.empty,ParamRead.nullParent,ParamRead.numberParent]
    apply ParamRead.shortParameters
    simp [ParamRead.leading]
  · simp only [common_paramOuter]
    grind

theorem paramError (k s : Nat) (small : k < 273 → s ≤ 5) :
    ParamRead.read k (ParamRead.input k s) =
      if common_paramError k s ≠ 0 then .error (common_paramError k s)
      else if common_paramValue k s = 0 then .ok .null else .ok (.num (common_paramValue k s)) := by
  by_cases invalid : s < 4
  · rw [(paramOuter k s).2 invalid]
    simp only [common_paramError,common_paramOuter]
    grind
  have length : (ParamRead.leading 1000 (ParamRead.slot k)).length = ParamRead.slot k := by
    simp [ParamRead.leading]
  by_cases direct : k < 273
  · have : s = 4 ∨ s = 5 := by omega
    rcases this with rfl|rfl <;>
      simp [ParamRead.input,common_paramError,common_paramOuter,common_paramValue,paramSlot,direct] <;>
      apply ParamRead.direct _ _ _ length direct
  have hk := Nat.add_sub_of_le (Nat.le_of_not_lt direct)
  generalize eq : k - 273 = j at *
  subst k
  have base : ParamRead.slot (273+j) = 17 := by unfold ParamRead.slot; grind
  have nested : (ParamRead.leading 1000 17).length = 17 := by simp [ParamRead.leading]
  have cases : s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ 8 ≤ s := by omega
  have lo : s ≠ 0 ∧ s ≠ 1 ∧ s ≠ 2 ∧ s ≠ 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl|last
  all_goals
    simp [ParamRead.input,base,common_paramError,common_paramValue,direct,
      lo.1,lo.2.1,lo.2.2.1,lo.2.2.2,
      ParamRead.nested _ _ _ nested]
  · rfl
  · rfl
  · apply ParamRead.shortTuple; simp [ParamRead.leading]
  · simp [ParamRead.get,ParamRead.leading]
  · simp [show s ≠ 4 by omega, show s ≠ 5 by omega, show s ≠ 6 by omega, show s ≠ 7 by omega,
      show ¬s < 4 by omega, show ¬s < 6 by omega, ParamRead.nested _ _ _ nested]
    simp [ParamRead.get,ParamRead.leading]

theorem paramValue (k s g : Nat) (small : k < 273 → s ≤ 5)
    (ok : common_paramError k s = 0) (paid : ParamRead.price k + 5 ≤ g) :
    (ParamRead.run k s g).2.2 = [55,common_paramValue k s] ++ (if k = 17 then [32] else []) := by
  simp [ParamRead.run,ParamRead.execute,paramError k s small,ok,ParamRead.finish,
    show ¬g < ParamRead.price k by omega,Nat.not_lt.mpr paid]
  grind

theorem paramCharge (k s g : Nat) (small : k < 273 → s ≤ 5) :
    common_paramCharge k s g = (ParamRead.run k s g).2.1 := by
  simp only [common_paramCharge,paramCost,ParamRead.run,ParamRead.execute,
    paramError k s small,ParamRead.finish]
  grind

theorem paramStatus (k s g : Nat) (small : k < 273 → s ≤ 5) :
    common_paramStatus k s g = (ParamRead.run k s g).1 := by
  simp only [common_paramStatus,common_paramCharge,paramCost,ParamRead.run,
    ParamRead.execute,paramError k s small,ParamRead.finish]
  grind

theorem paramWidth (k s g : Nat) (small : k < 273 → s ≤ 5)
    (ok : common_paramError k s = 0) (paid : ParamRead.price k + 5 ≤ g) :
    (ParamRead.run k s g).2.2.drop 2 =
      (if common_paramWidth k = 0 then [] else [common_paramWidth k]) := by
  rw [paramValue k s g small ok paid]
  by_cases h : k = 17 <;> simp [common_paramWidth,h]

theorem globalFault (s : Nat) : common_globalFault s = GlobalReg.fault s := by
  unfold common_globalFault GlobalReg.fault
  grind

theorem globalFee (k i n s : Nat) :
    common_globalFee k i n s = GlobalReg.charge k i n s := by
  unfold common_globalFee GlobalReg.charge
  grind

theorem globalSize (k i n s : Nat) :
    common_globalSize k i n s = (GlobalReg.values k i n s).length := by
  rw [GlobalReg.width]
  simp only [common_globalSize,globalFee,GlobalReg.size,Nat.max_def]
  grind

theorem globalRead (n j : Nat) : common_globalRead n j = GlobalReg.old n j := by
  unfold common_globalRead GlobalReg.old
  grind

theorem globalValue (k i n s j : Nat) :
    common_globalValue k i n s j = GlobalReg.item k i n s j := by
  simp only [common_globalValue,globalRead,GlobalReg.item]
  grind

theorem globalSuffix (k i n s g : Nat) (paid : 26 ≤ g) (ok : GlobalReg.fault s = 0) :
    common_globalSuffix (GlobalReg.charge k i n s) g = (GlobalReg.run k i n s g).2.1 := by
  simp only [common_globalSuffix,GlobalReg.run,ok]
  grind

theorem globalCost (k i n s g : Nat) :
    common_globalCost k i n s g = (GlobalReg.run k i n s g).2.1 := by
  by_cases paid : 26 ≤ g
  · by_cases ok : GlobalReg.fault s = 0
    · simp [common_globalCost,Nat.not_lt.mpr paid,globalFault,globalFee,ok,globalSuffix k i n s g paid ok]
    simp [common_globalCost,Nat.not_lt.mpr paid,globalFault,ok,GlobalReg.run]
    grind
  · simp [common_globalCost,GlobalReg.run,show g < 26 by omega]

theorem globalStatus (k i n s g : Nat) :
    common_globalStatus (common_globalCost k i n s g) g s = (GlobalReg.run k i n s g).1 := by
  rw [globalCost]
  simp only [common_globalStatus,globalFault,GlobalReg.run]
  grind

theorem addressSpan (h : Nat) : common_addressSpan h = Address.span h := by
  unfold common_addressSpan Address.span
  repeat' first | omega | split

theorem addressKind (k h : Nat) : common_addressKind k h = Address.accepted k h := by
  apply Bool.eq_iff_iff.mpr
  simp [common_addressKind,Address.accepted]
  grind

theorem addressShape (k h n r : Nat) :
    (common_addressKind k h && common_addressShape k (common_addressSpan h) n r) = Address.fits k h n r := by
  simp [addressKind,addressSpan,common_addressShape,Address.fits,Address.load]
  grind

theorem addressEntry (k t b : Nat) (builder : b ≤ 1025) (load : k < 12 → b = 1025) :
    common_addressEntry k t b = Address.entry k t b := by
  unfold common_addressEntry Address.entry
  grind

theorem addressSpace (k t h n r b : Nat) :
    Address.valid k t h n r b =
      if k ≥ 14 ∧ t = 1 then common_addressSpace b 2
      else t == 3 && Address.fits k h n r && (k < 12 || common_addressSpace b (common_addressSpan h)) := by
  simp [Address.valid,common_addressSpace,addressSpan]
  grind

theorem addressFault (k e : Nat) (ok : Bool) :
    common_addressFault k e ok = Address.fault k e ok := by
  unfold common_addressFault Address.fault
  grind

theorem addressFlag (k : Nat) (ok : Bool) :
    common_addressFlag k ok = Address.flag k ok := by
  simp [common_addressFlag,Address.flag]
  grind

theorem addressWorkchain (h : Nat) (lo : 1024 ≤ h) (hi : h < 1280) :
    common_addressWorkchain h = Address.wc h := by
  unfold common_addressWorkchain Address.wc
  split <;> omega

theorem wireEntry (k t b : Nat) :
    common_wireEntry k t b = DictWire.error k t 1 0 0 b := by
  simp only [common_wireEntry,DictWire.error,DictWire.fits,DictWire.tag]
  grind

theorem wireValid (k n r a : Nat) :
    common_wireValid k n r a = true ↔ DictWire.fits k n r a := by
  simp [common_wireValid,DictWire.fits]
  grind

private def wireTag (k t bit : Nat) := if k = 0 then (if t = 3 then 1 else 0) else bit

theorem wireFault (k t b n r bit : Nat) (tag : t ≤ 3) :
    common_wireFault k (common_wireEntry k t b)
      (common_wireValid k n r (wireTag k t bit)) =
      DictWire.error k t n r bit b := by
  simp only [common_wireFault,common_wireEntry,wireValid,DictWire.error,wireTag,DictWire.tag]
  grind

theorem wireResult (k t n r bit b : Nat) (op : k < 8) (tag : t ≤ 3)
    (emitted : DictWire.error k t n r bit b = 0) :
    let a := wireTag k t bit
    let ok := common_wireValid k n r a
    DictWire.output k t n r bit =
      [common_wireForm k ok,common_wireBits k n ok,common_wireRefs k r a ok,common_wireFlag k ok] := by
  simp only [DictWire.output,common_wireForm,common_wireBits,common_wireRefs,common_wireFlag,
    wireValid,DictWire.tag,DictWire.error,wireTag] at *
  by_cases store : k = 0
  · grind
  simp only [ite_eq_right store] at *
  grind

theorem wireForm (k t n r bit b : Nat) (op : k < 8) (tag : t ≤ 3)
    (emitted : DictWire.error k t n r bit b = 0) :
    (DictWire.output k t n r bit)[0]? =
      some (common_wireForm k (common_wireValid k n r (wireTag k t bit))) := by
  rw [wireResult k t n r bit b op tag emitted]; rfl

theorem wireFlag (k t n r bit b : Nat) (op : k < 8) (tag : t ≤ 3)
    (emitted : DictWire.error k t n r bit b = 0) :
    (DictWire.output k t n r bit)[3]? =
      some (common_wireFlag k (common_wireValid k n r (wireTag k t bit))) := by
  rw [wireResult k t n r bit b op tag emitted]; rfl

theorem wireBits (k t n r bit b : Nat) (op : k < 8) (tag : t ≤ 3)
    (emitted : DictWire.error k t n r bit b = 0) :
    (DictWire.output k t n r bit)[1]? =
      some (common_wireBits k n (common_wireValid k n r (wireTag k t bit))) := by
  rw [wireResult k t n r bit b op tag emitted]; rfl

theorem wireRefs (k t n r bit b : Nat) (op : k < 8) (tag : t ≤ 3)
    (emitted : DictWire.error k t n r bit b = 0) :
    let a := wireTag k t bit
    (DictWire.output k t n r bit)[2]? = some (common_wireRefs k r a (common_wireValid k n r a)) := by
  rw [wireResult k t n r bit b op tag emitted]; rfl

theorem wireCost (k t n r bit b g : Nat) :
    common_wireCost b (DictWire.error k t n r bit b) g = (DictWire.run k t n r bit b g).2.1 := by
  by_cases setup : b = 1
  · subst b
    by_cases ok : DictWire.error k t n r bit 1 = 0 <;>
      simp [common_wireCost,DictWire.run,Page.charge,ok] <;> grind
  by_cases ok : DictWire.error k t n r bit b = 0 <;>
    simp [common_wireCost,DictWire.run,Page.charge,setup,ok] <;> grind

theorem divisionEntry (k f t s : Nat) :
    common_divisionEntry k f t s = Division.fault k f t s [] := by
  simp [common_divisionEntry,Division.fault]
  grind

theorem divisionWidth (k f t s g : Nat) (x y z w : Int) :
    let err := Division.fault k f t s (Division.values k f s x y z w)
    (Division.run k f t s g x y z w).2.1 =
      Page.charge g 0 [common_divisionWidth k, if err = 0 then 5 else 50] := by
  have width : common_divisionWidth k = if 7 ≤ k ∨ k = 2 ∨ k = 5 then 34 else 26 := by
    unfold common_divisionWidth; grind
  simp only [Division.run,width]
  grind

theorem divisionProduct (k : Nat) :
    common_divisionProduct k = true ↔ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 10 ∨ k = 11 := by
  simp [common_divisionProduct]
  grind

theorem divisionPower (k f s : Nat) (x y z w : Int) (op : k ≤ 12) :
    let pow : Int := 2^(s-1)
    let factor := if common_divisionProduct k then y else if common_divisionPower k = 2 then pow else 1
    let n := x * factor + (if f < 4 then w else 0)
    let d := if common_divisionPower k = 1 then pow else z
    Division.values k f s x y z w =
      if s = 0 ∨ 257 < s ∨ d = 0 then Division.select f Division.nan Division.nan
      else
        let qr := Division.signed (f%4) n d
        Division.select f (Division.clip qr.1) (Division.clip qr.2) := by
  have num : common_divisionPower k = 2 ↔ k = 6 ∨ k = 7 ∨ k = 12 := by
    unfold common_divisionPower; grind
  have den : common_divisionPower k = 1 ↔
      k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 9 ∨ k = 11 := by
    unfold common_divisionPower; grind
  have distribute (c : Prop) [Decidable c] (u v : Int) :
      x * (if c then u else v) = if c then x*u else x*v := by split <;> rfl
  simp only [Division.values,divisionProduct,num,den,distribute,Int.mul_one]

theorem divisionSelect (f : Nat) (q r : Int) :
    Division.select f q r =
      if common_divisionSelect f = 1 then [q] else if common_divisionSelect f = 2 then [r] else [q,r] := by
  unfold Division.select common_divisionSelect
  grind

theorem divisionDiff (x y : Nat) (borrow : Bool) (left : x < 256) (byte : y < 256) :
    let v := common_divisionDiff x y borrow
    v % 256 + y + borrow.toNat = x + (if v < 256 then 256 else 0) := by
  cases borrow <;> simp [common_divisionDiff] <;> split <;> omega

theorem divisionRound (f : Nat) (neg : Bool) (x d : Int) (pos : 0 < d) (mode : f%4 ≠ 3) :
    let r := x%d
    let cmp := if 2*r < d then 0 else if 2*r = d then 1 else 2
    let up := common_divisionRound f neg (decide (r = 0)) cmp
    let q := x/d + (if up then 1 else 0)
    (Division.positive (f%4) (if neg then -x else x) d).1 = if neg then -q else q := by
  have lo := Int.emod_nonneg x (by omega : d ≠ 0)
  have hi := Int.emod_lt_of_pos x pos
  have abs : (d.natAbs : Int) = d := by omega
  cases neg <;> simp [Division.positive,common_divisionRound,Int.neg_ediv,
    Int.neg_emod,Int.dvd_iff_emod_eq_zero,Int.sign_eq_one_of_pos pos,abs] <;> grind

theorem divisionStatus (k f t s : Nat) (q r : Int) (valid : common_divisionEntry k f t s = 0) :
    let m := common_divisionSelect f
    common_divisionStatus k (decide (m = 2 ∨ q ≠ Division.nan)) (decide (m = 1 ∨ r ≠ Division.nan)) =
      Division.fault k f t s (Division.select f q r) := by
  rw [divisionEntry] at valid
  simp only [divisionSelect,common_divisionStatus,Division.fault] at *
  split <;> grind

end VMMap

#print axioms VMMap.paramSlot
#print axioms VMMap.paramCost
#print axioms VMMap.paramOuter
#print axioms VMMap.paramError
#print axioms VMMap.paramValue
#print axioms VMMap.paramCharge
#print axioms VMMap.paramStatus
#print axioms VMMap.paramWidth
#print axioms VMMap.globalFault
#print axioms VMMap.globalFee
#print axioms VMMap.globalSize
#print axioms VMMap.globalRead
#print axioms VMMap.globalValue
#print axioms VMMap.globalSuffix
#print axioms VMMap.globalCost
#print axioms VMMap.globalStatus
#print axioms VMMap.addressSpan
#print axioms VMMap.addressKind
#print axioms VMMap.addressShape
#print axioms VMMap.addressEntry
#print axioms VMMap.addressSpace
#print axioms VMMap.addressFault
#print axioms VMMap.addressFlag
#print axioms VMMap.addressWorkchain
#print axioms VMMap.wireEntry
#print axioms VMMap.wireValid
#print axioms VMMap.wireFault
#print axioms VMMap.wireResult
#print axioms VMMap.wireForm
#print axioms VMMap.wireFlag
#print axioms VMMap.wireBits
#print axioms VMMap.wireRefs
#print axioms VMMap.wireCost
#print axioms VMMap.divisionEntry
#print axioms VMMap.divisionWidth
#print axioms VMMap.divisionProduct
#print axioms VMMap.divisionPower
#print axioms VMMap.divisionSelect
#print axioms VMMap.divisionDiff
#print axioms VMMap.divisionRound
#print axioms VMMap.divisionStatus
