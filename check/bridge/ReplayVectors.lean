namespace ReplayVectors
open Machine
open ReplayBuilder (applyArg applyOK)
abbrev Bits := List Nat
abbrev Out := Nat × List Int

def beginsWith (q : Bool) (xs pat : Bits) (r : Nat) : Out :=
  let hit := ReplayCompare.scan pat xs
  let f := common_sliceFault q hit
  if f ≠ 0 then (f,[]) else
    (0,[Int.ofNat (common_prefixCut hit pat.length),Int.ofNat xs.length,0,Int.ofNat r] ++
      if q then [if hit then -1 else 0] else [])

theorem beginsWithExact (q : Bool) (xs pat : Bits) (r : Nat) :
    beginsWith q xs pat r = Begins.check q xs pat r := by
  have e : ReplayCompare.scan pat xs = pat.isPrefixOf xs := by
    apply Bool.eq_iff_iff.mpr
    rw [ReplayCompare.scanOK,List.isPrefixOf_iff_prefix,List.prefix_iff_eq_take]
  cases q <;> cases h : pat.isPrefixOf xs <;>
    simp [beginsWith,e,h,Begins.check,common_sliceFault,common_prefixCut]

def begins (imm q : Bool) (len tag top r : Nat) (xs ys : Bits) : Out :=
  if imm && decide (ys.length < common_prefixWidth len) then (6,[])
  else if tag = 0 ∨ (!imm && top == 0) then (2,[])
  else if tag = 1 ∨ (!imm && top == 1) then (7,[])
  else beginsWith q xs (if imm then Begins.unpad ys else ys) r

theorem beginsExact (imm q : Bool) (len tag top r : Nat) (xs ys : Bits) :
    begins imm q len tag top r xs ys = Begins.step imm q len tag top r xs ys := by
  simp only [begins,beginsWithExact,common_prefixWidth,Begins.step] <;> rfl

def ref (take : Bool) (i refs n : Nat) : Out :=
  let e := common_refFault i refs
  if e ≠ 0 then (e,[]) else
    (0,[Int.ofNat i] ++ if take then [0,Int.ofNat n,1,Int.ofNat refs] else [])

theorem refExact (take : Bool) (i refs n : Nat) : ref take i refs n = Reads.reference take i refs n := by
  by_cases h : i < refs <;> simp [ref,Reads.reference,common_refFault,h]

def reads (k tag top r : Nat) (xs : Bits) : Out :=
  let dyn := k = 72 ∨ k = 98
  let err := applyArg top (if k = 72 then 3 else 1)
  if tag = 0 ∨ (dyn ∧ top = 0) then (2,[])
  else if dyn ∧ err ≠ 0 then (err,[])
  else if tag ≠ 2 then (7,[])
  else if k = 212 then ref true 0 r xs.length
  else if k = 72 then ref false (top-3) r xs.length
  else if k < 96 then ref false (k-76) r xs.length
  else
    let n := Int.ofNat (ReplayCompare.runCount (if k = 98 then top-3 else k-96) xs)
    (0,[n,n,Int.ofNat xs.length,0,Int.ofNat r])

theorem readsExact (k tag top r : Nat) (xs : Bits) (ht : top < 2^32) :
    reads k tag top r xs = Reads.step k tag top r xs := by
  simp only [reads,applyOK top (if k = 72 then 3 else 1) ht (by split <;> decide),refExact,ReplayCompare.countOK,
    Reads.step,Reads.run,Reads.leading] <;> rfl

def numbers (k tag r t : Nat) (xs : Bits) : Out :=
  let sg := k%2 == 0
  let arg := applyArg t (common_integerLimit sg)
  if (k ≥ 210 ∨ (8 ≤ k ∧ k < 16)) ∧ t = 260 then (6,[])
  else if tag = 0 ∨ (k < 8 ∧ t = 0) then (2,[])
  else if k < 8 ∧ arg ≠ 0 then (arg,[])
  else if tag ≠ 2 then (7,[])
  else if 16 ≤ k ∧ k < 24 then
    (0,[0,Int.ofNat xs.length,0,Int.ofNat r] ++
      Numbers.encode (Numbers.value false false (common_paddedWidth (k-16)) xs))
  else if 80 ≤ k ∧ k < 96 then
    Numbers.load true sg (k%8 ≥ 4) (k%16 ≥ 8) (if k%4 < 2 then 32 else 64) r xs
  else
    let mode := if k ≥ 210 then k%2 else k%8
    Numbers.load false sg (mode%4 ≥ 2) (mode ≥ 4) (t-3) r xs

theorem numbersExact (k tag r t : Nat) (xs : Bits) (ht : t < 2^32) :
    numbers k tag r t xs = Numbers.step k tag r t xs := by
  have width (sg : Bool) : common_integerLimit sg + 3 < 2^32 := by cases sg <;> decide
  simp only [numbers,applyOK t _ ht (width (k%2 == 0)),Numbers.step]
  simp only [common_integerLimit]
  by_cases p : 16 ≤ k ∧ k < 24
  · simp only [p,common_paddedWidth,show k-16+1 = k-15 by omega] <;> rfl
  · simp only [p,↓reduceIte] <;> rfl

def depth : Bits → Nat
  | [] => 0
  | x::xs => common_depthStep (depth xs) x

theorem depthExact (xs : Bits) : depth xs = Metadata.sliceDepth xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [depth,ih,Metadata.sliceDepth]
    unfold common_depthStep
    split <;> omega

-- Slots contain a height followed by 32 opaque bytes.
def inspect (k tag t m : Nat) (children slots : Bits) : Nat × Bits :=
  let bad := if k ≥ 112 then applyArg t 3 else 0
  if bad ≠ 0 then (bad,[])
  else if tag = 0 then (2,[])
  else if k = 100 then if tag = 2 then (0,[depth children]) else (7,[])
  else if k = 101 ∧ tag = 1 then (0,[0])
  else if tag ≠ 3 then (7,[])
  else if k = 102 then (0,[common_cellLevel m])
  else if k = 103 then (0,[m])
  else
    let i := if k ≥ 112 then t-3 else if k = 101 then 3 else k%4
    let entry := slots.drop (33 * Metadata.rank m i)
    if k = 112 ∨ (104 ≤ k ∧ k < 108) then (0,(entry.drop 1).take 32)
    else (0,entry.take 1)

theorem metaExact (k tag t m : Nat) (xs ys : Bits) (ht : t < 2^32) :
    inspect k tag t m xs ys = Metadata.step k tag t m xs ys := by
  have level : common_cellLevel m = Metadata.level m := by
    unfold common_cellLevel Metadata.level
    grind
  simp only [inspect,applyOK t 3 ht (by decide),depthExact,level,Metadata.step] <;> rfl
end ReplayVectors
#print axioms ReplayVectors.beginsWithExact
#print axioms ReplayVectors.beginsExact
#print axioms ReplayVectors.refExact
#print axioms ReplayVectors.readsExact
#print axioms ReplayVectors.numbersExact
#print axioms ReplayVectors.depthExact
#print axioms ReplayVectors.metaExact
