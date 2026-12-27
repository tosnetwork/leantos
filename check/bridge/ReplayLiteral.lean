namespace ReplayLiteral
open Machine
open ReplayWidth (Trial Answer meter settle paid)
def tinyPad (x : Nat) := if x ≤ 10 then 0 else 255
def fixedPad (x : Nat) := if x ≤ 127 then 0 else 255
def longCode (x : Nat) := if x ≥ 248 then 6 else if x > 240 ∧ x ≠ 247 then 4 else 0
open Machine.Literal

def tinyWord (k : Nat) :=
  placed (decide (tinyPad k ≠ 0)) (tinyPad k / 16 * 16 + k) []

theorem tinyExact (k : Nat) (h : k < 16) : decode33 (tinyWord k) = tiny k := by
  rw [←tinyValue k h]
  by_cases a : k ≤ 10
  · simp [tinyWord,tinyPad,a,Nat.not_lt.mpr a]
  · simp [tinyWord,tinyPad,a,Nat.lt_of_not_ge a]

def shortWord (a : Nat) (xs : List Nat) :=
  placed (decide (fixedPad a ≠ 0)) a xs

theorem fixedExact (a : Nat) (xs : List Nat) :
    shortWord a xs = placed (decide (128 ≤ a)) a xs := by
  have eq : fixedPad a ≠ 0 ↔ 128 ≤ a := by unfold fixedPad;split <;> omega
  simp [shortWord,eq]

def words (op : Nat) (args : List Nat) : Nat × List Nat :=
  if op < 128 then (0,tinyWord (op%16))
  else match args with
  | [] => (6,[])
  | a::xs =>
    if op = 130 then
      if xs.length ≠ a/8+2 then (6,[]) else
      (longCode a,if longCode a = 0 then longWord a xs else [])
    else if op < 130 then
      if xs.length = (if op = 128 then 0 else 1) then (0,shortWord a xs) else (6,[])
    else if op = 131 ∧ a = 255 then (0,[])
    else (0,powerWord op (a+1))

def decode (data : Nat × List Nat) : Trial :=
  (data.1,if data.2 = [] then none else some (decode33 data.2))

theorem placedFull (b : Bool) (lead : Nat) (xs : List Nat) : placed b lead xs ≠ [] := by
  simp [placed]

theorem powerFull (op n : Nat) : powerWord op n ≠ [] := by
  unfold powerWord
  split
  · exact placedFull _ _ _
  split <;> exact placedFull _ _ _

theorem smallPush (x : Int) (h : -(2^256) ≤ x ∧ x < 2^256) :
    push x = (0,some x) := by simp only [push,h,and_self,↓reduceIte]

theorem powerFits (op a : Nat) (ha : a < 256) (ok : ¬(op = 131 ∧ a = 255)) :
    push (decode33 (powerWord op (a+1))) = (0,some (decode33 (powerWord op (a+1)))) := by
  apply smallPush
  rw [powerValue _ _ (by omega)]
  have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (show a+1 ≤ 256 by omega)
  have high : (2:Int)^(a+1) ≤ 2^256 := by simpa using Int.ofNat_le.mpr le
  have pos : (0:Int) < 2^(a+1) := Int.pow_pos (by decide)
  split
  · have lt := Nat.pow_le_pow_right (show 0 < 2 by decide) (show a+1 ≤ 255 by omega)
    have low : (2:Int)^(a+1) ≤ 2^255 := by simpa using Int.ofNat_le.mpr lt
    omega
  split <;> omega

theorem longExact (a : Nat) (xs : List Nat) (h : ∀ i ∈ xs, i < 256) :
    decode (words 130 (a::xs)) = Machine.Literal.read 130 (a::xs) := by
  rw [longDecision _ _ h]
  have e : longCode a = longFault a := rfl
  by_cases len : xs.length = a/8+2
  · by_cases z : longFault a = 0 <;>
      simp [words,decode,e,len,z,longWord,placedFull]
  · simp [words,decode,len]

theorem wordExact (op : Nat) (args : List Nat) (lo : 112 ≤ op) (hi : op ≤ 133)
    (good : ∀ i ∈ args, i < 256) (one : op = 128 → args.length ≤ 1) :
    decode (words op args) = Machine.Literal.read op args := by
  by_cases small : op < 128
  · have k : op%16 = op-112 := by omega
    have t := tinyExact (op%16) (by omega)
    have full : tinyWord (op%16) ≠ [] := placedFull _ _ _
    simp only [words,small,↓reduceIte,decode,full,t,Machine.Literal.read]
    rw [k]
    exact (smallPush _ (by unfold tiny;split <;> omega)).symm
  cases args with
  | nil => simp [words,small,decode,Machine.Literal.read]
  | cons a xs =>
    have ha := good a (by simp)
    by_cases x : op = 128
    · subst op
      have ee := one rfl
      simp at ee
      subst xs
      have b := signedRange a 128 (by omega)
      simp [words,decode,fixedExact,placedFull,byteValue a ha,Machine.Literal.read,smallPush _ (by omega : -((2:Int)^256) ≤ signed a 128 ∧ signed a 128 < 2^256)]
    by_cases y : op = 129
    · subst op
      by_cases len : xs.length = 1
      · obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp len
        have hd := good d (by simp)
        have b := signedRange (a*256+d) 32768 (by omega)
        simp [words,decode,fixedExact,placedFull,pairValue a d ha hd,Machine.Literal.read,smallPush _ (by omega : -((2:Int)^256) ≤ signed (a*256+d) 32768 ∧ signed (a*256+d) 32768 < 2^256)]
      · simp [words,decode,len,Machine.Literal.read]
    by_cases z : op = 130
    · subst op;exact longExact a xs (by grind)
    have lower : ¬ op < 130 := by omega
    have same : Machine.Literal.read op (a::xs) = Machine.Literal.read op [a] := by simp [Machine.Literal.read,small,x,y,z]
    rw [same,powerDecision _ _ (by omega) ha]
    by_cases nan : op = 131 ∧ a = 255
    · simp [words,decode,nan]
    · simp [words,decode,small,z,lower,nan,powerFull,powerFits op a ha nan]

theorem faultBound (op : Nat) (args : List Nat) : (words op args).1 ≤ 6 := by
  unfold words
  split
  · simp
  cases args with
  | nil => simp
  | cons a xs =>
    simp only
    have b : longCode a ≤ 6 := by unfold longCode;split <;> first | decide | split <;> decide
    repeat' first | (simp [b]) | split

def price (op : Nat) (args : List Nat) :=
  if op < 128 then 18 else if op = 130 then (if args.headD 0 ≥ 248 then 10 else 23)
  else if op = 129 then 34 else 26

theorem priceExact (op : Nat) (args : List Nat) : price op args = base op args := by
  unfold price base; grind

theorem literalExact (op g : Nat) (args : List Nat) (lo : 112 ≤ op) (hi : op ≤ 133)
    (good : ∀ i ∈ args, i < 256) (one : op = 128 → args.length ≤ 1) :
    settle (price op args) g (decode (words op args)) =
    run (base op args) g (Machine.Literal.read op args) := by
  have small : (decode (words op args)).1 ≠ 14 := by
    change (words op args).1 ≠ 14
    have := faultBound op args
    omega
  rw [paid _ _ _ small,priceExact,wordExact _ _ lo hi good one]

theorem resultWidth (op : Nat) (args : List Nat)
    (good : ∀ i ∈ args, i < 256) :
    (words op args).2.length = 0 ∨ (words op args).2.length = 33 := by
  unfold words
  split
  · exact .inr (placedLength _ _ (by decide))
  cases args with
  | nil => exact .inl rfl
  | cons a xs =>
    have ha := good a (by simp)
    simp only
    split
    · split
      · exact .inl rfl
      · split
        · unfold longWord
          apply Or.inr
          apply placedLength
          unfold longCode at *
          split at * <;> omega
        · exact .inl rfl
    split
    · split <;> split <;> first | exact .inl rfl | exact .inr (placedLength _ _ (by omega))
    split
    · exact .inl rfl
    · apply Or.inr
      simp only [powerWord]
      split
      · exact placedLength _ _ (by simp;omega)
      split <;> exact placedLength _ _ (by simp;omega)

def literalWire (op g : Nat) (args : List Nat) :=
  let data := words op args
  let (status,gas) := meter (price op args) g data.1
  (status,gas,if status ≠ 0 then [if status = 14 then gas else 0] else data.2)

def unpack (r : Nat × Nat × List Nat) : Answer :=
  (r.1,r.2.1,if r.1 ≠ 0 then some (r.2.2.headD 0 : Nat)
    else (decode (0,r.2.2)).2)

theorem unpacked (op g : Nat) (args : List Nat) :
    unpack (literalWire op g args) = settle (price op args) g (decode (words op args)) := by
  simp only [unpack,literalWire,settle,decode]
  split <;> simp_all <;> rfl

theorem literalRow (op g : Nat) (args : List Nat) (lo : 112 ≤ op) (hi : op ≤ 133)
    (good : ∀ i ∈ args, i < 256) (one : op = 128 → args.length ≤ 1) :
    unpack (literalWire op g args) =
    Literal.run (Literal.base op args) g (Literal.read op args) := by
  rw [unpacked,literalExact _ _ _ lo hi good one]
end ReplayLiteral
#print axioms ReplayLiteral.tinyExact
#print axioms ReplayLiteral.fixedExact
#print axioms ReplayLiteral.placedFull
#print axioms ReplayLiteral.powerFull
#print axioms ReplayLiteral.smallPush
#print axioms ReplayLiteral.powerFits
#print axioms ReplayLiteral.longExact
#print axioms ReplayLiteral.wordExact
#print axioms ReplayLiteral.faultBound
#print axioms ReplayLiteral.priceExact
#print axioms ReplayLiteral.literalExact
#print axioms ReplayLiteral.resultWidth
#print axioms ReplayLiteral.unpacked
#print axioms ReplayLiteral.literalRow
