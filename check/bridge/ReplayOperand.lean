namespace ReplayOperand
open Machine Machine.Comparison ReplayWidth

def accepted (k : Nat) : Prop :=
  k ≤ 8 ∨ 10 ≤ k ∧ k ≤ 14 ∨ 16 ≤ k ∧ k ≤ 21 ∨ 24 ≤ k ∧ k ≤ 37 ∨
  40 ≤ k ∧ k ≤ 43 ∨ 48 ≤ k ∧ k ≤ 51

def dyn (k : Nat) : Bool := k == 40 || k == 41
def dist (k : Nat) : Bool := 12 ≤ k && k ≤ 14
def binary (k : Nat) : Bool :=
  decide ((48 ≤ k ∧ k ≤ 50) ∨ k ≤ 2 ∨ k = 8 ∨ k = 12 ∨ k = 13 ∨
    (25 ≤ k ∧ k ≤ 31) ∨ dyn k ∨ (16 ≤ k ∧ k ≤ 18))

def spec (k i l t : Nat) (x y : Int) (q : Bool) : Trial :=
  (if k ≥ 48 then Extrema.step else if k ≥ 24 ∧ k < 40 then Comparison.step
   else if k ≥ 16 then Bits.step else if k ≥ 10 then Shift.step else Arithmetic.step) k i l t x y q

def dispatch (k l t : Nat) (bad q : Bool) (body sized : Trial) : Trial :=
  let bin := binary k
  if t = 0 ∨ (bin ∧ l = 0) then (2,none)
  else if t = 1 then (7,none)
  else if dist k ∧ bad ∧ ¬q then (5,none)
  else if dyn k ∧ bad then (5,none)
  else if bin ∧ l = 1 then (7,none)
  else if dist k ∧ bad then (0,none)
  else if k = 42 ∨ k = 43 then sized
  else if k = 36 then (0,some (if t = 2 then -1 else 0))
  else if t = 2 ∨ l = 2 then (if q then 0 else 4,none)
  else body

def invalid (t : Nat) (y : Int) : Bool := decide (t = 2 ∨ y < 0 ∨ y > 1023)

theorem dispatchOK (k i l t : Nat) (x y : Int) (q : Bool) (hk : accepted k)
    (canon : l = 2 → binary k) :
    dispatch k l t (invalid t y) q (spec k i 3 3 x y q) (spec k i l t x y q) =
    spec k i l t x y q := by
  unfold accepted at hk
  unfold dispatch spec
  dsimp only
  by_cases high : k ≥ 48
  · have b : binary k = true ↔ k ≠ 51 := by simp [binary,dyn];omega
    have j : dist k = false := by simp [dist];omega
    have d : dyn k = false := by simp [dyn];omega
    simp only [ite_eq_left high,Extrema.step,b,j,d,Bool.false_eq_true,false_and,ite_false]
    grind [Arithmetic.result]
  have low : ¬ k ≥ 48 := high
  by_cases cmp : k ≥ 24 ∧ k < 40
  · have b : binary k = true ↔ 25 ≤ k ∧ k ≤ 31 := by simp [binary,dyn];omega
    have j : dist k = false := by simp [dist];omega
    have d : dyn k = false := by simp [dyn];omega
    simp only [ite_eq_right low,ite_eq_left cmp,Comparison.step,b,j,d,Bool.false_eq_true,false_and,ite_false]
    grind [Comparison.flag]
  by_cases bits : k ≥ 16
  · have b : binary k = true ↔ (k = 40 ∨ k = 41) ∨ (16 ≤ k ∧ k ≤ 18) := by simp [binary,dyn];omega
    have j : dist k = false := by simp [dist];omega
    simp only [ite_eq_right low,ite_eq_right cmp,ite_eq_left bits,b,j,Bool.false_eq_true,false_and,ite_false]
    simp only [Bits.step,dyn,invalid,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
    grind [Arithmetic.result]
  by_cases sh : k ≥ 10
  · have b : binary k = true ↔ k = 12 ∨ k = 13 := by simp [binary,dyn];omega
    have j : dist k = true ↔ k ≥ 12 := by simp [dist];omega
    have d : dyn k = false := by simp [dyn];omega
    simp only [ite_eq_right low,ite_eq_right cmp,ite_eq_right bits,ite_eq_left sh,Shift.step,
      b,j,d,Bool.false_eq_true,false_and,ite_false,invalid,decide_eq_true_eq]
    grind [Arithmetic.result]
  · have b : binary k = true ↔ k ≤ 2 ∨ k = 8 := by simp [binary,dyn];omega
    have j : dist k = false := by simp [dist];omega
    have d : dyn k = false := by simp [dyn];omega
    simp only [ite_eq_right low,ite_eq_right cmp,ite_eq_right bits,ite_eq_right sh,Arithmetic.step,
      b,j,d,Bool.false_eq_true,false_and,ite_false]
    grind [Arithmetic.result]

structure Input where
  bytes : List Int
  sign : Int
def valid (x : Input) := ready x.bytes x.sign
def val (x : Input) := number x.bytes x.sign

def shortOK (y : Input) : Bool :=
  match y.bytes with
  | _::b::ys => decide (b ≤ 3) && ys.all (· == 0) && y.sign == 0
  | _ => false

def distN (y : Input) : Nat :=
  match y.bytes with
  | a::b::_ => (a+256*b).toNat
  | _ => 0

theorem bounds (y : Input) (v : valid y) :
    (shortOK y = true ↔ 0 ≤ val y ∧ val y ≤ 1023) ∧
    (shortOK y = true → distN y = (val y).toNat) := by
  rcases y with ⟨ys,t⟩
  change ready ys t at v
  have l := v.2.1
  match ys with
  | [] => simp at l
  | [_] => simp at l
  | a::b::rest =>
    have h := Bits.dynamicRange v
    simp only [shortOK,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq,val,distN,and_assoc]
    exact ⟨h,fun j => congrArg Int.toNat (Bits.dynamicValue v j).symm⟩

def badTag (t : Nat) (y : Input) := t == 2 || !shortOK y
theorem badOK (y : Input) (v : valid y) (t : Nat) :
    badTag t y = invalid t (val y) := by
  apply Bool.eq_iff_iff.mpr
  simp [badTag,invalid,←Bool.not_eq_true,(bounds y v).1]
  omega

def rowTrial (k _i l t : Nat) (_x y : Input) (q : Bool) (body : Trial) : Trial :=
  dispatch k l t (badTag t y) q body (sizeTrial k t q y.bytes y.sign)

theorem liftBody (k i l t : Nat) (x y : Input) (q : Bool) (body : Trial)
    (hk : accepted k) (v : valid y) (canon : l = 2 → binary k)
    (correct : ((dyn k ∨ dist k) → shortOK y) → body = spec k i 3 3 (val x) (val y) q) :
    rowTrial k i l t x y q body = spec k i l t (val x) (val y) q := by
  unfold rowTrial
  rw [badOK y v,← dispatchOK k i l t _ _ q hk canon]
  have sz (z : k = 42 ∨ k = 43) :
      sizeTrial k t q y.bytes y.sign = spec k i l t (val x) (val y) q := by
    rw [trialSize k i l t q (val x) y.bytes y.sign z v]
    rcases z with rfl|rfl <;> rfl
  have j : shortOK y = true ↔ 0 ≤ val y ∧ val y ≤ 1023 := (bounds y v).1
  unfold dispatch invalid
  grind
end ReplayOperand
#print axioms ReplayOperand.dispatchOK
#print axioms ReplayOperand.bounds
#print axioms ReplayOperand.badOK
#print axioms ReplayOperand.liftBody
