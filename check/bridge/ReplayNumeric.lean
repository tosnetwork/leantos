namespace ReplayNumeric
open ReplayInteger (bitWidth bitWidthExact)
open Machine Machine.Comparison ReplayWidth ReplayOperand

def wide (x : Input) := Bits.wide x.bytes x.sign

def scalar (k i : Nat) (x y : Input) (q : Bool) : Trial :=
  let out := Arithmetic.digits k i (wide x) (wide y)
  let tail := out.drop 32
  if tail.all (· == 0) || tail.all (· == 255) then (0,some (Arithmetic.readSigned out))
  else (if q then 0 else 4,none)

theorem scalarOK (k i : Nat) (x y : Input) (q : Bool)
    (u : valid x) (v : valid y) (hk : k ≤ 8) (hi : i < 256) :
    scalar k i x y q = Arithmetic.step k i 3 3 (val x) (val y) q := by
  have p := Arithmetic.observed (Bits.wideReady u) (Bits.wideReady v)
    (available u) (available v) k i hk hi q
  unfold scalar val wide
  rw [←p]
  simp only [Bool.or_eq_true,List.all_eq_true,beq_iff_eq]
  split <;> split <;> first | rfl | grind [Arithmetic.uniform]

def compared (k i : Nat) (x y : Input) : Trial :=
  (0,some (compareCode k i x.bytes y.bytes x.sign y.sign))

theorem compareOK (k i : Nat) (x y : Input) (q : Bool)
    (u : valid x) (v : valid y) (lo : 24 ≤ k) (hk : k ≤ 35) (hi : i < 256) :
    compared k i x y = Comparison.step k i 3 3 (val x) (val y) q :=
  (Comparison.observed u v k i hi lo hk q).symm

def pair (x y : Input) :=
  if Extrema.first false (order x.bytes y.bytes x.sign y.sign)
  then (val x,val y) else (val y,val x)

def extreme (k : Nat) (x y : Input) (q : Bool) : Trial :=
  if k = 51 then
    let z := Extrema.absolute y.bytes y.sign
    if z[32]? = some 0 then (0,some (Arithmetic.readSigned z)) else (if q then 0 else 4,none)
  else (0,some (if k = 49 then (pair x y).2 else (pair x y).1))

theorem extremeOK (k i : Nat) (x y : Input) (q : Bool) (u : valid x) (v : valid y) :
    extreme k x y q = Extrema.step k i 3 3 (val x) (val y) q := by
  by_cases h : k = 51
  · have a := available v
    simp [h,extreme,Extrema.absoluteFlag v,Extrema.absoluteRead v,
      Extrema.step,Arithmetic.result,Literal.push,val]
    cases q <;> simp <;> grind
  · have p : Extrema.pair 3 3 (val x) (val y) q =
        ((0,some (pair x y).1),(0,some (pair x y).2)) := Extrema.orderedOutput u v q
    have l := congrArg Prod.fst p
    have r := congrArg Prod.snd p
    by_cases j : k = 49
    · subst k;exact r.symm
    · simpa [extreme,h,j,Extrema.step,Extrema.pair] using l.symm

def logic (k : Nat) (x y : Input) := Bits.logicWide k (Bits.word x.bytes x.sign) (Bits.word y.bytes y.sign)

theorem logicBit (k i : Nat) (x y : Input) (u : valid x) (v : valid y) (b : i < 520) :
    (Bits.byteOp k (Bits.digit (wide x) (i/8)) (Bits.digit (wide y) (i/8))).testBit (i%8) =
      (logic k x y)[i] := Bits.byteOpBit u v k i b

def limit (k i : Nat) (x y : Input) (q : Bool) : Trial :=
  let sg := k == 20 || k == 40
  let n := if dyn k then distN y else i+1
  let z := if dyn k then x else y
  if (sg ∨ z.sign = 0) ∧ bitWidth z.bytes z.sign sg ≤ n then (0,some (val z))
  else (if q then 0 else 4,none)

theorem limitOK (k i : Nat) (x y : Input) (q : Bool)
    (u : valid x) (v : valid y) (hk : k = 20 ∨ k = 21 ∨ k = 40 ∨ k = 41)
    (b : dyn k → shortOK y) :
    limit k i x y q = Bits.step k i 3 3 (val x) (val y) q := by
  have a (z : Input) (p : valid z) (sg : Bool) (n : Nat) :
      ((sg = true ∨ z.sign = 0) ∧ bitWidth z.bytes z.sign sg ≤ n) ↔ Bits.fits sg n (val z) := by
    rw [bitWidthExact _ _ _ p,← Bits.sizeValue p]
    exact Bits.acceptance p sg n
  rcases hk with rfl|rfl|rfl|rfl
  · simp only [limit,dyn,Bits.step]; change
      (if _ then _ else _) = _; simp [Arithmetic.result] <;> grind [a y v]
  · simp only [limit,dyn,Bits.step]; simp [Arithmetic.result] <;> grind [a y v]
  · have h := (bounds y v).1.mp (b rfl)
    have e := (bounds y v).2 (b rfl)
    simp [limit,dyn,Bits.step,Arithmetic.result,e] <;> grind [a x u]
  · have h := (bounds y v).1.mp (b rfl)
    have e := (bounds y v).2 (b rfl)
    simp [limit,dyn,Bits.step,Arithmetic.result,e] <;> grind [a x u]

def one : Input := ⟨small 1,pad 1⟩
theorem oneValid : valid one := readySmall 1 (by decide)
theorem oneVal : val one = 1 := by
  unfold val one
  rw [smallValue]
  rfl

def move (right : Bool) (z : Input) (n : Nat) (q : Bool) : Trial :=
  let w := bitWidth z.bytes z.sign true
  let a := Bits.word z.bytes z.sign
  if right then (0,some (a.sshiftRight n).toInt)
  else if (if w = 0 then n < 260 else w+n ≤ 257) then (0,some (a <<< n).toInt)
  else (if q then 0 else 4,none)

theorem moveBit (right : Bool) (z : Input) (n i : Nat) (v : valid z) (b : i < 520) :
    (if right then Shift.sourceBit z.bytes z.sign (i+n)
      else if i < n then false else Shift.sourceBit z.bytes z.sign (i-n)) =
    (if right then (Bits.word z.bytes z.sign).sshiftRight n else Bits.word z.bytes z.sign <<< n)[i] := by
  cases right
  · exact Shift.leftBit v i n b
  · exact Shift.rightBit v i n b

theorem moveOK (right : Bool) (z : Input) (n : Nat) (q : Bool) (v : valid z) :
    move right z n q =
      (if right then Arithmetic.result q (some (val z / 2^n))
       else if val z = 0 ∧ n ≥ 260 then Arithmetic.result q none
       else Arithmetic.result q (some (val z * 2^n))) := by
  cases right
  · have h := Shift.shiftGuard v n
    unfold move
    rw [bitWidthExact _ _ _ v,←Bits.sizeValue v]
    have test : Shift.allowed z.bytes z.sign n ↔
        (if Bits.size true z.bytes z.sign = 0 then n < 260 else Bits.size true z.bytes z.sign + n ≤ 257) :=
      Iff.rfl
    by_cases ok : Shift.allowed z.bytes z.sign n
    · simp only [Bool.false_eq_true,ite_false,ite_eq_left (test.mp ok),Shift.leftRead v n ok]
      have a := h.mp ok
      simp [val,Arithmetic.result,Literal.push]
      grind
    · simp only [Bool.false_eq_true,ite_false,ite_eq_right (mt test.mpr ok)]
      have a := mt h.mpr ok
      unfold val
      cases q <;> simp [Arithmetic.result,Literal.push] <;> grind
  · have a := Shift.rightRange v n
    simp [move,Shift.rightRead v,val,Arithmetic.result,Literal.push] <;> grind

def shift (k i : Nat) (x y : Input) (q : Bool) :=
  let n := if dist k then distN y else i+1
  let z := if k = 14 then one else if dist k then x else y
  move (k == 11 || k == 13) z n q

theorem shiftOK (k i : Nat) (x y : Input) (q : Bool) (u : valid x) (v : valid y)
    (hk : 10 ≤ k ∧ k ≤ 14) (hi : i < 256) (b : dist k → shortOK y) :
    shift k i x y q = Shift.step k i 3 3 (val x) (val y) q := by
  rcases (show k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with rfl|rfl|rfl|rfl|rfl
  · simp [shift,dist,moveOK _ y _ _ v,Shift.step,Shift.value,show ¬ i+1 ≥ 260 by omega]
  · simp [shift,dist,moveOK _ y _ _ v,Shift.step,Shift.value]
  · have h := (bounds y v).1.mp (b rfl)
    simp [shift,dist,moveOK _ x _ _ u,Shift.step,Shift.value,(bounds y v).2 (b rfl),
      show ¬val y < 0 by omega,show ¬1023 < val y by omega]
  · have h := (bounds y v).1.mp (b rfl)
    simp [shift,dist,moveOK _ x _ _ u,Shift.step,Shift.value,(bounds y v).2 (b rfl),
      show ¬val y < 0 by omega,show ¬1023 < val y by omega]
  · have h := (bounds y v).1.mp (b rfl)
    simp [shift,dist,moveOK _ one _ _ oneValid,Shift.step,Shift.value,(bounds y v).2 (b rfl),
      oneVal,show ¬val y < 0 by omega,show ¬1023 < val y by omega]

def body (k i : Nat) (x y : Input) (q : Bool) : Trial :=
  if k ≥ 48 then extreme k x y q
  else if 10 ≤ k ∧ k ≤ 14 then shift k i x y q
  else if 16 ≤ k ∧ k ≤ 19 then (0,some (logic k x y).toInt)
  else if k = 20 ∨ k = 21 ∨ dyn k then limit k i x y q
  else if k = 42 ∨ k = 43 then sizeTrial k 3 q y.bytes y.sign
  else if k = 36 then (0,some 0)
  else if k = 37 then (0,some (val y))
  else if k ≥ 24 then compared k i x y
  else scalar k i x y q

theorem bodyOK (k i : Nat) (x y : Input) (q : Bool) (u : valid x) (v : valid y)
    (hk : accepted k) (hi : i < 256) (b : (dyn k ∨ dist k) → shortOK y) :
    body k i x y q = spec k i 3 3 (val x) (val y) q := by
  unfold accepted at hk
  unfold body spec
  split
  · exact extremeOK k i x y q u v
  split
  · rename_i sh
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    exact shiftOK k i x y q u v sh hi (fun h => b (.inr h))
  split
  · rename_i lg
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    simp [logic,Bits.step,Bits.logicRead u v k lg.1 lg.2,val,show k ≠ 40 by omega,
      show k ≠ 41 by omega,show ¬42 ≤ k by omega,lg.2]
  split
  · rename_i lim
    simp [dyn] at lim
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    exact limitOK k i x y q u v lim (fun h => b (.inl h))
  split
  · rename_i sz
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    exact trialSize k i 3 3 q (val x) y.bytes y.sign sz v
  split
  · subst k; rfl
  split
  · subst k; rfl
  all_goals
    have j : ¬(k = 20 ∨ k = 21 ∨ dyn k) := by assumption
    simp [dyn] at j
    split
    · rw [ite_eq_left (by omega)]
      exact compareOK k i x y q u v (by omega) (by omega) hi
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      exact scalarOK k i x y q u v (by omega) hi

def trial (k i l t : Nat) (x y : Input) (q : Bool) :=
  rowTrial k i l t x y q (body k i x y q)

theorem trialOK (k i l t : Nat) (x y : Input) (q : Bool) (u : valid x) (v : valid y)
    (hk : accepted k) (hi : i < 256) (canon : l = 2 → binary k) :
    trial k i l t x y q = spec k i l t (val x) (val y) q :=
  liftBody k i l t x y q _ hk v canon (bodyOK k i x y q u v hk hi)
end ReplayNumeric
#print axioms ReplayNumeric.scalarOK
#print axioms ReplayNumeric.compareOK
#print axioms ReplayNumeric.extremeOK
#print axioms ReplayNumeric.logicBit
#print axioms ReplayNumeric.limitOK
#print axioms ReplayNumeric.oneValid
#print axioms ReplayNumeric.oneVal
#print axioms ReplayNumeric.moveBit
#print axioms ReplayNumeric.moveOK
#print axioms ReplayNumeric.shiftOK
#print axioms ReplayNumeric.bodyOK
#print axioms ReplayNumeric.trialOK
