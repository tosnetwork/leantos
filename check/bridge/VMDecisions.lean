namespace VMMap

open Machine

theorem decode (a : Bool) (s v n b : Nat) :
    (common_charge a s v n, common_gate a s v n b) =
    ((Machine.decode a s v n b).1, if (Machine.decode a s v n b).2 then 1 else 0) := by
  simp only [common_charge, common_gate, Machine.decode]
  grind

theorem finish (op : Op) (xs : List Value) (g : Nat) :
    let f := match body op xs with | .ok _ => 0 | .error e => e
    (common_status g f, common_used g f) =
      ((Machine.finish op xs g).code, (Machine.finish op xs g).gas) := by
  cases xs with
  | nil => simp [Machine.finish, body, common_status, common_used]; grind
  | cons a xs =>
    cases xs with
    | nil => simp [Machine.finish, body, common_status, common_used]; grind
    | cons b xs =>
      cases a <;> cases b <;> simp [Machine.finish, body, common_status, common_used] <;> grind

theorem calculate (op x y : Nat) (ops : op = 160 ∨ op = 168) (xs : List Value) :
    body (if op = 160 then .add else .mul) (.num y :: .num x :: xs) =
      .ok (.num (common_calc op x y) :: xs) := by
  rcases ops with rfl | rfl <;> rfl

-- k and i are the class and low nibble of the accepted one-byte encoding.
theorem shape (op n : Nat) (small : op < 64) (valid : op ≠ 16 ∧ op ≠ 17) :
    let k := if op = 0 then 0 else 1 + op / 16
    (common_fault k (op % 16) n, common_width k n) =
      (if n < need (shuffle op) then 2 else 0, width (shuffle op) n) := by
  simp only [common_fault, common_width, shuffle]
  grind [need, width]

theorem slot (op j : Nat) (small : op < 64) :
    let k := if op = 0 then 0 else 1 + op / 16
    common_slot k (op % 16) j = Machine.slot (shuffle op) j := by
  by_cases h : op = 0
  · subst op; rfl
  simp only [common_slot, common_swapSlot, shuffle, h, ite_false]
  by_cases x : op < 16
  · simp [x, Nat.div_eq_of_lt x, Nat.mod_eq_of_lt x, Machine.slot]
  by_cases y : op < 32
  · simp [x, y, show op / 16 = 1 by omega, show op % 16 = op-16 by omega, Machine.slot]
  by_cases z : op < 48
  · simp [x, y, z, show op / 16 = 2 by omega, show op % 16 = op-32 by omega, Machine.slot]
  simp [x, y, z, show op / 16 = 3 by omega, show op % 16 = op-48 by omega, Machine.slot]

theorem exchange (a b j : Nat) :
    common_swapSlot a b j = Machine.slot (.exchange a b) j := rfl

theorem meter (c g f : Nat) (v : Option Int) :
    (common_code c g f, common_spend c g f) =
      ((Literal.run c g (f,v)).1, (Literal.run c g (f,v)).2.1) := by
  simp only [common_code, common_spend, Literal.run]
  grind

theorem operand (x : Nat) : common_operand x = Dynamic.operand x := by
  simp only [common_operand, Dynamic.operand, show (2:Nat)^30 = 1073741824 by decide]
  grind

theorem room (op n x y : Nat) (active : op ≠ 104)
    (hx : x < 1073741824) (hy : op = 99 ∨ op = 100 → y < 1073741824) :
    let extra := if op = 99 ∨ op = 100 then y else if op ≤ 98 ∨ op = 103 then 1 else 0
    common_enough n x extra = Dynamic.fault op n x y 0 := by
  simp only [common_enough, Dynamic.fault, Dynamic.need, Dynamic.operand,
    show (2:Nat)^30 = 1073741824 by decide]
  grind

theorem tupleMeter (c e g f : Nat) (xs : List Nat) (ok : f ≠ 0 → e = 0) :
    let cost := common_tupleCost c e g f
    (if g < cost then 14 else f, cost) =
      ((Tuples.meter c g (f,e,xs)).1, (Tuples.meter c g (f,e,xs)).2.1) := by
  simp only [common_tupleCost, Tuples.meter]
  grind

theorem tupleWidth (xs : List Nat) (i v : Nat) :
    common_tupleWidth xs.length i (v == Tuples.nil) = (Tuples.update xs i v).length := by
  rw [Tuples.updateLength]
  simp only [common_tupleWidth, beq_iff_eq]
  grind

theorem padding (short : Bool) (x : Nat) (h : x < if short then 16 else 256) :
    common_padding short x =
      if (if short then Literal.tiny x else Literal.signed x 128) < 0 then 255 else 0 := by
  cases short <;> simp [common_padding, Literal.tiny, Literal.signed] at * <;> grind


-- A complete long literal supplies n further bytes after the length byte.
theorem longFault (x t : Nat) (size : t < 256 ^ (x / 8 + 2)) :
    let scale := 256 ^ (x / 8 + 2)
    common_longFault x =
      if x ≥ 248 then 6 else
        (Literal.push (Literal.signed (x % 8 * scale + t) (4 * scale))).1 := by
  by_cases bad : x ≥ 248
  · simp [bad, common_longFault]; grind
  by_cases small : x < 240
  · have bound := Nat.pow_le_pow_right (n := 256) (by decide)
        (show x/8 + 2 ≤ 31 by omega)
    have hi := Nat.mul_le_mul_right (256 ^ (x / 8 + 2)) (show x % 8 ≤ 7 by omega)
    have fits := Literal.signedRange (x%8 * 256^(x/8+2)+t) (4*256^(x/8+2)) (by omega)
    simp only [common_longFault, show x < 241 by omega, ite_true, bad, ite_false]
    exact (Literal.fits _ |>.mpr (by omega)).symm
  · have h : x / 8 + 2 = 32 := by omega
    simp only [h, common_longFault, Literal.push, Literal.signed, bad, ite_false] at size ⊢
    repeat' first | omega | split

theorem limb (x y z c : Nat) :
    (common_limb x y z c : Int) =
      Arithmetic.eval 0 0 (Arithmetic.eval 8 0 x y) z + c := by
  simp [Arithmetic.eval, common_limb]

theorem arithmeticFault (q : Bool) (v : Option Int) :
    let good := match v with
      | none => false
      | some x => decide (-(2^256) ≤ x ∧ x < 2^256)
    common_arithmeticFault q good = (Arithmetic.result q v).1 := by
  cases v <;> cases q <;> simp [common_arithmeticFault,Arithmetic.result,Literal.push]
  grind

def order (x y : Int) := (Comparison.sign x y + 1).toNat

theorem refine (x y a b base : Nat) (ha : a < base) (hb : b < base) :
    common_refine (order a b) x y = order (x * base + a) (y * base + b) := by
  have ordered (p q : Nat) (h : p < q) : p * base + base ≤ q * base := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right base h
  simp only [common_refine,order,Comparison.sign]
  rcases Nat.lt_trichotomy x y with h|h|h
  · have := ordered x y h; simp [h]; omega
  · subst y; simp
  · have := ordered y x h; simp [h, show ¬x < y by omega]; omega

theorem predicate (k : Nat) (x y : Int) (lo : 1 ≤ k) (hi : k ≤ 6) :
    (if common_predicate k (order x y) then (-1:Int) else 0) =
      Comparison.eval (24+k) 0 x y := by
  have cases : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [common_predicate,order,Comparison.sign,Comparison.eval,Comparison.flag] <;> grind

theorem sizeFault (op tag : Nat) (q : Bool) (y : Int)
    (h : op = 42 ∨ op = 43) (ht : tag = 2 ∨ tag = 3) :
    common_sizeFault q (decide (tag = 2 ∨ (op = 43 ∧ y < 0))) =
      (Bits.step op 0 0 tag 0 y q).1 := by
  rcases h with rfl|rfl <;> rcases ht with rfl|rfl <;>
    simp [common_sizeFault,Bits.step] <;> grind

theorem distanceFault (q : Bool) (op tag : Nat) (x y : Int)
    (h : op = 12 ∨ op = 13 ∨ op = 14) (ht : tag = 2 ∨ tag = 3) :
    common_distanceFault q (decide (tag = 2 ∨ y < 0 ∨ y > 1023)) = 5 ↔
      (Shift.step op 0 3 tag x y q).1 = 5 := by
  rcases h with rfl|rfl|rfl <;> rcases ht with rfl|rfl <;> cases q <;>
    simp [common_distanceFault,Shift.step,Arithmetic.result,Literal.push] <;> grind

theorem takeLeft (high : Bool) (x y : Int) :
    (if common_takeLeft high (order x y) then x else y) =
      if high then max x y else min x y := by
  cases high <;> simp [common_takeLeft, order, Comparison.sign, Int.max_def, Int.min_def] <;> grind

theorem edge (proper : Bool) (x y : List Nat) :
    common_sliceEdge proper x.length y.length (x == y.take x.length) =
      Slices.edge proper x y := by
  have limit : x = y.take x.length → x.length ≤ y.length :=
    fun h => (List.prefix_iff_eq_take.mpr h).length_le
  apply Bool.eq_iff_iff.mpr
  simp [common_sliceEdge,Slices.edge,List.isPrefixOf_iff_prefix,List.prefix_iff_eq_take]
  grind

theorem emptySlice (op refs : Nat) (x y : List Nat) (small : op ≤ 2) :
    Slices.flag (common_sliceEmpty op y.length refs) = Slices.eval op refs x y := by
  have cases : op=0 ∨ op=1 ∨ op=2 := by omega
  rcases cases with rfl|rfl|rfl <;> cases y <;> simp [common_sliceEmpty,Slices.eval, Slices.flag]

theorem capacity (b r x y : Nat) :
    common_sliceCapacity b r x y = true ↔ (Capacity.check false b r x y).1 = 0 := by
  simp only [common_sliceCapacity,Capacity.check]
  grind

theorem sliceFault (b r x y : Nat) (q : Bool) :
    common_sliceFault q (common_sliceCapacity b r x y) = (Capacity.check q b r x y).1 := by
  simp only [common_sliceFault,common_sliceCapacity,Capacity.check]
  grind

theorem window (m n x y : Nat) (mode : m ≤ 4) (h : x ≤ n) :
    let s := Windows.cut m ⟨0,n⟩ x y
    (common_windowStart m n x, common_windowEnd m n x y) = (s.start,s.stop) := by
  have cases : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;>
    simp [common_windowStart,common_windowEnd,Windows.cut,Windows.Span.stop] <;> omega

theorem windowFits (k n r x y z w : Nat) :
    let b : Windows.Span := ⟨0,n⟩
    let s : Windows.Span := ⟨0,r⟩
    let out := Windows.applyCut k b s x y z w
    if common_windowFits n x z && common_windowFits r y w then out.1 = 0
    else out = if k = 0x37 then (0,Windows.frame b s ++ [0]) else (9,[]) := by
  simp only [common_windowFits,Windows.applyCut]
  grind

theorem magnitude (m k : Nat) :
    (if m = 0 then 0 else m.log2 + 1) ≤ k ↔ m < 2^k := by
  by_cases h : m = 0
  · simp [h, Nat.pow_pos]
  · rw [← Nat.log2_lt h, ite_eq_right h]
    omega

theorem widthRange (s : Bool) (x : Int) (limit : Nat) :
    ((s = true ∨ 0 ≤ x) ∧ Bits.width s x ≤ limit) ↔ Bits.fits s limit x := by
  let m := if x < 0 then (-x-1).toNat else x.toNat
  have mag (k : Nat) := magnitude m k
  have positive (k : Nat) : (0:Int) < 2^k := Int.pow_pos (by decide)
  cases s
  · have h := mag limit
    simp only [Bits.width,Bits.fits, Bool.false_eq_true, false_or, false_and, ite_false, Nat.add_zero]
    unfold m at h
    rw [h]
    have hh : (↑((2:Nat)^limit) : Int) = 2^limit := by simp
    split <;> omega
  · by_cases zero : x = 0
    · have := positive limit
      simp [Bits.width,Bits.fits,zero]; omega
    cases limit with
    | zero => simp [Bits.width,Bits.fits,zero]; omega
    | succ k =>
      have h := mag k
      simp only [Bits.width,Bits.fits, zero, ne_eq, not_false_eq_true,
        true_and, true_or, ite_true, Nat.add_le_add_iff_right, Int.pow_succ]
      unfold m at h
      rw [h]
      have hh : (↑((2:Nat)^k) : Int) = 2^k := by simp
      split <;> omega

theorem fitsWidth (s : Bool) (x : Int) (limit : Nat) :
    common_fitsWidth s (decide (x < 0)) (Bits.width s x) limit = true ↔ Bits.fits s limit x := by
  rw [← widthRange]
  simp only [common_fitsWidth]
  grind

theorem shifted (x : Int) (w n : Nat) :
    Bits.fits true (w+n) (x*2^n) ↔ Bits.fits true w x := by
  have pos : 0 < (2:Int)^n := Int.pow_pos (by decide)
  simp only [Bits.fits,ite_true, Int.pow_add, ← Int.neg_mul, ← Int.mul_assoc]
  rw [Int.mul_le_mul_iff_of_pos_right pos, ← Int.not_le, Int.mul_le_mul_iff_of_pos_right pos,
    Int.not_le]

theorem shiftFits (x : Int) (n : Nat) :
    common_shiftFits (Bits.width true x) n = true ↔
      (x ≠ 0 ∨ n < 260) ∧ Bits.fits true 257 (Shift.value 12 n x) := by
  simp only [Shift.value, show ¬ (12 = 11 ∨ (12:Nat) = 13) by decide, ite_false]
  by_cases zero : x = 0
  · simp [zero, common_shiftFits,Bits.width, ← widthRange]
  have pos : Bits.width true x ≠ 0 := by
    intro z
    exact zero ((Bits.signedZero x).mp ((widthRange true x 0).mp ⟨Or.inl rfl, by omega⟩))
  by_cases small : n ≤ 257
  · have fits := shifted x (257-n) n
    rw [Nat.sub_add_cancel small] at fits
    rw [fits, ← widthRange]
    simp [common_shiftFits,zero,pos]
    omega
  · have impossible : ¬Bits.fits true 257 (x*2^n) := by
      intro h
      have hh := (widthRange true (x*2^n) 257).mpr h
      have longer := (widthRange true (x*2^n) (0+n)).mp ⟨hh.1,by omega⟩
      exact zero ((Bits.signedZero x).mp ((shifted x 0 n).mp longer))
    simp [common_shiftFits,pos,impossible]; omega

end VMMap
#print axioms VMMap.decode
#print axioms VMMap.finish
#print axioms VMMap.calculate
#print axioms VMMap.shape
#print axioms VMMap.slot
#print axioms VMMap.exchange
#print axioms VMMap.meter
#print axioms VMMap.operand
#print axioms VMMap.room
#print axioms VMMap.tupleMeter
#print axioms VMMap.tupleWidth
#print axioms VMMap.padding
#print axioms VMMap.longFault
#print axioms VMMap.limb
#print axioms VMMap.arithmeticFault
#print axioms VMMap.refine
#print axioms VMMap.predicate
#print axioms VMMap.fitsWidth
#print axioms VMMap.sizeFault
#print axioms VMMap.shiftFits
#print axioms VMMap.distanceFault
#print axioms VMMap.takeLeft
#print axioms VMMap.edge
#print axioms VMMap.emptySlice
#print axioms VMMap.capacity
#print axioms VMMap.sliceFault
#print axioms VMMap.window
#print axioms VMMap.windowFits
#print axioms VMMap.magnitude
#print axioms VMMap.widthRange
#print axioms VMMap.shifted
