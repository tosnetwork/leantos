import Transfer.Rules

open Transfer

namespace FeeCheck

theorem ceiling (x q : Nat) :
    q = shiftUp x ↔ x ≤ q * 65536 ∧ q * 65536 < x + 65536 := by
  unfold shiftUp
  omega

theorem alternate (x : Nat) :
    (if x = 0 then 0 else (x - 1) / 65536 + 1) = shiftUp x := by
  unfold shiftUp
  split <;> omega

theorem first (p : MsgPrices) (fee q : Nat) :
    q = p.first fee ↔ q * 65536 ≤ fee * p.firstFrac ∧
      fee * p.firstFrac < (q + 1) * 65536 := by
  unfold MsgPrices.first
  omega

theorem split_fee (p : MsgPrices) (fee : Nat) (h : p.firstFrac < 65536) :
    p.first fee + (fee - p.first fee) = fee := by
  have bound := Nat.mul_le_mul_left fee (Nat.le_of_lt h)
  unfold MsgPrices.first
  omega

theorem forward (p : MsgPrices) (s : Size) (q : Nat) :
    p.lump + q = p.forward s ↔ p.bit * s.bits + p.cell * s.cells ≤ q * 65536 ∧
    q * 65536 < p.bit * s.bits + p.cell * s.cells + 65536 := by
  rw [MsgPrices.forward, Nat.add_left_cancel_iff, ceiling]

theorem gas (p : GasPrices) (used : Nat) :
    p.fee used = p.flatPrice + shiftUp (p.price * (used - p.flatLimit)) := by
  unfold GasPrices.fee
  split
  · rename_i h
    simp [Nat.sub_eq_zero_of_le h, shiftUp]
  · rfl

theorem rent (p : RentPrices) (s : Size) (t owed q : Nat) :
    q + owed = p.due s t owed ↔ (p.bit * s.bits + p.cell * s.cells) * t ≤ q * 65536 ∧
    q * 65536 < (p.bit * s.bits + p.cell * s.cells) * t + 65536 := by
  rw [RentPrices.due, Nat.add_right_cancel_iff, ceiling]

theorem overflow (amount : Nat) :
    min amount (2^64) = 2^64 ↔ 2^64 ≤ amount := by omega

end FeeCheck

#print axioms FeeCheck.ceiling
#print axioms FeeCheck.alternate
#print axioms FeeCheck.first
#print axioms FeeCheck.split_fee
#print axioms FeeCheck.forward
#print axioms FeeCheck.gas
#print axioms FeeCheck.rent
#print axioms FeeCheck.overflow
