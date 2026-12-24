namespace VMMap
open Machine

theorem creditLimit (op prior cap : Nat) :
    common_creditLimit op prior cap = Credit.limit op prior cap := by
  unfold common_creditLimit Credit.limit
  grind

theorem creditPay (used prior proposed : Nat) :
    common_creditPay used prior proposed = Credit.pay used prior proposed := by
  unfold common_creditPay Credit.pay
  grind

theorem creditLeft (op credit : Nat) :
    common_creditLeft op credit = Credit.left op credit := by
  unfold common_creditLeft Credit.left
  grind

theorem creditSnapshot (op saved : Nat) :
    common_creditSnapshot op saved = Credit.snapshot op saved := by
  unfold common_creditSnapshot Credit.snapshot
  grind

end VMMap

#print axioms VMMap.creditLimit
#print axioms VMMap.creditPay
#print axioms VMMap.creditLeft
#print axioms VMMap.creditSnapshot
