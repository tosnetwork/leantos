import IntegerStack

namespace Machine.IntegerReopen
open IntegerStack IntegerDispatch IntegerPriority RefFlow

-- Keep one copy for the final CTOS. Each additional pass opens and
-- drops a slice of the very same ordinary cell.
def trace (key : Nat) : Nat → List RefFlow.Op
  | 0 => [.pay 18,.load key]
  | n+1 => [.pay 18,.pay 18,.load key,.pay 18] ++ trace key n

def charges (cache : Cache) (key n k : Nat) (extra : Bool) :=
  [18,18] ++ (if rev k then [18] else []) ++ [18,26] ++
  (if quiet k then [18] else []) ++ (if extra then [18] else []) ++
  [18,500] ++ schedule cache (trace key n) ++ [34,26]

def execute (first : Bool) (cache : Cache) (key n k op g w : Nat) (x : Int) (a : Addition) :=
  if (admission w a).1 = 0 then
    report g (charges cache key n k a.isSome) (reload first k op w (refsOf a) x (bitsOf a))
  else report g (throughAppend k) (8,[0])

variable (cache : Cache) (key n k : Nat) (extra : Bool)

theorem openings :
    (schedule cache (trace key n)).sum = 18 + tariff cache key + 79*n := by
  induction n generalizing cache with
  | zero => simp [trace,schedule]
  | succ n ih =>
    have hw : tariff (touch cache key) key = 25 := by simp [tariff,touched]
    simp [trace,schedule,ih,hw]
    omega

theorem total :
    (charges cache key n k extra ++ [5]).sum + 100 =
      sequenceGas k extra + tariff cache key + 79*n := by
  simp [charges,openings,sequenceGas]
  cases rev k <;> cases quiet k <;> cases extra <;> simp <;> omega

theorem cold (h : key ∉ cache) :
    charges cache key 0 k extra = sequenceCosts k extra := by
  simp [charges,trace,schedule,tariff,h,sequenceCosts]

theorem compatible (first : Bool) (op g w : Nat) (x : Int) (a : Addition) (h : key ∉ cache) :
    execute first cache key 0 k op g w x a = executeSequence first k op g w x a := by
  simp [execute,executeSequence,cold cache key k a.isSome h]

#print axioms openings
#print axioms total
#print axioms cold
#print axioms compatible

theorem unchangedOnOverflow (first : Bool) (op g w : Nat) (x : Int) (a : Addition)
    (h : (admission w a).1 ≠ 0) :
    execute first cache key n k op g w x a = executeSequence first k op g w x a := by
  simp [execute,executeSequence,h]

theorem paid (first : Bool) (op g w : Nat) (x : Int) (a : Addition)
    (hk : k < 8) (hop : op < 8) (parity : op%2 = k%2)
    (limitW : w ≤ 257-k%2) (fit : Bits.fits (signed k) w x)
    (space : w + (bitsOf a).length ≤ 1023 ∧ refsOf a ≤ 4) :
    (execute first cache key n k op g w x a).1 = 0 ↔
      sequenceGas k a.isSome + tariff cache key + 79*n ≤ g+100 := by
  have ha := (admitted w a (by omega)).mpr space
  have hs := (storeLoad first k op 0 w (refsOf a) x (bitsOf a)
    hk hop parity limitW fit (by omega)).2
  simp only [execute,ha,ite_true,reload,hs,report]
  let costs := charges cache key n k a.isSome ++ [5]
  have he : costs.sum + 100 = _ := total cache key n k a.isSome
  by_cases h : 0 + costs.sum ≤ g
  · have hp := Builder.spendCovered g 0 costs h
    rw [hp,ite_eq_right (by omega)]
    simp only [true_iff]
    omega
  · have ho := spendOver g 0 costs (by omega)
    rw [ite_eq_left ho]
    simp only [reduceCtorEq,false_iff]
    omega

#guard charges [] 9 1 0 false = [18,18,18,26,18,500,18,18,100,18,18,25,34,26]
#guard (execute true [] 9 1 0 0 859 0 0 none) = (14,860,[860])
#guard (execute false [9] 9 1 0 0 785 0 0 none).1 = 0
#guard (execute false [8] 9 1 0 0 785 0 0 none) = (14,795,[795])
#guard (execute true [] 9 2 0 0 939 0 0 none).1 = 0
#print axioms unchangedOnOverflow
#print axioms paid
end Machine.IntegerReopen
