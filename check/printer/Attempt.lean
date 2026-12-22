import Expressions
open Transfer.Printed
namespace AttemptPrint

theorem inventory : rules.map Rule.name =
    ["look","funds","share","allowed","fine","forward","first","debit","verdict","left",
     "sum","too_big","too_much","answer"] := by decide

theorem sumSafe (a b : Nat) (h : a+b < 2^128) :
    Expressions.Safe Transfer.Printed.sum [a,b] := by
  simp [Expressions.Safe, Transfer.Printed.sum, Expressions.bounded, Term.eval]
  omega

theorem sizeSafe (a c l b d n : Nat)
    (ha : a < 2^64) (hc : c < 2^64) (hl : l < 2^64) (hb : b < 2^64)
    (hd : d < 2^64) (hn : n < 2^64) :
    Expressions.Safe tooBig [a,c,l,b,d,n] := by
  simp [Expressions.Safe, tooBig, Expressions.bounded, Term.eval]
  (repeat' split) <;> omega

theorem totalSafe (l u c b v n : Nat)
    (hl : l < 2^64) (hu : u < 2^64) (hc : c < 2^64) (hb : b < 2^64)
    (hv : v < 2^64) (hn : n < 2^64) :
    Expressions.Safe tooMuch [l,u,c,b,v,n] := by
  simp [Expressions.Safe, tooMuch, Expressions.bounded, Term.eval]
  (repeat' split) <;> omega

theorem answerSafe (c i : Nat) (hc : c < 2^128) (hi : i ≤ 1) :
    Expressions.Safe answer [c,i] := by
  simp [Expressions.Safe, answer, Expressions.bounded, Term.eval]
  (repeat' split) <;> omega

theorem sumOverflow (a b : Nat) (h : 2^128 ≤ a+b) :
    ¬ Expressions.Safe Transfer.Printed.sum [a,b] := by
  simp [Expressions.Safe, Transfer.Printed.sum, Expressions.bounded, Term.eval]
  omega

theorem ignored (w : Transfer.Why) :
    answer.apply [w.code,1] = 1 := by cases w <;> rfl

theorem reported (w : Transfer.Why) :
    answer.apply [w.code,0] = w.code := by cases w <;> rfl

end AttemptPrint
#print axioms AttemptPrint.inventory
#print axioms AttemptPrint.sumSafe
#print axioms AttemptPrint.sizeSafe
#print axioms AttemptPrint.totalSafe
#print axioms AttemptPrint.answerSafe
#print axioms AttemptPrint.sumOverflow
#print axioms AttemptPrint.ignored
#print axioms AttemptPrint.reported
