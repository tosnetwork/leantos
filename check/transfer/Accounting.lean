import Transfer

open Transfer
namespace LEANTOS

-- Incoming forwarding fees leave transit, but are not spendable credit.
theorem post {p : Prices A} (hp : p.Sane) {self : A} {b : Nat} {m : Inbound A}
    {o : Observed A} {r : Outcome A} (h : run p self b m o = some r)
    (rest pool arrived : Nat) :
    rest + b + (m.credit + arrived) + pool =
      rest + r.balance + heldBy r.out +
      (pool + arrived + (r.importFee + r.rentFee + r.gasFee + r.sendFee)) := by
  have hc := run_conserves hp h
  unfold Outcome.fees at hc
  omega

theorem rent_order (p : Prices A) (b due : Nat) (m : Msg A) :
    (fund p b due (.internal m)).map (fun f => (f.balance, f.rentFee, f.owed)) =
      let paid := min due (if m.bounce then b else b + m.value)
      some (b + m.value - paid, paid, due - paid) := by
  cases h : m.bounce <;> simp [fund, h] <;> omega

theorem sent (p : Prices A) (self : A) (b : Nat) (s : Send A) :
    let fee := (p.route s.dst).forward s.size
    let debit := if s.payFees then s.value + fee else s.value
    (send p self b s).2.2.1 = .sent ↔ fee ≤ debit ∧ debit ≤ b := by
  cases h : s.payFees <;> cases i : s.ignoreErrors <;> simp [send, h, i] <;> split <;> simp_all <;> omega

theorem bounce (p : Prices A) (self : A) (b credit gas : Nat) (m : Msg A) (sz : Size) :
    (sendBack p self b credit gas m sz).2.2.1 = .sent ↔
      gas ≤ credit ∧ (p.route m.src).forward sz ≤ credit - gas := by
  unfold sendBack
  simp only
  split <;> simp <;> omega

theorem path [DecidableEq A] {p : A → Prices A} (hp : ∀ a, (p a).Sane)
    {names : List A} (unique : names.Nodup) {start finish : Net A}
    (h : Net.Path p names start finish) :
    finish.total names = start.total names := h.conserves hp unique

end LEANTOS
#print axioms LEANTOS.post
#print axioms LEANTOS.rent_order
#print axioms LEANTOS.sent
#print axioms LEANTOS.bounce
#print axioms LEANTOS.path
#print axioms Transfer.Net.Path.settled
