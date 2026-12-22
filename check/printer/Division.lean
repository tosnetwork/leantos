import Transfer.Printed

/- Compose the two Rust harness conclusions at the mathematical interface.
   The actual quotient function is abstract. No division law is assumed for
   funds outside the inputs of affordable_is_the_whole_share. -/
namespace Division
open Transfer Transfer.Printed

def ShareCheck (divide : Nat → Nat → Nat) : Prop :=
  ∀ q e r : Nat, e < 2^30 → r < e → q < 2^13 →
    let f := q * e + r
    let got := divide f e
    got < 2^13 ∧ got * e ≤ f ∧ f - got * e < e

/-- Actual calls to affordable are covered by the quotient/remainder generator.
    All the generator's arithmetic fits in u64, even at its upper edge. -/
theorem generator (f e l : Nat) (he : e < 2^30) (hl : l ≤ 2^13) (short : f < l * e) :
    0 < e ∧ f / e < 2^13 ∧ f % e < e ∧ f / e * e + f % e = f ∧ f < 2^43 := by
  have pos : 0 < e := by
    apply Classical.byContradiction
    intro hz
    have : e = 0 := by omega
    simp [this] at short
  have lt : f / e < l := (Nat.div_lt_iff_lt_mul pos).mpr short
  have bound := Nat.mul_le_mul_right e hl
  exact ⟨pos, by omega, Nat.mod_lt _ pos, Nat.div_add_mod' f e, by omega⟩

/-- Products for either the generated or the returned share, and the sum
    with any permitted remainder, cannot wrap in the harness. -/
theorem words (q e r : Nat) (he : e < 2^30) (hr : r < e) (hq : q < 2^13) :
    q * e ≤ q * e + r ∧ q * e + r < 2^43 ∧ q * e + r < 2^64 := by
  have h := Nat.mul_le_mul_right e (show q + 1 ≤ 2^13 by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

theorem exactShare {divide : Nat → Nat → Nat} (verified : ShareCheck divide)
    (f e l : Nat) (he : e < 2^30) (hl : l ≤ 2^13) (short : f < l * e) :
    divide f e = share.apply [f,e] := by
  obtain ⟨_, hq, hr, decomp, _⟩ := generator f e l he hl short
  have h := verified (f / e) e (f % e) he hr hq
  rw [decomp] at h
  obtain ⟨_, paid, rest⟩ := h
  change divide f e = f / e
  symm
  apply Nat.div_eq_of_lt_le paid
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem naturalShare : ShareCheck Nat.div := by
  intro q e r _ hr hq
  have h : (q * e + r) / e = q := Nat.div_eq_of_lt_le (by omega) (by
    rw [Nat.add_mul, Nat.one_mul]
    omega)
  change (q * e + r) / e < 2^13 ∧ (q * e + r) / e * e ≤ q * e + r ∧
    q * e + r - (q * e + r) / e * e < e
  rw [h]
  omega

/-- The last recorded call. The zero initial divisor cannot certify a call.
    Only a share which affects the returned value has to come from f and e. -/
structure Trace (divide : Nat → Nat → Nat) (f e l got : Nat) where
  dividend : Nat
  divisor : Nat
  answer : Nat
  result : got = allowed.apply [e,l,f,answer]
  observed : ∀ other : Nat, other < 2^128 →
    allowed.apply [e,l,f,other] ≠ allowed.apply [e,l,f,answer] →
    dividend = f ∧ divisor = e
  actual : divisor ≠ 0 → answer = divide dividend divisor

theorem called (f e l : Nat) (short : f < l * e) :
    Nonempty (Trace Nat.div f e l (f / e)) := by
  have pos : e ≠ 0 := by intro h; simp [h] at short
  exact ⟨⟨f, e, f / e, by simp [Rule.apply, allowed, Term.eval, pos, short],
          fun _ _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩⟩

/-- C++ supplies a zero placeholder instead of evaluating share when cells are free. -/
theorem guarded (f e l : Nat) :
    allowed.apply [e,l,f,if e = 0 then 0 else share.apply [f,e]] = allowance e l f := by
  rw [← allowed_eq]
  by_cases h : e = 0
  · simp [Rule.apply, allowed, Term.eval, h]
  · simp [h]

theorem substitute {divide : Nat → Nat → Nat} (verified : ShareCheck divide)
    {f e l got : Nat} (t : Trace divide f e l got)
    (he : e < 2^30) (hl : l ≤ 2^13) : got = allowance e l f := by
  rw [t.result, ← allowed_eq]
  by_cases short : f < l * e
  · obtain ⟨pos, hq, _⟩ := generator f e l he hl short
    apply Classical.byContradiction
    intro bad
    have width : share.apply [f,e] < 2^128 := by change f / e < 2^128; omega
    obtain ⟨hf, hd⟩ := t.observed _ width (Ne.symm bad)
    have recorded := t.actual (by omega)
    rw [hf, hd, exactShare verified f e l he hl short] at recorded
    exact bad (by rw [recorded])
  · simp [Rule.apply, allowed, Term.eval, short]

/-- Execute the rest of the actual printed trial after the reader returns. -/
def afterRead (p : MsgPrices) (balance value : Nat) (payFees : Bool) (read cells bits : Nat) :
    Trial :=
  let cost := fine.apply [look.apply [p.cell], read, cells]
  let fee := forward.apply [p.lump, p.bit, p.cell, cells, bits]
  let mine := first.apply [p.firstFrac, fee]
  let whole := debit.apply [payFees.toNat, value, fee]
  match verdict.apply [read, cells, balance, whole, fee] with
  | 0 => .sent whole (left.apply [whole, fee]) mine (left.apply [fee, mine]) cost
  | 1 => .refused .unread cost
  | _ => .refused .unpaid cost

theorem trial {divide : Nat → Nat → Nat} (verified : ShareCheck divide)
    (p : MsgPrices) (b v l read cells bits : Nat) (pay : Bool)
    (hp : p.cell < 2^48) (hl : l ≤ 2^13)
    (t : Trace divide (funds.apply [pay.toNat,b,v]) (look.apply [p.cell]) l read) :
    afterRead p b v pay read cells bits = settle p l b v pay cells bits := by
  have he : look.apply [p.cell] < 2^30 := by change p.cell / 65536 / 4 < 2^30; omega
  rw [substitute verified t he hl, ← allowed_eq, ← settle_is_printed]
  rfl

theorem outcome {A : Type} {divide : Nat → Nat → Nat} (verified : ShareCheck divide)
    (p : Prices A) (self : A) (b l read : Nat) (s : Send A)
    (hp : (p.route s.dst).cell < 2^48) (hl : l ≤ 2^13) (fits : s.size.cells ≤ l)
    (t : Trace divide (funds.apply [s.payFees.toNat,b,s.value])
      (look.apply [(p.route s.dst).cell]) l read) :
    (afterRead (p.route s.dst) b s.value s.payFees read s.size.cells s.size.bits).outcome
      self b s = send p self b s := by
  rw [trial verified _ _ _ _ _ _ _ _ hp hl t, settle_is_send p self b l s fits]

theorem upperEdge :
    let e := 2^30 - 1
    let f := 8192 * e - 1
    f / e = 8191 ∧ f % e = e - 1 ∧ allowed.apply [e,8192,f,8191] = 8191 := by decide

theorem unusedShare (s : Nat) :
    allowed.apply [0,8192,0,s] = 8192 ∧ allowed.apply [7,8192,57344,s] = 8192 := by
  simp [Rule.apply, allowed, Term.eval]

end Division
#print axioms Division.generator
#print axioms Division.exactShare
#print axioms Division.substitute
#print axioms Division.trial
#print axioms Division.outcome
#print axioms Division.upperEdge
#print axioms Division.unusedShare
#print axioms Division.naturalShare
#print axioms Division.called
#print axioms Division.guarded
#print axioms Division.words
