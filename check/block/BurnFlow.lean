import Std

/-!
Masterchain fee-only projection. The incoming collected and burned fields
start at zero. No blackhole credits or extra currencies. Only the closing
and expected projections include the current block creation reward.
The query receives the remainder after successful subtraction. Theorems
state the permitted fee and ratio bounds explicitly.
-/
namespace BurnFlow

def burnt (num denom fees : Nat) : Nat := fees * num / denom

def cast128 {w : Nat} (x : BitVec w) := BitVec.ofNat 128 x.toNat

def burnMachine (n d : BitVec 32) (f : BitVec 128) : Option Nat :=
  if n.toNat = 0 ∨ f.toNat = 0 then some 0 else
  let q := (f * cast128 n / cast128 d).toNat
  if q < 2^120 then some q else none

theorem widen {w : Nat} (x : BitVec w) (h : w ≤ 128) :
    (cast128 x).toNat = x.toNat := by
  exact (BitVec.toNat_ofNat _ _).trans
    (Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le h))

theorem bounded (n d f : Nat) (h : n ≤ d) : burnt n d f ≤ f := by
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm d]
  exact Nat.mul_le_mul_left f h

theorem exactBurn (n d : BitVec 32) (f : BitVec 128)
    (pos : 0 < d.toNat) (_valid : n.toNat ≤ d.toNat)
    (prod : f.toNat * n.toNat < 2^128)
    (fits : burnt n.toNat d.toNat f.toNat < 2^120) :
    (cast128 d).toNat ≠ 0 ∧ burnMachine n d f = some (burnt n.toNat d.toNat f.toNat) := by
  refine ⟨by rw [widen d (by decide)]; omega, ?_⟩
  unfold burnMachine
  split
  · rename_i h
    rcases h with h | h <;> simp [burnt, h]
  · rw [BitVec.toNat_udiv, BitVec.toNat_mul, widen n (by decide), widen d (by decide),
        Nat.mod_eq_of_lt prod]
    exact ite_eq_left fits

theorem fees96 (n d : BitVec 32) (f : BitVec 96)
    (pos : 0 < d.toNat) (valid : n.toNat ≤ d.toNat) :
    burnMachine n d (cast128 f) = some (burnt n.toNat d.toNat f.toNat) := by
  have prod : f.toNat * n.toNat < 2^128 :=
    show f.toNat * n.toNat < 2^96 * 2^32 from Nat.mul_lt_mul_of_lt_of_lt f.isLt n.isLt
  have fits := Nat.lt_of_le_of_lt (bounded _ _ f.toNat valid)
    (BitVec.toNat_lt_twoPow_of_le (x := f) (show 96 ≤ 120 by decide))
  have eq := exactBurn n d (cast128 f) pos valid
  rw [widen f (by decide)] at eq
  exact (eq prod fits).2

#print axioms widen
#print axioms bounded
#print axioms exactBurn
#print axioms fees96


theorem fullCoins (n d : BitVec 32) (f : BitVec 120)
    (pos : 0 < d.toNat) (valid : n.toNat ≤ d.toNat) (hn : n.toNat ≤ 256) :
    burnMachine n d (cast128 f) = some (burnt n.toNat d.toNat f.toNat) := by
  have prod : f.toNat * n.toNat < 2^128 := by
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hn)
      (show f.toNat * 256 < 2^120 * 256 from Nat.mul_lt_mul_of_pos_right f.isLt (by decide))
  have fits := Nat.lt_of_le_of_lt (bounded _ _ f.toNat valid) f.isLt
  have eq := exactBurn n d (cast128 f) pos valid
  rw [widen f (by decide)] at eq
  exact (eq prod fits).2

theorem pair (n d : BitVec 32) (a b : BitVec 120)
    (pos : 0 < d.toNat) (valid : n.toNat ≤ d.toNat) (hn : n.toNat ≤ 256)
    (sum : a.toNat + b.toNat < 2^120) :
    (do
      let x ← burnMachine n d (cast128 a)
      let y ← burnMachine n d (cast128 b)
      if x + y < 2^120 then some (x + y) else none) =
        some (burnt n.toNat d.toNat a.toNat + burnt n.toNat d.toNat b.toNat) := by
  rw [fullCoins n d a pos valid hn, fullCoins n d b pos valid hn]
  have h := Nat.lt_of_le_of_lt
    (Nat.add_le_add (bounded _ _ a.toNat valid) (bounded _ _ b.toNat valid)) sum
  simp [h]

#print axioms fullCoins
#print axioms pair


def query (n d : BitVec 32) (a b c : BitVec 120) : Option Nat := do
  let x ← burnMachine n d (cast128 a + cast128 b)
  let y ← burnMachine n d (cast128 c)
  return if x + y < 2^120 then x + y else x

theorem querySafe (n d : BitVec 32) (a b c : BitVec 120)
    (pos : 0 < d.toNat) (valid : n.toNat ≤ d.toNat)
    (p : (a.toNat + b.toNat) * n.toNat < 2^128)
    (q : c.toNat * n.toNat < 2^128)
    (fits : burnt n.toNat d.toNat (a.toNat + b.toNat) +
            burnt n.toNat d.toNat c.toNat < 2^120) :
    query n d a b c = some (burnt n.toNat d.toNat (a.toNat + b.toNat) +
                              burnt n.toNat d.toNat c.toNat) := by
  have add : (cast128 a + cast128 b).toNat = a.toNat + b.toNat := by
    rw [BitVec.toNat_add, widen a (by decide), widen b (by decide)]
    exact Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; omega)
  have x := exactBurn n d (cast128 a + cast128 b) pos valid
  have y := exactBurn n d (cast128 c) pos valid
  rw [add] at x
  rw [widen c (by decide)] at y
  unfold query
  rw [(x p (by omega)).2, (y q (by omega)).2]
  simp [fits]

theorem allThree (n d : BitVec 32) (a b c : BitVec 120)
    (pos : 0 < d.toNat) (ratio : 3 * n.toNat ≤ d.toNat) (hn : n.toNat ≤ 128) :
    query n d a b c = some (burnt n.toNat d.toNat (a.toNat + b.toNat) +
                              burnt n.toNat d.toNat c.toNat) := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  apply querySafe n d a b c pos (by omega)
  · have := Nat.mul_le_mul_left (a.toNat + b.toNat) hn
    omega
  · have := Nat.mul_le_mul_left c.toNat hn
    omega
  · unfold burnt
    have cap : a.toNat + b.toNat + c.toNat ≤ (2^120 - 1) * 3 := by omega
    have h := Nat.mul_le_mul_right n.toNat cap
    rw [Nat.add_mul, Nat.mul_assoc (2^120 - 1)] at h
    have h' := Nat.le_trans h (Nat.mul_le_mul_left (2^120 - 1) ratio)
    have x := Nat.div_mul_le_self ((a.toNat + b.toNat) * n.toNat) d.toNat
    have y := Nat.div_mul_le_self (c.toNat * n.toNat) d.toNat
    have both := Nat.le_trans (Nat.add_le_add x y) h'
    rw [← Nat.add_mul] at both
    exact Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_right both pos)

#print axioms querySafe
#print axioms allThree


namespace Flow
def amount (x : Nat) := BitVec.ofNat 120 x

def projection (n d : BitVec 32) (a b fees created : BitVec 120) : Option (Nat × Nat) := do
  if created.toNat > fees.toNat then none else
  let imported := amount (fees.toNat - created.toNat)
  let i ← burnMachine n d (cast128 imported)
  let localTotal := amount (a.toNat + b.toNat)
  let t ← burnMachine n d (cast128 localTotal)
  return (i+t, fees.toNat-i + localTotal.toNat-t)

theorem halfBound {n d f : Nat} (pos : 0 < d) (half : 2*n ≤ d) :
    2 * burnt n d f ≤ f := by
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self (f*n) d))
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left f half

theorem exact (n d : BitVec 32) (a b fees created : BitVec 120)
    (pos : 0 < d.toNat) (half : 2*n.toNat ≤ d.toNat) (small : n.toNat ≤ 256)
    (sub : created.toNat ≤ fees.toNat)
    (cap : fees.toNat - burnt n.toNat d.toNat (fees.toNat-created.toNat) +
      (a.toNat+b.toNat) < 2^120) :
    ∃ loss keep, projection n d a b fees created = some (loss,keep) ∧
      query n d a b (amount (fees.toNat-created.toNat)) = some loss ∧
      loss < 2^120 ∧ keep < 2^120 ∧
      keep + loss = fees.toNat + a.toNat + b.toNat := by
  have hi := halfBound (f := fees.toNat-created.toNat) pos half
  have ht := halfBound (f := a.toNat+b.toNat) pos half
  have hf := fees.isLt
  have localFit : a.toNat+b.toNat < 2^120 := by omega
  have ei : (amount (fees.toNat-created.toNat)).toNat = fees.toNat-created.toNat :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
  have et : (amount (a.toNat+b.toNat)).toNat = a.toNat+b.toNat :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt localFit)
  have valid : n.toNat ≤ d.toNat := by omega
  have mul (x : Nat) (h : x < 2^120) : x*n.toNat < 2^128 := by
    have := Nat.mul_le_mul_left x small
    omega
  have q := querySafe n d a b (amount (fees.toNat-created.toNat)) pos valid
    (mul _ localFit) (mul _ (by omega)) (by rw [ei]; omega)
  rw [ei] at q
  unfold projection
  rw [ite_eq_right (by omega)]
  simp only [fullCoins n d _ pos valid small, ei, et, pure]
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
  · rw [q, Nat.add_comm (burnt _ _ (a.toNat+b.toNat))]
  all_goals omega

#print axioms halfBound
#print axioms exact
end Flow

namespace Flow
def checkedTotal (x y : Nat) := if x+y < 2^120 then x+y else x

def collate (n d : BitVec 32) (a b fees created : BitVec 120) : Option (Nat × Nat) := do
  if created.toNat > fees.toNat then none else
  let i ← burnMachine n d (cast128 (amount (fees.toNat-created.toNat)))
  let total := checkedTotal a.toNat b.toNat
  let t ← burnMachine n d (cast128 (amount total))
  return (checkedTotal i t, checkedTotal (fees.toNat-i) total - t)

theorem agreement (n d : BitVec 32) (a b f c : BitVec 120)
    (pos : 0 < d.toNat) (half : 2*n.toNat ≤ d.toNat) (small : n.toNat ≤ 256)
    (sub : c.toNat ≤ f.toNat)
    (cap : f.toNat - burnt n.toNat d.toNat (f.toNat-c.toNat) +
      (a.toNat+b.toNat) < 2^120) :
    ∃ loss keep, collate n d a b f c = some (loss,keep) ∧
      query n d a b (amount (f.toNat-c.toNat)) = some loss ∧
      loss < 2^120 ∧ keep < 2^120 ∧ keep + loss = f.toNat + a.toNat + b.toNat := by
  obtain ⟨loss,keep,p,q,hl,hk,sum⟩ := exact n d a b f c pos half small sub cap
  refine ⟨loss,keep,?_,q,hl,hk,sum⟩
  rw [← p]
  have ei : (amount (f.toNat-c.toNat)).toNat = f.toNat-c.toNat :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by have := f.isLt; omega))
  have localFit : a.toNat+b.toNat < 2^120 := by omega
  have et : (amount (a.toNat+b.toNat)).toNat = a.toNat+b.toNat :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt localFit)
  have hi := halfBound (f := f.toNat-c.toNat) pos half
  have ht := halfBound (f := a.toNat+b.toNat) pos half
  have hf := f.isLt
  have valid : n.toNat ≤ d.toNat := by omega
  have both : burnt n.toNat d.toNat (f.toNat-c.toNat) +
      burnt n.toNat d.toNat (a.toNat+b.toNat) < 2^120 := by omega
  unfold projection collate
  simp only [ite_eq_right (show ¬ c.toNat > f.toNat by omega),
    checkedTotal, localFit, ↓reduceIte, fullCoins n d _ pos valid small, ei, et,
    bind, Option.bind, both, cap]

theorem refuse (n d : BitVec 32) (a b f c : BitVec 120) (bad : f.toNat < c.toNat) :
    collate n d a b f c = none := by simp [collate, bad]

#print axioms agreement
#print axioms refuse
end Flow

namespace Flow
theorem fixture (a b f c : BitVec 120) (sub : c.toNat ≤ f.toNat)
    (bounded : a.toNat < 2^116 ∧ b.toNat < 2^116 ∧ f.toNat < 2^116) :
    ∃ loss keep, collate 1 2 a b f c = some (loss,keep) ∧
      query 1 2 a b (amount (f.toNat-c.toNat)) = some loss ∧
      loss < 2^120 ∧ keep < 2^120 ∧ keep + loss = f.toNat + a.toNat + b.toNat := by
  exact agreement 1 2 a b f c (by decide) (by decide) (by decide) sub (by omega)

#print axioms fixture
end Flow

namespace Flow
theorem flowAssumptions (n d : BitVec 32) (own other : BitVec 120)
    (pos : 0 < d.toNat) (valid : n.toNat ≤ d.toNat) (small : n.toNat ≤ 256) :
    ∃ x y, burnMachine n d (cast128 own) = some x ∧
      burnMachine n d (cast128 other) = some y ∧ x ≤ own.toNat ∧ y ≤ other.toNat ∧
      (own.toNat = other.toNat → x = y) := by
  refine ⟨_,_,fullCoins n d own pos valid small,fullCoins n d other pos valid small,
    bounded _ _ _ valid,bounded _ _ _ valid,?_⟩
  intro equal
  rw [equal]

#print axioms flowAssumptions
end Flow

namespace Flow
-- The block's reward is distinct from the shard creation fees.
def closing (n d : BitVec 32) (a b f c reward : BitVec 120) : Option (Nat × Nat) := do
  let (loss,keep) ← collate n d a b f c
  return (loss,checkedTotal keep reward.toNat)

def expected (n d : BitVec 32) (a b f c reward : BitVec 120) : Option (Nat × Nat) := do
  if c.toNat > f.toNat then none else
  let loss ← query n d a b (amount (f.toNat-c.toNat))
  let first := checkedTotal a.toNat f.toNat
  let second := checkedTotal first reward.toNat
  let gross := checkedTotal second b.toNat
  return (loss, if loss ≤ gross then gross-loss else gross)

theorem net (n d : BitVec 32) (a b f c r : BitVec 120)
    (pos : 0 < d.toNat) (half : 2*n.toNat ≤ d.toNat) (small : n.toNat ≤ 256)
    (sub : c.toNat ≤ f.toNat)
    (gross : a.toNat+f.toNat+r.toNat+b.toNat < 2^120) :
    ∃ loss keep, closing n d a b f c r = some (loss,keep) ∧
      expected n d a b f c r = some (loss,keep) ∧
      keep < 2^120 ∧ loss < 2^120 ∧
      keep + loss = a.toNat+f.toNat+r.toNat+b.toNat := by
  obtain ⟨loss,keep,one,two,hl,_,sum⟩ :=
    agreement n d a b f c pos half small sub (by omega)
  refine ⟨loss,keep+r.toNat,?_,?_,by omega,hl,by omega⟩
  · simp [closing,one,checkedTotal,show keep+r.toNat < 2^120 by omega]
  · have h1 : a.toNat+f.toNat < 2^120 := by omega
    have h2 : a.toNat+f.toNat+r.toNat < 2^120 := by omega
    have h3 : loss ≤ a.toNat+f.toNat+r.toNat+b.toNat := by omega
    simp [expected,show ¬ c.toNat > f.toNat by omega,two,checkedTotal,h1,h2,gross,h3]
    omega

theorem netRefusal (n d : BitVec 32) (a b f c r : BitVec 120) (bad : f.toNat < c.toNat) :
    closing n d a b f c r = none ∧ expected n d a b f c r = none := by
  simp [closing,expected,refuse n d a b f c bad,bad]

#print axioms net
#print axioms netRefusal
end Flow

#guard (Flow.closing 1 2 1 1 3 1 4 == some (2,7))
#guard (Flow.expected 1 2 1 1 3 1 4 == some (2,7))
#guard (Flow.expected 1 2 0 0 0 1 0 == none)
-- Local fees round together. The imported part rounds separately.
#guard (Flow.collate 1 2 1 1 3 1 == some (2,3))
#guard (Flow.collate 1 2 1 0 1 0 == some (0,2))
#guard (Flow.collate 1 2 1 0 1 2 == none)
#guard (Flow.collate 0 1 5 4 7 7 == some (0,16))
#guard (Flow.collate 256 512 0 0 (Flow.amount (2^120-1)) 0 == some (2^119-1,2^119))
#guard (query 1 2 1 1 2 == some 2)

end BurnFlow
