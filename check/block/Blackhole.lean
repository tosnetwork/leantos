import BurnFlow

namespace BurnFlow.Flow.Blackhole

abbrev Coin := BitVec 120
abbrev Credits := List Coin

def total (xs : Credits) := (xs.map BitVec.toNat).sum
def credit (acc : Nat) (x : Coin) :=
  if x.toNat = 0 then acc else checkedTotal acc x.toNat

theorem sumPerm {xs ys : Credits} (p : xs.Perm ys) : total xs = total ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [total,List.map_cons,List.sum_cons] at *; omega
  | swap => simp only [total,List.map_cons,List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem accumulate (xs : Credits) (initial : Nat)
    (cap : initial + total xs < 2^120) :
    xs.foldl credit initial = initial + total xs := by
  induction xs generalizing initial with
  | nil => simp [total]
  | cons x xs ih =>
    have eq : total (x::xs) = x.toNat + total xs := by simp [total]
    rw [eq] at cap ⊢
    have step : credit initial x = initial + x.toNat := by
      unfold credit checkedTotal
      split
      · omega
      · split <;> omega
    rw [List.foldl_cons,step,ih _ (by omega),Nat.add_assoc]

theorem everyPrefix (xs ys : Credits) (initial : Nat)
    (cap : initial + total (xs ++ ys) < 2^120) :
    xs.foldl credit initial = initial + total xs ∧ xs.foldl credit initial < 2^120 := by
  have eq : total (xs ++ ys) = total xs + total ys := by simp [total]
  rw [eq] at cap
  rw [accumulate xs initial (by omega)]
  exact ⟨rfl,by omega⟩

variable (n d : BitVec 32) (a b f c reward : Coin)

-- Imported fee burn precedes transaction credits. The local burn follows them.
def withCredits (xs : Credits) : Option (Nat × Nat) := do
  if c.toNat > f.toNat then none else
  let i ← burnMachine n d (cast128 (amount (f.toNat-c.toNat)))
  let prior := xs.foldl credit i
  let localFees := checkedTotal a.toNat b.toNat
  let t ← burnMachine n d (cast128 (amount localFees))
  return (checkedTotal prior t, checkedTotal (f.toNat-i) localFees - t)

def builder (xs : Credits) : Option (Nat × Nat) := do
  let (loss,keep) ← withCredits n d a b f c xs
  return (loss,checkedTotal keep reward.toNat)

-- A permutation models a different order of successful accumulator locks.
def validator (ys : Credits) : Option (Nat × Nat) := do
  let bucket := ys.foldl credit 0
  let (loss,keep) ← expected n d a b f c reward
  return (checkedTotal loss bucket,keep)

theorem emptyBuilder : builder n d a b f c reward [] = closing n d a b f c reward := rfl

theorem refuseCredits (bad : f.toNat < c.toNat) (xs ys : Credits) :
    builder n d a b f c reward xs = none ∧ validator n d a b f c reward ys = none := by
  simp [builder,withCredits,validator,bad,(netRefusal n d a b f c reward bad).2]

def feeLoss := burnt n.toNat d.toNat (f.toNat-c.toNat) +
  burnt n.toNat d.toNat (a.toNat+b.toNat)

theorem computeBuilder (pos : 0 < d.toNat) (half : 2*n.toNat ≤ d.toNat)
    (small : n.toNat ≤ 256) (gross : a.toNat+f.toNat+reward.toNat+b.toNat < 2^120)
    (sub : c.toNat ≤ f.toNat) (xs : Credits)
    (room : feeLoss n d a b f c + total xs < 2^120) :
    builder n d a b f c reward xs =
      some (feeLoss n d a b f c + total xs,
        checkedTotal (checkedTotal (f.toNat - burnt n.toNat d.toNat (f.toNat-c.toNat))
        (a.toNat+b.toNat) - burnt n.toNat d.toNat (a.toNat+b.toNat)) reward.toNat) := by
  have i : (amount (f.toNat-c.toNat)).toNat = f.toNat-c.toNat :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
  have t : (amount (a.toNat+b.toNat)).toNat = a.toNat+b.toNat :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
  have l : checkedTotal a.toNat b.toNat = a.toNat+b.toNat := by
    simp [checkedTotal,show a.toNat+b.toNat < 2^120 by omega]
  unfold feeLoss at room ⊢
  have v : n.toNat ≤ d.toNat := by omega
  simp only [builder,withCredits,ite_eq_right (show ¬ c.toNat > f.toNat by omega),
    fullCoins n d _ pos v small,i,l,t,bind,Option.bind,pure]
  rw [accumulate xs _ (by omega)]
  simp only [Prod.mk.injEq,Option.some.injEq,and_true]
  unfold checkedTotal
  split <;> omega

theorem emptyValidator : validator n d a b f c reward [] = expected n d a b f c reward := by
  unfold validator
  cases expected n d a b f c reward with
  | none => rfl
  | some p =>
    obtain ⟨x,y⟩ := p
    have e : checkedTotal x 0 = x := by unfold checkedTotal; split <;> omega
    simp [e]

theorem netCredits (pos : 0 < d.toNat) (half : 2*n.toNat ≤ d.toNat)
    (small : n.toNat ≤ 256) (gross : a.toNat+f.toNat+reward.toNat+b.toNat < 2^120)
    (sub : c.toNat ≤ f.toNat) (xs ys : Credits) (same : xs.Perm ys)
    (room : feeLoss n d a b f c + total xs < 2^120) :
    ∃ loss keep, closing n d a b f c reward = some (loss,keep) ∧
      builder n d a b f c reward xs = some (loss + total xs, keep) ∧
      validator n d a b f c reward ys = some (loss + total xs, keep) ∧
      loss + total xs < 2^120 ∧ keep < 2^120 ∧
      keep + (loss + total xs) = a.toNat+f.toNat+reward.toNat+b.toNat + total xs := by
  obtain ⟨loss,keep,built,checked,hk,hl,conserve⟩ := net n d a b f c reward pos half small sub gross
  have base := computeBuilder n d a b f c reward pos half small gross sub []
    (by simp only [total,List.map_nil,List.sum_nil]; omega)
  rw [emptyBuilder,built] at base
  simp only [Option.some.injEq,Prod.mk.injEq,show total [] = 0 by rfl,Nat.add_zero] at base
  obtain ⟨lossEq,keepEq⟩ := base
  refine ⟨loss,keep,built,?_,?_,by omega,hk,by omega⟩
  · rw [computeBuilder n d a b f c reward pos half small gross sub xs room,lossEq,keepEq]
  · have accum : ys.foldl credit 0 = total xs := by
      rw [accumulate ys 0 (by rw [←sumPerm same];omega),Nat.zero_add,←sumPerm same]
    simp [validator,accum,checked,checkedTotal,show loss + total xs < 2^120 by omega]

theorem capFromGross (pos : 0 < d.toNat) (half : 2*n.toNat ≤ d.toNat)
    (gross : a.toNat+f.toNat+reward.toNat+b.toNat < 2^120)
    (xs : Credits) (limit : total xs ≤ 2^119) :
    feeLoss n d a b f c + total xs < 2^120 := by
  have hi := halfBound (f := f.toNat-c.toNat) pos half
  have ht := halfBound (f := a.toNat+b.toNat) pos half
  unfold feeLoss
  omega

#guard (builder 1 2 1 1 3 1 4 [1,0,2,1] == some (6,7))
#guard (validator 1 2 1 1 3 1 4 [2,1,1,0] == some (6,7))
#guard (builder 1 2 1 1 3 1 4 [] == some (2,7))
#guard (validator 1 2 1 1 3 1 4 [] == some (2,7))
#guard (builder 1 2 0 0 0 1 0 [1]).isNone
#guard (validator 1 2 0 0 0 1 0 [1]).isNone
#guard (builder 1 2 0 0 0 0 0 [amount (2^119),amount (2^119-1)] == some (2^120-1,0))

end BurnFlow.Flow.Blackhole
#print axioms BurnFlow.Flow.Blackhole.sumPerm
#print axioms BurnFlow.Flow.Blackhole.accumulate
#print axioms BurnFlow.Flow.Blackhole.everyPrefix
#print axioms BurnFlow.Flow.Blackhole.emptyBuilder
#print axioms BurnFlow.Flow.Blackhole.refuseCredits
#print axioms BurnFlow.Flow.Blackhole.computeBuilder
#print axioms BurnFlow.Flow.Blackhole.emptyValidator
#print axioms BurnFlow.Flow.Blackhole.netCredits
#print axioms BurnFlow.Flow.Blackhole.capFromGross
