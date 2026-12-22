namespace Elector

structure Account where
  liquid : Nat
  locked : Nat
  credit : Nat
  paid : List Nat
  deriving DecidableEq

def wealth (s : Account) := s.liquid + s.locked + s.credit

def lock (s : Account) (placed used : Nat) : Account :=
  if used ≤ placed ∧ placed ≤ s.liquid then
    ⟨s.liquid - placed,s.locked + used,s.credit + (placed - used),s.paid⟩
  else s

def exit (s : Account) (epoch stake reward : Nat) : Account :=
  if epoch ∉ s.paid ∧ stake ≤ s.locked then
    ⟨s.liquid,s.locked - stake,s.credit + stake + reward,epoch :: s.paid⟩
  else s

def claim (s : Account) : Account := ⟨s.liquid+s.credit,s.locked,0,s.paid⟩

theorem reserve (s : Account) (p u : Nat) : wealth (lock s p u) = wealth s := by
  unfold lock
  split <;> simp [wealth] <;> omega

theorem rollback (s : Account) (p u : Nat) (h : s.liquid < p ∨ p < u) :
    lock s p u = s := by
  unfold lock
  split <;> first | rfl | omega

theorem once (s : Account) (e u r : Nat) :
    exit (exit s e u r) e u r = exit s e u r := by
  unfold exit
  split <;> simp_all

theorem refund (s : Account) (e u r : Nat) (he : e ∉ s.paid) (hu : u ≤ s.locked) :
    wealth (exit s e u r) = wealth s + r := by
  simp [exit,he,hu,wealth]
  omega

-- Rewards are charged against an external budget. Episodes for the same
-- account are processed with distinct IDs and authenticated frozen amounts.
inductive Run : Account → Account → Nat → Prop where
  | start (s) : Run s s 0
  | enter {s t n} (h : Run s t n) (p u) : Run s (lock t p u) n
  | mature {s t n} (h : Run s t n) (e u r) (ok : e ∉ t.paid) (held : u ≤ t.locked) :
    Run s (exit t e u r) (n+r)
  | collect {s t n} (h : Run s t n) : Run s (claim t) n
  | reject {s t n} (h : Run s t n) : Run s t n

theorem conservation {s t n} (h : Run s t n) : wealth t = wealth s + n := by
  induction h with
  | start => simp
  | enter _ _ _ ih => rw [reserve, ih]
  | mature _ _ _ _ ok held ih => rw [refund _ _ _ _ ok held,ih,Nat.add_assoc]
  | collect _ ih => simp [wealth,claim] at *; omega
  | reject _ ih => exact ih

theorem twoCycles : Run ⟨100,0,0,[]⟩ ⟨109,0,0,[2,1]⟩ 9 := by
  exact (((((Run.start ⟨100,0,0,[]⟩).enter 90 80).mature 1 80 5
    (by decide) (by decide)).collect.enter 100 100).mature 2 100 4
    (by decide) (by decide)).collect

def bonus (p a total : Nat) := p*a/total

theorem remainder (p a b : Nat) (ht : 0 < a+b) :
    let x := bonus p a (a+b)
    let y := bonus p b (a+b)
    x+y+(p-x-y) = p ∧ p-x-y ≤ 1 := by
  have ha := Nat.div_add_mod (p*a) (a+b)
  have hb := Nat.div_add_mod (p*b) (a+b)
  have ma := Nat.mod_lt (p*a) ht
  have mb := Nat.mod_lt (p*b) ht
  let q := bonus p a (a+b) + bonus p b (a+b)
  have eq : (a+b)*q + (p*a % (a+b) + p*b % (a+b)) = (a+b)*p := by
    unfold q bonus
    rw [Nat.mul_add,Nat.mul_comm (a+b) p,Nat.mul_add]
    omega
  have upper : q ≤ p := Nat.le_of_mul_le_mul_left (by omega : (a+b)*q ≤ (a+b)*p) ht
  have lower : p < q+2 := by
    apply Nat.lt_of_not_ge
    intro h
    have h' := Nat.mul_le_mul_left (a+b) h
    rw [Nat.mul_add,Nat.mul_two] at h'
    omega
  unfold q at *
  dsimp
  omega

def before (a b ta tb : Nat) : Bool := decide (b < a ∨ (a = b ∧ ta < tb))
theorem tie (a ta tb : Nat) : before a a ta tb = true ↔ ta < tb := by simp [before]

def choose (x y floor : Nat) : Nat :=
  if max x y < floor ∨ max x y = 0 then 0 else if x < y then 2 else 1

theorem optimal (x y floor : Nat) (pos : 0 < max x y) (ok : floor ≤ max x y) :
    (choose x y floor = 1 ↔ y ≤ x) ∧ (choose x y floor = 2 ↔ x < y) := by
  unfold choose
  split <;> first | omega | split <;> omega

end Elector
#print axioms Elector.reserve
#print axioms Elector.rollback
#print axioms Elector.once
#print axioms Elector.refund
#print axioms Elector.conservation
#print axioms Elector.twoCycles
#print axioms Elector.remainder
#print axioms Elector.tie
#print axioms Elector.optimal

namespace Elector

def awards (p total : Nat) (stakes : List Nat) :=
  (stakes.map (fun a => bonus p a total)).sum

theorem bounded (p total : Nat) (stakes : List Nat) (pos : 0 < total) :
    total * awards p total stakes ≤ p * stakes.sum ∧
    p * stakes.sum ≤ total * awards p total stakes + stakes.length * (total-1) := by
  induction stakes with
  | nil => simp [awards]
  | cons a xs ih =>
    have h := Nat.div_add_mod (p*a) total
    have m := Nat.mod_lt (p*a) pos
    have eq : awards p total (a::xs) = p*a/total + awards p total xs := by
      simp [awards,bonus]
    rw [eq,List.sum_cons,List.length_cons,Nat.mul_add total,Nat.mul_add p,Nat.succ_mul]
    omega

theorem dust (p : Nat) (stakes : List Nat) (pos : 0 < stakes.sum) :
    let n := awards p stakes.sum stakes
    n + (p-n) = p ∧ p-n < stakes.length := by
  obtain ⟨lo,hi⟩ := bounded p stakes.sum stakes pos
  rw [Nat.mul_comm p] at lo hi
  have cap := Nat.le_of_mul_le_mul_left lo pos
  have hlen : 0 < stakes.length := by cases stakes <;> simp_all
  have rem := Nat.mul_lt_mul_of_pos_left (show stakes.sum-1 < stakes.sum by omega) hlen
  rw [Nat.mul_comm stakes.length stakes.sum] at rem
  have h : p < awards p stakes.sum stakes + stakes.length := by
    apply Nat.lt_of_not_ge
    intro bad
    have h := Nat.mul_le_mul_left stakes.sum bad
    rw [Nat.mul_add] at h
    omega
  dsimp
  omega
end Elector
#print axioms Elector.bounded
#print axioms Elector.dust

namespace Elector
-- Prefix totals in ascending order of committee size. In the contract a
-- prefix whose last stake is below the minimum does not compete.
def best : List Nat → Nat
  | [] => 0
  | x :: xs => max x (best xs)

def winner : List Nat → Nat
  | [] => 0
  | x :: xs => if best xs ≤ x then 0 else winner xs + 1

theorem dominates (xs : List Nat) (v : Nat) (h : v ∈ xs) : v ≤ best xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    simp only [List.mem_cons] at h
    rw [best]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem earliest (xs : List Nat) (pos : 0 < best xs) :
    xs[winner xs]? = some (best xs) ∧
    ∀ i v, i < winner xs → xs[i]? = some v → v < best xs := by
  induction xs with
  | nil => simp [best] at pos
  | cons x xs ih =>
    rw [winner,best]
    split
    · simp [Nat.max_eq_left (by omega : best xs ≤ x)]
    · obtain ⟨found,prior⟩ := ih (by omega)
      rw [Nat.max_eq_right (by omega : x ≤ best xs)]
      constructor
      · simpa using found
      intro i v hi hv
      cases i with
      | zero => simp at hv; omega
      | succ i => exact prior i v (by omega) (by simpa using hv)
end Elector
#print axioms Elector.dominates
#print axioms Elector.earliest
