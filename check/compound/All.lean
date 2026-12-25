import Registry
import Blocks
import Ordinary

namespace Compound

abbrev Receipt := Nat × Nat × List Nat

def accepts (op arg : Nat) : Bool :=
  registry.any fun (byte,lo,hi,_) => decide (op = byte ∧ lo ≤ arg ∧ arg < hi)

def supported (r : Slice) : Bool :=
  let (op,lo,hi,bits) := r
  decide (lo < hi ∧ hi ≤ 65536 ∧
    bits = (if op = 0x54 then 24 else if (88 ≤ op ∧ op ≤ 93) ∨ op = 102 then 8 else 16) ∧
    (op ∈ Ordinary.selected ∨ op = 0x55 ∨ op = 0x5e ∨ (op = 0x6c ∧ 16 ≤ lo ∧ hi ≤ 256)))

theorem inventory : registry.all supported = true ∧ registry.length = 44 ∧
    (registry.map (fun (_,lo,hi,_) => hi-lo)).sum = 39927 := by decide +kernel

theorem classified (op arg : Nat) (valid : accepts op arg = true) :
    op ∈ Ordinary.selected ∨ op = 0x55 ∨ op = 0x5e ∨ (op = 0x6c ∧ 16 ≤ arg ∧ arg < 256) := by
  obtain ⟨⟨byte,lo,hi,bits⟩,mem,key⟩ := List.any_eq_true.mp valid
  simp only [decide_eq_true_eq] at key
  obtain ⟨rfl,_,_⟩ := key
  have ok := List.all_eq_true.mp inventory.1 _ mem
  simp only [supported,decide_eq_true_eq] at ok
  rcases ok.2.2.2 with h | h | h | ⟨h,_,_⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h,by omega,by omega⟩))

def driver (op arg n g : Nat) : Receipt :=
  if op = 0x55 then Blocks.finish g (Blocks.driverSwap (Blocks.hi arg) (Blocks.lo arg) n)
  else if op = 0x5e then Segment.forward arg n g
  else if op = 0x6c then Blocks.finish g (Blocks.driverDrop (Blocks.hi arg) (Blocks.lo arg) n)
  else Ordinary.forward op arg n g

theorem agreement (op arg n g : Nat) (valid : accepts op arg = true) :
    driver op arg n g = Machine.compound op arg n g := by
  have h := classified op arg valid
  unfold driver
  split
  · subst op; exact Blocks.swapReceipt _ _ _
  split
  · subst op; exact Segment.correspondence _ _ _
  split
  · subst op
    have m : (108 : Nat) ∉ Ordinary.selected := by decide
    simp [m] at h
    exact Blocks.dropReceipt _ _ _ h.1 h.2
  apply Ordinary.equal
  rcases h with h | h | h | ⟨h,_⟩ <;> first | exact h | contradiction

theorem selector (op arg : Nat) (valid : accepts op arg = true) :
    512 ≤ op+512 ∧ op+512 < 768 ∧ op+512-512 = op ∧ arg < 65536 := by
  obtain ⟨⟨byte,lo,hi,bits⟩,mem,key⟩ := List.any_eq_true.mp valid
  simp only [decide_eq_true_eq] at key
  have lim : registry.all (fun r => decide (r.1 < 256 ∧ r.2.2.1 ≤ 65536)) = true := by decide +kernel
  have h := List.all_eq_true.mp lim _ mem
  simp only [decide_eq_true_eq] at h
  omega

def wire (k : Nat) (r : Receipt) : List (Nat × Nat) :=
  (1000*k, r.2.2.length*10000 + r.2.1*100 + r.1) ::
    ((r.2.2.zipIdx 1).map fun (x,j) => (1000*k+j,x))

theorem packet (op arg n g k : Nat) (valid : accepts op arg = true) :
    wire k (driver op arg n g) = wire k (Machine.compound op arg n g) := by
  rw [agreement _ _ _ _ valid]

theorem outputBound (xs : Option (List Nat)) (code gas : Nat)
    (ok : ∀ ys, xs = some ys → ys.length ≤ 271) :
    (if code ≠ 0 then [if code = 14 then gas else 0] else xs.getD []).length ≤ 271 := by
  split
  · simp
  · cases xs with
    | none => simp
    | some ys => exact ok ys rfl

theorem ordinaryBound (op arg n g : Nat) (d : n ≤ 256) :
    (Ordinary.forward op arg n g).2.2.length ≤ 271 := by
  apply outputBound
  exact fun xs h => Ordinary.outputSize op arg n xs d h

theorem blockBound (xs : Option (List Nat)) (g : Nat)
    (ok : ∀ ys, xs = some ys → ys.length ≤ 256) :
    (Blocks.finish g xs).2.2.length ≤ 271 := by
  apply outputBound
  exact fun ys h => Nat.le_trans (ok ys h) (by decide)

theorem size (op arg n g : Nat) (valid : accepts op arg = true) (d : n ≤ 256) :
    (driver op arg n g).2.2.length ≤ 271 := by
  unfold driver
  split
  · apply blockBound
    rw [Blocks.forwardSwap,Blocks.swap _ _ _ (by omega) (by omega)]
    intro ys h
    split at h <;> simp at h
    subst ys; simp;omega
  split
  · rw [Segment.correspondence,Reflection.complete]
    unfold Reflection.receipt
    repeat' first | split | (simp <;> omega)
  split
  · subst op
    have h := classified 108 arg valid
    have m : (108 : Nat) ∉ Ordinary.selected := by decide
    simp [m] at h
    have small : 0 < Blocks.hi arg := (Blocks.decode arg (by omega)).2.1.mp (by omega)
    apply blockBound
    rw [Blocks.forwardDrop _ _ _ small,Blocks.drop]
    intro ys eq
    split at eq <;> simp at eq
    subst ys; simp;omega
  · exact ordinaryBound _ _ _ _ d

theorem disjoint (op arg n g k l i : Nat) (valid : accepts op arg = true) (d : n ≤ 256)
    (index : i < (wire k (driver op arg n g)).length) (later : k < l)
    (fits : k*1000+271 < 2^64) :
    (wire k (driver op arg n g))[i].1 = 1000*k+i ∧ 1000*k+i < 1000*l ∧ 1000*k+i < 2^64 := by
  have t := size op arg n g valid d
  cases i with
  | zero => simp [wire];omega
  | succ i =>
    unfold wire at index ⊢
    have h : i < (driver op arg n g).2.2.length := by simpa using index
    rw [List.getElem_cons_succ,List.getElem_map,List.getElem_zipIdx]
    simp only
    omega

end Compound

namespace Compound

-- A 0x70 prefix creates tag zero on the 255-tag native input.
def lift (r : Receipt) : Receipt :=
  (r.1,r.2.1+18,if r.1 = 14 then [r.2.1+18] else r.2.2)

theorem prefixStack : 0 :: (List.range 255).map (·+1) = List.range 256 :=
  List.range_succ_eq_map.symm

theorem extraCost (c g : Nat) (p : Option (List Machine.Shuffle)) (xs : Option (List Nat)) :
    Ordinary.finish (c+18) (g+18) p xs = lift (Ordinary.finish c g p xs) := by
  cases p <;> cases xs <;> simp [lift,Ordinary.finish,Segment.rawMeter]
  all_goals repeat' first | rfl | split | omega | (simp <;> omega)

theorem prepared (op arg g : Nat) (valid : accepts op arg = true) :
    let p := Machine.plan op arg
    Ordinary.finish (Machine.baseGas op+18) (g+18) p (p.bind (Machine.sources · 256)) =
      lift (driver op arg 256 g) := by
  rw [agreement _ _ _ _ valid]
  dsimp only
  rw [extraCost,Ordinary.charging]

theorem small (op arg n g : Nat) :
    let r := Machine.compound op arg n g
    r.2.1 ≤ 84 ∧ r.1 ≤ 14 := by
  have bound : Machine.baseGas op ≤ 34 := by
    unfold Machine.baseGas
    split <;> first | omega | (split <;> omega)
  unfold Machine.compound
  cases Machine.plan op arg with
  | none => simp;repeat' first | split | omega | (simp <;> omega)
  | some p =>
    cases Machine.sources p n <;> simp
    all_goals repeat' first | split | omega | (simp <;> omega)

theorem header (op arg n g : Nat) (valid : accepts op arg = true) (d : n ≤ 256) :
    let r := driver op arg n g
    let word := r.2.2.length*10000 + r.2.1*100 + r.1
    word < 2^32 ∧ word/10000 = r.2.2.length ∧ word/100%100 = r.2.1 ∧ word%100 = r.1 := by
  have h := size op arg n g valid d
  have b := small op arg n g
  rw [← agreement _ _ _ _ valid] at b
  dsimp only at b ⊢
  omega
end Compound
