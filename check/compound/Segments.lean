import Machine
namespace Reflection
open Machine Machine.Shuffle

def mirror (b l j : Nat) :=
  if b ≤ j ∧ j < b+l then b+(b+l-1-j) else j

theorem involution (b l j : Nat) :
    mirror b l (mirror b l j) = j := by
  unfold mirror
  repeat' first | omega | split

theorem peel (b l : Nat) :
    revSlots b (l+2) = exchange b (b+l+1) :: revSlots (b+1) l := by
  unfold revSlots
  rw [show (l+2)/2 = l/2+1 by omega, List.range_succ_eq_map, List.map_cons,
      List.map_map]
  simp only [Nat.add_zero, Nat.sub_zero, show b+(l+2)-1 = b+l+1 by omega]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  congr 1 <;> omega

theorem peelSlot (b l j : Nat) :
    slot (exchange b (b+l+1)) (mirror (b+1) l j) = mirror b (l+2) j := by
  simp only [slot, mirror]
  repeat' first | omega | split

theorem exactSources (b l n : Nat) (ok : b + l ≤ n) :
    sources (revSlots b l) n = some ((List.range n).map (mirror b l)) := by
  match l with
  | 0 =>
    have h : mirror b 0 = id := by funext j; simp [mirror]; omega
    simp [revSlots, sources, h]
  | 1 =>
    have h : mirror b 1 = id := by funext j; simp [mirror]; omega
    simp [revSlots, sources, h]
  | k+2 =>
    rw [peel, sources, ite_eq_left (by simp [need]; omega)]
    simp only [width, exactSources (b+1) k n (by omega), Option.map_some, List.map_map]
    exact congrArg some (List.map_congr_left (fun j _ => peelSlot b k j))
termination_by l

theorem short (b k n : Nat) (h : n < b+(k+2)) :
    sources (revSlots b (k+2)) n = none := by
  rw [peel, sources, ite_eq_right (by simp [need]; omega)]

def receipt (b l n g : Nat) : Nat × Nat × List Nat :=
  if g < 26 then (14,26,[26])
  else if b + l ≤ n then
    if g < 31 then (14,31,[31]) else (0,31,(List.range n).map (mirror b l))
  else if g < 76 then (14,76,[76]) else (2,76,[0])

theorem immediate (arg : Nat) :
    plan 0x5e arg = some (revSlots (arg%16) ((arg/16)%16 + 2)) := rfl

theorem complete (arg n g : Nat) :
    compound 0x5e arg n g = receipt (arg%16) ((arg/16)%16 + 2) n g := by
  unfold compound receipt
  rw [immediate]
  by_cases h : arg%16 + ((arg/16)%16 + 2) ≤ n
  · simp [baseGas, exactSources _ _ _ h, h]
  · simp [baseGas, short _ _ _ (Nat.lt_of_not_le h), h]

-- A vector indexed from the bottom uses [n-b-l,n-b).
theorem storage (b l n j : Nat) (h : b+l ≤ n) (valid : j < n) :
    mirror (n-b-l) l (n-1-j) = n-1-mirror b l j ∧ mirror b l j < n := by
  unfold mirror
  repeat' first | omega | split

theorem rustPair (b l n i : Nat) (h : b+l ≤ n) (p : i < l/2) :
    n-b-i-1 = n-1-(b+i) ∧ n-(b+l)+i = n-1-(b+l-1-i) ∧
    n-b-i-1 < n ∧ n-(b+l)+i < n ∧ n-(b+l)+i < n-b-i-1 := by omega

theorem instruction (i j n g : Nat) (hi : i < 16) (hj : j < 16) :
    compound 0x5e (16*i+j) n g = receipt j (i+2) n g := by
  rw [complete, show (16*i+j)%16 = j by omega, show (16*i+j)/16%16 = i by omega]

theorem arbitraryValues {α : Type} (values : Nat → α) (b l j : Nat) :
    values (mirror b l (mirror b l j)) = values j := by rw [involution]

end Reflection

namespace Segment
def rawMeter (base g f : Nat) :=
  if g < base then (14,base)
  else
    let used := base + if f = 0 then 5 else 50
    if g < used then (14,used) else (f,used)
def hi (arg : Nat) := (arg >>> 4) &&& 15
def lo (arg : Nat) := arg &&& 15
def segment {α : Type} (xs : List α) (b l : Nat) :=
  xs.take b ++ (((xs.drop b).take l).reverse ++ xs.drop (b+l))
def forward (arg n g : Nat) : Nat × Nat × List Nat :=
  let y := hi arg
  let z := lo arg
  let slots := List.range n
  let fault := if y+z+2 > n then 2 else 0
  let post := if fault = 0 then segment slots z (y+2) else slots
  let code := (rawMeter 26 g fault).1
  let gas := (rawMeter 26 g fault).2
  (code, gas, if code ≠ 0 then [if code = 14 then gas else 0] else post)
end Segment

namespace Segment
open Reflection
theorem fields (arg : Nat) : lo arg = arg % 16 ∧ hi arg = (arg/16)%16 := by
  have mask : ∀ x, x &&& 15 = x % 16 := fun x => Nat.and_two_pow_sub_one_eq_mod x 4
  simp only [lo, hi, mask, Nat.shiftRight_eq_div_pow, show (2:Nat)^4 = 16 by decide]
  constructor <;> trivial

theorem inverse (arg : Nat) (byte : arg < 256) :
    16 * (hi arg) + lo arg = arg ∧ hi arg < 16 ∧ lo arg < 16 := by
  rw [(fields arg).1,(fields arg).2]
  omega

theorem segmentSize {α : Type} (xs : List α) (b l : Nat) (ok : b+l ≤ xs.length) :
    (segment xs b l).length = xs.length := by
  simp [segment]
  omega

theorem segmentRead {α : Type} (xs : List α) (b l j : Nat)
    (ok : b+l ≤ xs.length) (valid : j < xs.length) :
    (segment xs b l)[j]'(by rw [segmentSize xs b l ok]; exact valid) =
    xs[mirror b l j]'((storage _ _ _ _ ok valid).2) := by
  unfold segment
  have left : (xs.take b).length = b := by simp; omega
  have mid : ((xs.drop b).take l).length = l := by simp; omega
  by_cases h : j < b
  · rw [List.getElem_append_left (by omega), List.getElem_take]
    congr 1
    unfold mirror; split <;> omega
  · rw [List.getElem_append_right (by omega)]
    by_cases h' : j < b+l
    · rw [List.getElem_append_left (by rw [List.length_reverse]; omega),
          List.getElem_reverse, List.getElem_take, List.getElem_drop]
      congr 1
      unfold mirror; split <;> omega
    · rw [List.getElem_append_right (by rw [List.length_reverse]; omega), List.getElem_drop]
      congr 1
      rw [List.length_reverse]
      unfold mirror; split <;> omega

theorem rangeReverse (n b l : Nat) (h : b+l ≤ n) :
    segment (List.range n) b l = (List.range n).map (mirror b l) := by
  have h' : b+l ≤ (List.range n).length := by simpa
  apply List.ext_getElem
  · rw [segmentSize _ _ _ h', List.length_map]
  intro j hj hk
  rw [List.length_map] at hk
  rw [segmentRead _ _ _ _ h' hk, List.getElem_range, List.getElem_map, List.getElem_range]

theorem correspondence (arg n g : Nat) :
    forward arg n g = Machine.compound 0x5e arg n g := by
  rw [complete]
  unfold forward receipt
  simp only [rawMeter,(fields arg).1,(fields arg).2]
  by_cases h : arg%16 + (arg/16%16+2) ≤ n
  · have ok : ¬ (arg/16%16+arg%16+2 > n) := by omega
    simp [ok,h,rangeReverse _ _ _ h]
    repeat' first | rfl | omega | split
  · have short : arg/16%16+arg%16+2 > n := by omega
    simp [short,h]
    repeat' first | rfl | omega | split

end Segment
