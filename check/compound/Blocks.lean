import Segments
namespace Blocks
open Machine Machine.Shuffle Reflection

def rotate (x y j : Nat) :=
  if j < x then y+j else if j < x+y then j-x else j

def skip (x y j : Nat) := if j < y then j else j+x

def swapPlan (x y : Nat) := revSlots 0 y ++ revSlots y x ++ revSlots 0 (x+y)
def dropPlan (x y : Nat) := (List.replicate x (removeSlot y)).flatten

theorem revCont (b l n : Nat) (ss : List Shuffle) (h : b + l ≤ n) :
    sources (revSlots b l ++ ss) n = (sources ss n).map (List.map (mirror b l)) := by
  match l with
  | 0 =>
    have id0 : mirror b 0 = id := by funext j; simp [mirror];omega
    simp [revSlots,id0]
  | 1 =>
    have id1 : mirror b 1 = id := by funext j; simp [mirror];omega
    simp [revSlots,id1]
  | l+2 =>
    rw [peel,List.cons_append,sources,ite_eq_left (by simp [need];omega)]
    simp only [width,revCont (b+1) l n ss (by omega),Option.map_map]
    have eq : List.map (slot (exchange b (b+l+1))) ∘ List.map (mirror (b+1) l) =
        List.map (mirror b (l+2)) := by
      funext xs
      simp only [Function.comp_apply,List.map_map]
      exact List.map_congr_left fun j _ => peelSlot b l j
    rw [eq]
termination_by l

theorem revNone (b l n : Nat) (ss : List Shuffle) (e : sources ss n = none) :
    sources (revSlots b l ++ ss) n = none := by
  unfold revSlots
  generalize List.range (l/2) = is
  induction is with
  | nil => exact e
  | cons i is ih => simp [sources,width,ih]

theorem rotateSlot (x y : Nat) :
    mirror 0 y ∘ mirror y x ∘ mirror 0 (x+y) = rotate x y := by
  funext j
  simp only [Function.comp_apply,mirror,rotate]
  repeat' first | omega | split

theorem swap (x y n : Nat) (hx : 0 < x) (hy : 0 < y) :
    sources (swapPlan x y) n =
      if x+y ≤ n then some ((List.range n).map (rotate x y)) else none := by
  unfold swapPlan
  rw [List.append_assoc]
  split
  · rw [revCont _ _ _ _ (by omega),revCont _ _ _ _ (by omega),exactSources _ _ _ (by omega)]
    simp only [Option.map_some,List.map_map,rotateSlot]
  · apply revNone;apply revNone
    have e := Reflection.short 0 (x+y-2) n (by omega)
    rwa [show x+y-2+2=x+y by omega] at e

theorem peelRemove (y : Nat) :
    removeSlot (y+1) = exchange y (y+1) :: removeSlot y := by
  simp [removeSlot,List.range_succ]

theorem removeCont (y n : Nat) (ss : List Shuffle) :
    sources (removeSlot y ++ ss) n =
      if y < n then (sources ss (n-1)).map (List.map (skip 1 y)) else none := by
  induction y with
  | zero =>
    have p : slot (pop 0) = skip 1 0 := by funext j; simp [slot,skip]
    simp [removeSlot,sources,need,width,p,Nat.lt_iff_add_one_le]
  | succ y ih =>
    rw [peelRemove,List.cons_append,sources]
    by_cases h : y+1 < n
    · rw [ite_eq_left (by simp [need];omega)]
      have e : slot (exchange y (y+1)) ∘ skip 1 y = skip 1 (y+1) := by
        funext j; simp only [slot,skip,Function.comp_apply]
        repeat' first | omega | split
      simp only [width,ih,ite_eq_left h,ite_eq_left (show y < n by omega)]
      cases sources ss (n-1) <;> simp [e]
    · simp [need,h,show ¬y+1+1 ≤ n by omega]

theorem skipMore (x y : Nat) : skip 1 y ∘ skip x y = skip (x+1) y := by
  funext j
  simp only [skip,Function.comp_apply]
  repeat' first | omega | split

theorem drop (x y n : Nat) :
    sources (dropPlan x y) n =
      if x = 0 ∨ x+y ≤ n then some ((List.range (n-x)).map (skip x y)) else none := by
  induction x generalizing n with
  | zero => simp [dropPlan,sources,show skip 0 y = id by funext j;simp [skip]]
  | succ x ih =>
    rw [show dropPlan (x+1) y = removeSlot y ++ dropPlan x y by
      simp [dropPlan,List.replicate_succ],removeCont,ih]
    rw [show n-1-x = n-(x+1) by omega]
    repeat' first | rfl | omega | split | simp only [Option.map_some,List.map_map,skipMore]
end Blocks

namespace Blocks
variable {α : Type}

def rotv (x y : Nat) (xs : List α) :=
  ((xs.drop y).take x ++ xs.take y) ++ xs.drop (y+x)

def eraseMany : Nat → Nat → List α → Option (List α)
  | 0,_,xs => some xs
  | x+1,y,xs => if y < xs.length then eraseMany x y (xs.eraseIdx y) else none

theorem rotatePieces (a b c : List α) :
    rotv b.length a.length (a ++ (b ++ c)) = b ++ a ++ c := by
  simp only [rotv,← List.drop_drop,List.drop_left,List.take_left]

theorem erasePieces (a b c : List α) :
    eraseMany b.length a.length (a ++ (b ++ c)) = some (a ++ c) := by
  induction b with
  | nil => rfl
  | cons h b ih =>
    rw [List.length_cons,eraseMany,ite_eq_left (by simp),List.eraseIdx_append]
    simpa using ih

theorem eraseShort (x y : Nat) (xs : List α) (pos : 0 < x) (short : xs.length < x+y) :
    eraseMany x y xs = none := by
  induction x generalizing xs with
  | zero => omega
  | succ x ih =>
    rw [eraseMany]
    split
    · rename_i h
      exact ih _ (by omega) (by rw [List.length_eraseIdx_of_lt h];omega)
    · rfl

theorem eraseSlice (x y : Nat) (xs : List α) (ok : x+y ≤ xs.length) :
    eraseMany x y xs = some (xs.take y ++ xs.drop (y+x)) := by
  have h := erasePieces (xs.take y) ((xs.drop y).take x) (xs.drop (y+x))
  rw [show ((xs.drop y).take x).length = x by simp;omega,
      show (xs.take y).length = y by simp;omega,← List.drop_drop,
      List.take_append_drop,List.take_append_drop,List.drop_drop] at h
  exact h

theorem dropTags (x y n : Nat) (pos : 0 < x) :
    eraseMany x y (List.range n) = Machine.sources (dropPlan x y) n := by
  rw [drop]
  by_cases ok : x+y ≤ n
  · rw [ite_eq_left (Or.inr ok),eraseSlice _ _ _ (by simpa)]
    apply congrArg some
    have ha : ((List.range n).take y).length = y := by simp;omega
    apply List.ext_getElem
    · simp;omega
    intro j hj hk
    rw [List.getElem_map,List.getElem_range]
    by_cases e : j < y
    · rw [List.getElem_append_left (by omega),List.getElem_take,List.getElem_range]
      simp [skip,e]
    · rw [List.getElem_append_right (by omega),List.getElem_drop,List.getElem_range]
      simp only [skip,ite_eq_right e];omega
  · rw [ite_eq_right (by omega),eraseShort _ _ _ pos (by simp;omega)]

theorem rotTags (x y n : Nat) (hx : 0 < x) (hy : 0 < y) :
    (if x+y ≤ n then some (rotv x y (List.range n)) else none) =
      Machine.sources (swapPlan x y) n := by
  rw [swap _ _ _ hx hy]
  split
  · apply congrArg some
    have ha : ((List.range n).take y).length = y := by simp;omega
    have hb : (((List.range n).drop y).take x).length = x := by simp;omega
    unfold rotv
    apply List.ext_getElem
    · simp;omega
    intro j hj hk
    rw [List.getElem_map,List.getElem_range]
    by_cases e : j < x+y
    · rw [List.getElem_append_left (by rw [List.length_append];omega)]
      by_cases f : j < x
      · rw [List.getElem_append_left (by omega),List.getElem_take,List.getElem_drop,List.getElem_range]
        simp [rotate,f]
      · rw [List.getElem_append_right (by omega),List.getElem_take,List.getElem_range]
        simp [rotate,f,e,hb]
    · rw [List.getElem_append_right (by rw [List.length_append];omega),
          List.getElem_drop,List.getElem_range,List.length_append]
      simp only [rotate,ite_eq_right e,ite_eq_right (show ¬j < x by omega)]
      omega
  · rfl

-- Storage order is bottom first. The removed vector is reversed by drain.rev().
def pushAll : List α → List α → List α
  | [], ys => ys
  | a::as, ys => pushAll as (ys ++ [a])

theorem pushOrder (xs ys : List α) : pushAll xs ys = ys ++ xs := by
  induction xs generalizing ys with
  | nil => simp [pushAll]
  | cons a xs ih => simp [pushAll,ih]

theorem storagePieces (a b c : List α) :
    ((a ++ (b ++ c)).reverse = c.reverse ++ b.reverse ++ a.reverse) ∧
    ((rotv b.length a.length (a ++ (b ++ c))).reverse = c.reverse ++ a.reverse ++ b.reverse) ∧
    ((rotv b.length a.length (a ++ (b ++ c))).reverse =
      pushAll b.reverse.reverse.reverse (c.reverse ++ a.reverse)) ∧
    ((eraseMany b.length a.length (a ++ (b ++ c))).map List.reverse =
      some (c.reverse ++ a.reverse)) := by
  simp [erasePieces,rotatePieces,pushOrder]

end Blocks

namespace Blocks
def hi (arg : Nat) := (arg >>> 4) &&& 15
def lo (arg : Nat) := arg &&& 15
def driverSwap (y z n : Nat) :=
  if y+z+2 > n then none
  else some (rotv (y+1) (z+1) (List.range n))
def driverDrop (y z n : Nat) := eraseMany y z (List.range n)
def meter (g f : Nat) :=
  if g < 26 then (14,26)
  else
    let used := 26 + if f = 0 then 5 else 50
    if g < used then (14,used) else (f,used)
def finish (g : Nat) (xs : Option (List Nat)) :=
  let (code,gas) := meter g (if xs.isSome then 0 else 2)
  (code,gas,if code ≠ 0 then [if code = 14 then gas else 0] else xs.getD [])
end Blocks

namespace Blocks

abbrev Receipt := Nat × Nat × List Nat

theorem fields (a : Nat) : hi a = a/16%16 ∧ lo a = a%16 := by
  have h : ∀ x, x &&& 15 = x % 16 := fun x => Nat.and_two_pow_sub_one_eq_mod x 4
  simp only [hi,lo,h,Nat.shiftRight_eq_div_pow,show (2:Nat)^4 = 16 by decide]
  constructor <;> trivial

theorem decode (a : Nat) (small : a < 256) :
    16 * hi a + lo a = a ∧ (16 ≤ a ↔ 0 < hi a) ∧ hi a < 16 ∧ lo a < 16 := by
  rw [(fields a).1,(fields a).2]; omega

theorem forwardSwap (y z n : Nat) :
    driverSwap y z n = Machine.sources (swapPlan (y+1) (z+1)) n := by
  rw [← rotTags _ _ _ (by omega) (by omega)]
  unfold driverSwap
  split <;> split <;> first | rfl | omega

theorem forwardDrop (y z n : Nat) (valid : 0 < y) :
    driverDrop y z n = Machine.sources (dropPlan y z) n := dropTags _ _ _ valid

theorem price (op arg g n : Nat) (ss : List Machine.Shuffle)
    (cost : Machine.baseGas op = 26) (valid : Machine.plan op arg = some ss) :
    finish g (Machine.sources ss n) = Machine.compound op arg n g := by
  unfold Machine.compound
  rw [valid,cost]
  cases h : Machine.sources ss n <;> simp [finish,meter,h]
  all_goals repeat' first | rfl | split | omega

theorem swapReceipt (arg g n : Nat) :
    finish g (driverSwap (hi arg) (lo arg) n) = Machine.compound 0x55 arg n g := by
  rw [forwardSwap]
  apply price _ _ _ _ _ rfl
  rw [(fields arg).1,(fields arg).2]
  unfold swapPlan
  rw [show arg / 16 % 16 + 1 + (arg % 16 + 1) = arg / 16 % 16 + arg % 16 + 2 by omega]
  rfl

theorem dropReceipt (arg g n : Nat) (valid : 16 ≤ arg) (small : arg < 256) :
    finish g (driverDrop (hi arg) (lo arg) n) = Machine.compound 0x6c arg n g := by
  have h := (decode arg small).2.1.mp valid
  rw [forwardDrop _ _ _ h]
  apply price _ _ _ _ _ rfl
  rw [(fields arg).1] at h
  simp [Machine.plan,(fields arg).1,(fields arg).2,h,dropPlan]

end Blocks
