import IntegerDispatch
import IntegerEntry

namespace Machine.IntegerStack
open IntegerEntry IntegerDispatch IntegerPriority

-- The summary is for the store instruction only. Its tags do not
-- describe the cost of constructing an arbitrary stack.
structure Input where
  tag : Nat
  used : Nat
  size : Nat
  value : Int

def encodeWidth (s : Bool) : Arg → Nat
  | .number w => if 0 ≤ w ∧ w ≤ limit s then w.toNat + 2 else 1
  | .nan => 1
  | _ => 0

def pair (t : Nat) : Arg → Arg → Input
  | .number x, .builder n => ⟨2,n,t,x⟩
  | .nan, .builder n => ⟨5,n,t,0⟩
  | _, _ => ⟨3,0,t,0⟩

def summarize (k : Nat) : List Arg → Input
  | w :: a :: b :: _ =>
    pair (encodeWidth (signed k) w) (if rev k then a else b) (if rev k then b else a)
  | _ => ⟨0,0,0,0⟩

def evalInput (first : Bool) (k : Nat) (i : Input) :=
  if first then alternative k i.tag i.used i.size i.value
  else IntegerStore.step k i.tag i.used i.size i.value

variable (first : Bool) (k : Nat)

theorem widthBound (w : Int) (h : 0 ≤ w ∧ w ≤ limit (signed k)) :
    2 ≤ w.toNat + 2 ∧ w.toNat + 2 ≤ 259 - k%2 := by
  simp [limit,signed] at h
  split at h <;> omega

theorem validPair (hk : k < 8) (w : Nat) (hw : w+2 ≤ 259-k%2) (x b : Arg) :
    evalInput first k (pair (w+2) x b) =
      operands first (quiet k) (rev k) (signed k) w (if rev k then x else b) (if rev k then b else x) := by
  have ht : w+2 ≠ 261 := by omega
  have h : ¬(w+2 < 2 ∨ w+2 > 259-k%2) := by omega
  unfold rev
  cases hr : decide (k < 16 ∧ k%4 ≥ 2) <;> cases x <;> cases b <;> cases first <;>
    simp [evalInput,pair,alternative,ready,IntegerStore.step,operands,hk,ht,h,
      IntegerStore.width,show ¬(40 ≤ k ∧ k ≤ 43) by omega,quiet,hr,little,signed,rev]

theorem invalidPair (hk : k < 8) (t : Nat) (ht : t < 2) (x b : Arg) :
    evalInput first k (pair t x b) = (if t = 0 then 7 else 5,[0]) := by
  have : t = 0 ∨ t = 1 := by omega
  rcases this with rfl | rfl <;> cases first <;> cases x <;> cases b <;>
    simp [evalInput,pair,alternative,ready,IntegerStore.step,hk]

theorem correspondence (hk : k < 8) (xs : List Arg) :
    evalInput first k (summarize k xs) =
      enter first (quiet k) (rev k) (signed k) xs := by
  match xs with
  | [] | [_] | [_,_] => cases first <;>
      simp [evalInput,summarize,alternative,ready,IntegerStore.step,enter]
  | top :: a :: b :: tail =>
    cases top with
    | number w =>
      simp only [summarize,encodeWidth,enter]
      split
      · rename_i h
        rw [validPair first k hk w.toNat (widthBound k w h).2]
        cases rev k <;> rfl
      · exact invalidPair first k hk 1 (by decide) _ _
    | nan => exact invalidPair first k hk 1 (by decide) _ _
    | builder _ | other => exact invalidPair first k hk 0 (by decide) _ _

theorem metered (hk : k < 8) (xs : List Arg) (g : Nat) (cost : List Nat) :
    report g cost (evalInput false k (summarize k xs)) ≠
      report g cost (evalInput true k (summarize k xs)) ↔
    enter false (quiet k) (rev k) (signed k) xs ≠ enter true (quiet k) (rev k) (signed k) xs ∧
      cost.sum + (if (enter true (quiet k) (rev k) (signed k) xs).1 = 0 then 5 else 50) ≤ g := by
  rw [correspondence false k hk,correspondence true k hk]
  exact visible _ _ _ _ (IntegerEntry.status ..)

#guard (summarize 1 [.number 257,.builder 0,.number 0]).size = 1
#guard (summarize 0 [.number 257,.builder 0,.number 0]).size = 259
#guard (summarize 2 [.number 2,.nan,.builder 1,.other]).tag = 5
#guard (summarize 0 [.number 2,.nan,.builder 1]).tag = 3
#guard evalInput true 0 (summarize 0 [.other,.nan]) = (2,[0])
#guard evalInput false 3 (summarize 3 [.nan,.other,.other]) = (5,[0])

#print axioms widthBound
#print axioms validPair
#print axioms invalidPair
#print axioms correspondence
#print axioms metered
end Machine.IntegerStack
