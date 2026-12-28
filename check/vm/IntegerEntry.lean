import IntegerPriority

namespace Machine.IntegerEntry
open IntegerStore IntegerPriority

inductive Arg where
  | number (x : Int)
  | nan
  | builder (used : Nat)
  | other
  deriving DecidableEq

-- Stack top is first. Only the dynamic-width family CF00 through CF07.
def operands (first q rev s : Bool) (w : Nat) (a b : Arg) : Output :=
  let store := if first then valueFirst else write
  match (if rev then a else b), (if rev then b else a) with
  | .number x, .builder n => store q rev false s false n w x
  | .nan, .builder n => store q rev false s true n w 0
  | _, _ => (7,[0])

def limit (s : Bool) : Int := if s then 257 else 256

def enter (first q rev s : Bool) : List Arg → Output
  | top :: a :: b :: _ =>
    match top with
    | .number w =>
      if 0 ≤ w ∧ w ≤ limit s then operands first q rev s w.toNat a b else (5,[0])
    | .nan => (5,[0])
    | _ => (7,[0])
  | _ => (2,[0])

variable (first q rev s : Bool) (a b : Arg) (tail : List Arg)

theorem short (xs : List Arg) (h : xs.length < 3) :
    enter first q rev s xs = (2,[0]) := by
  match xs with
  | [] | [_] | [_,_] => rfl
  | _ :: _ :: _ :: _ => simp at h; omega

theorem rangeFirst (w : Int) (h : w < 0 ∨ limit s < w) :
    enter first q rev s (.number w :: a :: b :: tail) = (5,[0]) := by
  simp [enter,show ¬(0 ≤ w ∧ w ≤ limit s) by omega]

theorem nanWidth :
    enter first q rev s (.nan :: a :: b :: tail) = (5,[0]) := by rfl

theorem tailIndependent (top : Arg) :
    enter first q rev s (top :: a :: b :: tail) =
      enter first q rev s (top :: a :: b :: []) := by rfl

theorem status (xs : List Arg) :
    (enter false q rev s xs).1 = 0 ↔ (enter true q rev s xs).1 = 0 := by
  match xs with
  | [] | [_] | [_,_] => rfl
  | top :: x :: y :: rest =>
    cases top <;> simp only [enter]
    split
    · unfold operands
      cases rev <;> cases x <;> cases y <;> simp [sameSuccess]
    · rfl

#guard enter true true false true [.nan] = (2,[0])
#guard enter false true false false [.number 257,.other,.other] = (5,[0])
#guard enter true true true true [.number 257,.other,.other] = (7,[0])
#guard enter false false true false [.number 1,.number 0,.builder 0] = (0,[0,0])
#guard enter true true false false [.number 1,.builder 0,.nan] = (0,[1,0,1])

#print axioms short
#print axioms rangeFirst
#print axioms nanWidth
#print axioms tailIndependent
#print axioms status
end Machine.IntegerEntry
