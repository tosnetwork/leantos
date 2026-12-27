import CommandBase
namespace DynamicCommand
open Compound.Mutable (Slots atSlot)
open Machine.Dynamic

def pull : Nat → Nat → Slots → Slots
  | 0, _, xs => xs
  | n+1, i, xs => pull n (i+1) (atSlot xs i :: xs.eraseIdx i)

theorem removeOne (a : Slots) (b : Nat) (c : Slots) :
    atSlot (a ++ b::c) a.length = b ∧
    (a ++ b::c).eraseIdx a.length = a ++ c := by
  simp [atSlot,List.eraseIdx_append_of_length_le]

theorem pullExact (a b c : Slots) :
    pull b.length a.length (a ++ b ++ c) = b.reverse ++ a ++ c := by
  induction b generalizing a with
  | nil => simp [pull]
  | cons v vs ih =>
    have first := removeOne a v (vs ++ c)
    rw [List.length_cons,pull,List.append_assoc,List.cons_append,first.1,first.2]
    simpa [List.append_assoc] using ih (v::a)

theorem prefixReverse (xs ys : Slots) :
    Segment.segment (xs.reverse ++ ys) 0 xs.length = xs ++ ys := by
  have eq : xs.length = xs.reverse.length := by simp
  unfold Segment.segment
  rw [eq]
  simp

theorem blocks (xs : Slots) (x y : Nat) (h : x+y ≤ xs.length) :
    Segment.segment (pull x y xs) 0 x = move id 99 x y xs := by
  let a := xs.take y
  let b := (xs.drop y).take x
  let c := xs.drop (x+y)
  have ha : a.length = y := by simp [a];omega
  have hb : b.length = x := by simp [b];omega
  have e : a ++ b ++ c = xs := by
    unfold a b c
    rw [←List.take_add,Nat.add_comm y x,List.take_append_drop]
  have p := pullExact a b c
  rw [ha,hb,e,List.append_assoc] at p
  rw [p,←hb,prefixReverse,hb,←List.append_assoc] <;> rfl

theorem insertExact (xs : Slots) (v i : Nat) (h : i ≤ xs.length) :
    xs.insertIdx i v = xs.take i ++ v :: xs.drop i := by
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    cases xs with
    | nil => simp at h
    | cons a xs => simp [ih xs (by simpa using h)]

def trim : Nat → Slots → Slots
  | 0,xs => xs
  | i+1,xs => trim i xs.dropLast

theorem trimExact (xs : Slots) (n : Nat) :
    trim n xs = xs.take (xs.length-n) := by
  induction n generalizing xs with
  | zero => simp [trim]
  | succ i ih =>
    rw [trim,ih,List.length_dropLast,List.dropLast_eq_take,List.take_take]
    congr 1
    omega

def lose : Nat → Slots → Slots
  | 0,xs => xs
  | i+1,xs => lose i (xs.eraseIdx 0)

theorem loseExact (xs : Slots) (n : Nat) : lose n xs = xs.drop n := by
  induction n generalizing xs with
  | zero => simp [lose]
  | succ i ih => simp [lose,ih]
def vector (op x y : Nat) (xs : Slots) : Slots :=
  match op with
  | 96 => atSlot xs x :: xs
  | 97 => atSlot xs x :: xs.eraseIdx x
  | 98 => (xs.eraseIdx 0).insertIdx x (atSlot xs 0)
  | 99 => Segment.segment (pull x y xs) 0 x
  | 100 => Segment.segment xs y x
  | 101 => lose x xs
  | 103 => (Compound.Mutable.swap (0,xs) 0 x).2
  | 104 => xs.length :: xs
  | 105 => xs
  | 106 => trim (xs.length-x) xs
  | 107 => lose (xs.length-x) xs
  | _ => []
def checkArg (x : Nat) := if x = 2147483646 then 7 else if x ≥ 1073741824 then 5 else 0
def checkRoom (n x y : Nat) := if x + y > n then 2 else 0
def rawFault (op n x y m : Nat) :=
  let pair := op = 99 ∨ op = 100
  if op ≠ 104 then
    let f := if m ≠ 0 then 2 else 0
    let f := if f = 0 ∧ pair then checkArg y else f
    let f := if f = 0 then checkArg x else f
    if f = 0 then
      let extra := if pair then y else if op ≤ 98 ∨ op = 103 then 1 else 0
      checkRoom n x extra
    else f
  else 0

def receipt (op n x y m g : Nat) : Compound.Receipt :=
  let (code,gas) := Segment.rawMeter 18 g (rawFault op n x y m)
  (code,gas,if code ≠ 0 then [if code = 14 then gas else 0] else vector op x y (List.range n))

theorem first (xs : Slots) (x : Nat) (h : x < xs.length) :
    (xs.drop x).take 1 = [atSlot xs x] := by
  rw [List.take_one,List.head?_drop,List.getElem?_eq_getElem h]
  simp [atSlot,List.getElem?_eq_getElem h]

theorem rollback (xs : Slots) (x y : Nat) (h : x < xs.length) :
    vector 98 x y xs = move id 98 x y xs := by
  cases xs with
  | nil => simp at h
  | cons v vs =>
    simp only [List.length_cons] at h
    simp [vector,move,insertExact vs v x (by omega),atSlot]

theorem swapValues (xs : Slots) (x y : Nat) (h : x < xs.length) :
    vector 103 x y xs = move id 103 x y xs := by
  let f := atSlot xs
  have e : xs = Compound.Mutable.slots xs.length f := Compound.Mutable.repr _ _ _ rfl (fun i _ => rfl)
  have b := Compound.Mutable.swapExact xs.length 0 x f (by omega) h
  rw [←e] at b
  rw [vector,b]
  apply Eq.symm
  apply Compound.Mutable.repr
  · simpa [width] using movedSize id xs 103 x y (by unfold supported;decide) (by simp [need];omega)
  intro i hi
  have z : move id 103 x y xs = move id 103 x 0 xs := rfl
  rw [z,atSlot,exchanged id xs x i h,Ordinary.effect]
  simp [slot,Machine.slot,f,atSlot]

theorem vectorExact (op x y : Nat) (xs : Slots) (s : supported op) (h : need op x y ≤ xs.length) :
    vector op x y xs = move id op x y xs := by
  unfold supported at s
  have cases : op = 96 ∨ op = 97 ∨ op = 98 ∨ op = 99 ∨ op = 100 ∨ op = 101 ∨
      op = 103 ∨ op = 104 ∨ op = 105 ∨ op = 106 ∨ op = 107 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [need] at h
  · simp [vector,move,first xs x (by omega)]
  · simp [vector,move,first xs x (by omega),List.eraseIdx_eq_take_drop_succ]
  · exact rollback xs x y (by omega)
  · exact blocks xs x y h
  · simp [vector,move,Segment.segment,List.append_assoc,Nat.add_comm]
  · exact loseExact xs x
  · exact swapValues xs x y (by omega)
  · rfl
  · rfl
  · simp [vector,move,trimExact,Nat.sub_sub_self h]
  · exact loseExact _ _

theorem faultExact (op n x y m : Nat) :
    rawFault op n x y m = fault op n x y m := by
  have e : checkArg = operand := rfl
  simp only [rawFault,fault,e,checkRoom,need]
  grind

theorem roomSafe (op x y : Nat)
    (good : ((op = 99 ∨ op = 100) → checkArg y = 0) ∧ checkArg x = 0) :
    let extra := if op = 99 ∨ op = 100 then y else if op ≤ 98 ∨ op = 103 then 1 else 0
    x < 2^30 ∧ extra < 2^30 ∧ x+extra < 2^32 := by
  have e : checkArg = operand := rfl
  simp only [e,operandOk] at good
  dsimp
  split <;> first | omega | split <;> omega

theorem receiptExact (op n x y m g : Nat) (s : supported op) :
    receipt op n x y m g = run op n x y m g := by
  rw [receipt,faultExact]
  by_cases ok : fault op n x y m = 0
  · have h := enough _ _ _ _ _ ok
    have v := vectorExact op x y (List.range n) s (by simpa)
    rw [positionLabels _ _ _ _ s h] at v
    by_cases lo : g < 18 <;> by_cases med : g < 23 <;>
      simp [Segment.rawMeter,run,ok,lo,med,v,tags]
  · have small : fault op n x y m ≠ 14 := by unfold fault operand;grind
    by_cases lo : g < 18 <;> by_cases med : g < 68 <;>
      simp [Segment.rawMeter,run,ok,lo,med,small]

theorem lengthBound (op n x y m g : Nat) (s : supported op) (bound : n ≤ 255) :
    (receipt op n x y m g).2.2.length ≤ 256 := by
  rw [receiptExact _ _ _ _ _ _ s]
  by_cases ok : fault op n x y m = 0
  · have h := enough _ _ _ _ _ ok
    have w : width op n x ≤ 256 := by
      unfold need at h
      unfold supported at s
      unfold width
      grind
    by_cases a : g < 18 <;> by_cases b : g < 23 <;> simp [run,ok,a,b,w]
  · by_cases a : g < 18 <;> by_cases b : g < 68 <;> simp [run,ok,a,b]

theorem keyBound (op n x y m g k i : Nat) (s : supported op) (d : n ≤ 255)
    (fit : k*1000+256 < 2^64)
    (index : i < (Compound.wire k (receipt op n x y m g)).length) :
    1000*k+i < 2^64 := by
  have h := lengthBound op n x y m g s d
  simp [Compound.wire] at index
  omega

abbrev Packet := List (Nat × Nat)
inductive Status where
  | complete
  | outside
  | refused
  deriving BEq, Repr
abbrev Report := Status × Packet

def row (raw : Bool) (k op n arg g : Nat) : Packet :=
  Compound.wire k (if raw then Compound.Mutable.receipt op arg n g else Machine.compound op arg n g)
def known (op : Nat) := decide (96 ≤ op ∧ op ≤ 107 ∧ op ≠ 102)

def entry (raw : Bool) (k index n x y m g : Nat) : Option Packet :=
  if index < 768 then
    if index ≥ 512 ∧ Compound.accepts (index-512) x ∧ k*1000+271 < 2^64 then
      some (row raw k (index-512) n x g)
    else none
  else if known (index-768) ∧ k*1000+256 < 2^64 then
    some (Compound.wire k (if raw then receipt (index-768) n x y m g else run (index-768) n x y m g))
  else none

theorem entryExact : entry true = entry false := by
  funext k index n x y m g
  unfold entry
  split
  · split
    · rename_i h
      simp [row,Compound.Mutable.compoundExact _ _ _ _ h.2.1]
    · rfl
  · split
    · rename_i h
      have ok : supported (index-768) := by simpa [known,supported] using h.1
      simp [receiptExact _ _ _ _ _ _ ok]
    · rfl

def stream (raw : Bool) : List Nat → Report
  | [] => (.complete,[])
  | k::idx::n::x::y::m::g::xs =>
    if idx < 512 ∨ idx ≥ 1024 then (.outside,[])
    else if k ≥ 2^64 ∨ x ≥ 2^32 ∨ y ≥ 2^32 ∨ m ≥ 2^32 ∨ g ≥ 2^32 ∨
      (if idx < 768 then (n > 256 ∨ x > 65535) else n > 255) then (.refused,[])
    else
      match entry raw k idx n x y m g with
      | none => (.outside,[])
      | some rows =>
        let rest := stream raw xs
        (rest.1,rows ++ rest.2)
  | _ => (.refused,[])

theorem allTokens (xs : List Nat) : stream true xs = stream false xs := by
  induction xs using stream.induct true with
  | case1 => rfl
  | case6 t h1 h2 => rw [stream.eq_3,stream.eq_3] <;> assumption
  | case5 k idx n x y m g xs a b v h ih =>
    rw [stream,stream]
    simp only [a,b,↓reduceIte,←entryExact,h,ih]
  | case2 k idx n x y m g xs a => simp only [stream,a,↓reduceIte]
  | case3 k idx n x y m g xs a b => simp only [stream,a,b,↓reduceIte]
  | case4 k idx n x y m g xs a b h => simp only [stream,a,b,↓reduceIte,←entryExact,h]

theorem retained (k op n x y m g : Nat) (s : supported op) (depth : n ≤ 255)
    (hx : x < 2^32) (hy : y < 2^32) (hm : m < 2^32) (hg : g < 2^32)
    (fit : k*1000+256 < 2^64) (xs : List Nat) :
    stream true (k::(op+768)::n::x::y::m::g::xs) =
      ((stream false xs).1, Compound.wire k (run op n x y m g) ++ (stream false xs).2) := by
  have yes : known op = true := decide_eq_true s
  unfold supported at s
  rw [allTokens,stream]
  split
  · omega
  have h : ¬ op+768 < 768 := by omega
  simp only [h,↓reduceIte]
  split
  · omega
  simp [entry,yes,fit,h]
end DynamicCommand
