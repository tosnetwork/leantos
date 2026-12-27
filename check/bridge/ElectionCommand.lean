import UnsignedWord
import ElectionReference
open Elector
namespace ElectionCommand
def first (a b ta tb : Nat) := if a>b then 1 else if a=b ∧ ta<tb then 1 else 2
def pick (x y f : Nat) := if x<f ∧ y<f then 0 else if y>x then 2 else if x=0 then 0 else 1
def release (c d : Nat) (paid : Bool) := if d=1 ∨ paid=true ∨ c<20 then false else true
def step (p c d t u v : Nat) (s : Nat × Nat × Nat × Bool) :=
  if release c d s.2.2.2 then
    (s.1 + (u + bonus p u t), s.2.1 + (v + bonus p v t), p - bonus p u t - bonus p v t, true)
  else s

def finishRow (a b p c d n k t u : Nat) :=
  let v := t-u
  let f := step p c d t u v
  let q := f (f (a-u,b-v,0,false))
  [n,k,t,a-u,b-v,q.1,q.2.1,q.2.2.1]

def raw (a b ta tb g m h p c d : Nat) :=
  let k := first a b ta tb
  let x := if k=1 then a else b
  let y := if k=1 then b else a
  let hi := if x>100 then 100 else x
  let lo := if y>100 then 100 else y
  let cap := (if g>131072 then 131072 else g)*lo/65536
  let one := if hi≥5 then hi else 0
  let top := if hi<cap then hi else cap
  let two := if lo≥5 ∧ m=2 then top+lo else 0
  let n := pick one two h
  if n=0 then [0,0,0,0,0,0,0,0] else
  let t := if n=1 then one else two
  let low := if n=1 then 0 else lo
  finishRow a b p c d n k t (if k=1 then t-low else low)

theorem order (a b ta tb : Nat) :
    first a b ta tb = (if before a b ta tb then 1 else 2) := by
  simp only [first,before,decide_eq_true_eq]
  repeat' first | omega | split

theorem winner (x y f : Nat) : pick x y f = choose x y f := by
  unfold pick choose
  repeat' first | omega | split

def result (a b p c d n k t u : Nat) :=
  let v := t-u
  let r := lock ⟨a,0,0,[]⟩ a u
  let s := lock ⟨b,0,0,[]⟩ b v
  let due := decide (20 ≤ c ∧ d ≠ 1)
  let pay := fun z i => if due then exit z 1 i (bonus p i t) else z
  let ca := (pay (pay r u) u).credit
  let cb := (pay (pay s v) v).credit
  [n,k,t,r.credit,s.credit,ca,cb,if due then a+b+p-ca-cb else 0]

theorem twice (a b p c d n k t u : Nat) (ha : u ≤ a) (hb : t-u ≤ b) :
    finishRow a b p c d n k t u = result a b p c d n k t u := by
  by_cases h : 20 ≤ c ∧ d ≠ 1
  · have h' : ¬ c<20 := by omega
    simp [finishRow,result,step,release,h,h',lock,ha,hb,exit]
    omega
  · have h' : d=1 ∨ c<20 := by omega
    rcases h' with hd|hc
    · simp [finishRow,result,step,release,hd,lock,ha,hb]
    · simp [finishRow,result,step,release,h,hc,lock,ha,hb]

theorem limits (hi lo cap m h : Nat) (hl : lo ≤ hi) (hh : hi ≤ 100) :
    let x := if hi≥5 then hi else 0
    let y := if m=2 ∧ lo≥5 then lo + min hi cap else 0
    let n := choose x y h
    let t := max x y
    let low := if n=2 then lo else 0
    n≠0 → (if n=1 then x else y)=t ∧ (if n=1 then 0 else lo)=low ∧
    0<t ∧ t≤200 ∧ low≤lo ∧ low≤t ∧ t-low≤hi := by
  dsimp only
  unfold choose
  repeat' first | omega | split

theorem row (a b ta tb g m h p c d : Nat) :
    raw a b ta tb g m h p c d = elect a b ta tb g m h p c d := by
  let hi := min 100 (max a b)
  let lo := min 100 (min a b)
  let cap := min g 131072 * lo / 65536
  let x := if hi≥5 then hi else 0
  let y := if m=2 ∧ lo≥5 then lo + min hi cap else 0
  let n := choose x y h
  let t := max x y
  let low := if n=2 then lo else 0
  let k := if before a b ta tb then 1 else 2
  have hk : (k=1) ↔ before a b ta tb = true := by simp [k]
  have hh : (if k=1 then a else b) = max a b := by
    simp only [hk,before,decide_eq_true_eq]
    split <;> omega
  have hl : (if k=1 then b else a) = min a b := by
    simp only [hk,before,decide_eq_true_eq]
    split <;> omega
  have eh : (if max a b>100 then 100 else max a b) = hi := by unfold hi; split <;> omega
  have el : (if min a b>100 then 100 else min a b) = lo := by unfold lo; split <;> omega
  have eg : (if g>131072 then 131072 else g) = min g 131072 := by split <;> omega
  have ey : (if lo≥5 ∧ m=2 then (if hi<cap then hi else cap)+lo else 0) = y := by
    unfold y
    repeat' first | omega | split
  unfold k at hh hl
  unfold cap at ey
  simp only [raw,order,hh,hl,eh,el,eg,ey,winner]
  change (if n=0 then _ else finishRow a b p c d n k (if n=1 then x else y)
    (if k=1 then (if n=1 then x else y)-(if n=1 then 0 else lo) else (if n=1 then 0 else lo))) =
    (if n=0 then [0,0,0,0,0,0,0,0] else result a b p c d n k t (if before a b ta tb then t-low else low))
  split
  · rfl
  next hn =>
    obtain ⟨ht,hlow,_,_,hlo,hlt,hhi⟩ := limits hi lo cap m h
      (by unfold hi lo; omega) (by unfold hi; omega) hn
    change (if n=1 then x else y) = t at ht
    change (if n=1 then 0 else lo) = low at hlow
    simp only [ht,hlow,hk]
    change low ≤ lo at hlo
    change low ≤ t at hlt
    change t-low ≤ hi at hhi
    apply twice <;> split <;> simp only [before,decide_eq_true_eq] at * <;>
      unfold hi at hhi <;> unfold lo at hlo <;> omega

def valid (ta tb g m d : Nat) := decide
  (ta>0 ∧ tb>0 ∧ ta≤2147483648 ∧ tb≤2147483648 ∧ m>0 ∧ m≤2 ∧ g≥65536 ∧ d≤1)

def drive (xs : List Nat) : Option (List Nat) :=
  match xs with
  | a::b::ta::tb::g::m::h::p::c::d::_ =>
    if (xs.take 10).all (· < 4294967296) && valid ta tb g m d then
      some (raw a b ta tb g m h p c d)
    else none
  | _ => none

theorem short (xs : List Nat) (hs : xs.length < 10) : drive xs = none := by
  unfold drive
  split
  · simp at hs; omega
  · rfl

theorem full (a b ta tb g m h p c d : Nat) (extra : List Nat) :
    drive (a::b::ta::tb::g::m::h::p::c::d::extra) =
    if a≤4294967295 ∧ b≤4294967295 ∧ 1≤ta ∧ ta≤2147483648 ∧ 1≤tb ∧ tb≤2147483648 ∧
       65536≤g ∧ g≤4294967295 ∧ (m=1 ∨ m=2) ∧ h≤4294967295 ∧ p≤4294967295 ∧
       c≤4294967295 ∧ (d=0 ∨ d=1) then some (elect a b ta tb g m h p c d) else none := by
  simp [drive,valid,row]
  split <;> split <;> first | rfl | omega

theorem safe (a u v p t : Nat) (ha : a < 2^32) (hp : p < 2^32) (ht : 0<t)
    (hm : t≤200) (hu : u+v=t) (hz : u≤a) :
    p*u < 2^64 ∧ bonus p u t + bonus p v t ≤ p ∧ a-u+(u+bonus p u t) < 2^64 := by
  subst t
  have h := remainder p u v ht
  dsimp only at h
  have hz' := Nat.mul_le_mul_left p (show u ≤ 200 by omega)
  omega

-- The command consumes only the first ten arguments, even on a longer input.
def text (args : List String) : Option (List Nat) := do
  drive (← (args.take 10).mapM (UnsignedWord.read 32))

theorem words (args : List String) (ns : List Nat)
    (ok : UnsignedWord.tokens 32 (args.take 10) ns) : text args = drive ns := by
  simp [text,(UnsignedWord.tokensIff ..).mpr ok]

theorem rejectToken (args : List String) (s : String)
    (mem : s ∈ args.take 10) (bad : UnsignedWord.read 32 s = none) : text args = none := by
  simp [text,UnsignedWord.badToken mem bad]

theorem suffix (args extra : List String) (h : 10 ≤ args.length) :
    text (args ++ extra) = text args := by
  rw [text,text,List.take_append_of_le_length h]

#guard text ["1_0","60","1","2","65536","2","0","0","20","0"] == none
#guard (text ["+010","60","1","2","65536","2","0","0","20","0","1_0"]).isSome
end ElectionCommand
#print axioms ElectionCommand.order
#print axioms ElectionCommand.winner
#print axioms ElectionCommand.twice
#print axioms ElectionCommand.limits
#print axioms ElectionCommand.row
#print axioms ElectionCommand.short
#print axioms ElectionCommand.full
#print axioms ElectionCommand.safe
#print axioms ElectionCommand.words
#print axioms ElectionCommand.rejectToken
#print axioms ElectionCommand.suffix
