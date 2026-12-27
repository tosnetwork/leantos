import Machine
import PageRows

namespace PrefixTable

def first (byte : Nat) : Nat :=
  (rows.takeWhile (fun e => e.stop ≤ byte*65536)).length

def candidates (byte : Nat) :=
  let i := first byte
  let j := min (first (byte+1) + 1) rows.length
  (rows.drop i).take (j-i)

def find (word : Nat) : Option Entry :=
  let block := candidates (word / 65536 % 256)
  let n := (block.takeWhile (fun e => e.start ≤ word)).length
  block[n-1]?

set_option maxRecDepth 8192 in
theorem bucket : candidates 255 =
    [⟨0xff0000,0xfff000,true,16,0⟩,⟨0xfff000,0xfff100,true,16,0⟩,
     ⟨0xfff100,0x1000000,true,16,0⟩] := by decide +kernel

def last : Entry := ⟨0xfff100,0x1000000,true,16,0⟩

theorem ffLookup (word : Nat) (lo : 0xff0000 ≤ word) (hi : word < 0x1000000) :
    find word = if word < 0xfff000 then some ⟨0xff0000,0xfff000,true,16,0⟩
      else if word < 0xfff100 then some ⟨0xfff000,0xfff100,true,16,0⟩ else some last := by
  have byte : word / 65536 % 256 = 255 := by omega
  unfold find
  rw [byte,bucket]
  by_cases low : word < 0xfff000
  · simp [List.takeWhile,lo,low,show ¬0xfff000 ≤ word by omega]
  by_cases mid : word < 0xfff100
  · simp [List.takeWhile,lo,low,mid,show 0xfff000 ≤ word by omega,show ¬0xfff100 ≤ word by omega]
  simp [List.takeWhile,lo,low,mid,show 0xfff000 ≤ word by omega,show 0xfff100 ≤ word by omega,last]

def fetch (word version available : Nat) := do
  let e ← find word
  return Machine.decode e.assigned e.since version e.bits available

end PrefixTable

namespace SelectPage
open PrefixTable Machine

inductive Input where
  | empty
  | number (i : Int)
  | other
  | prepNan

def tag : Input → Nat
  | .empty => 0
  | .number i => if i < -32768 ∨ 32767 < i then 2 else 1
  | .other => 3
  | .prepNan => 4

def arg : Input → Nat
  | .number i => if i < -32768 ∨ 32767 < i then 0 else (i+32768).toNat
  | _ => 0

def error : Input → Nat
  | .empty => 2
  | .number i => if i < -32768 ∨ 32767 < i then 5 else if i = 0 then 0 else 6
  | .other => 7
  | .prepNan => 5

def action (word : Nat) (a : Input) : Option (Nat × Nat × Nat) := do
  let e ← find word
  if e.start = 0xfff000 then return (496,tag a,arg a)
  if e.start = 0xff0000 || e.start = 0xfff100 then return (256 + word / 256 % 256,0,0)
  none

theorem choose (word : Nat) (a : Input) (lo : 0xff0000 ≤ word) (hi : word < 0x1000000) :
    action word a = some (if word / 256 % 256 = 240 then (496,tag a,arg a)
      else (256+word / 256 % 256,0,0)) := by
  unfold action
  rw [ffLookup word lo hi]
  by_cases l : word < 0xfff000
  · simp [l,show word / 256 % 256 ≠ 240 by omega]
  by_cases t : word < 0xfff100
  · simp [l,t,show word / 256 % 256 = 240 by omega]
  simp [l,t,last,show word / 256 % 256 ≠ 240 by omega]

theorem cost (word v n : Nat) (lo : 0xff0000 ≤ word) (hi : word < 0x1000000) :
    fetch word v n = some (26,decide (16 ≤ n)) := by
  unfold fetch
  rw [ffLookup word lo hi]
  split
  · simp [decode]
  split <;> simp [decode,last]

theorem stack (a : Input) : Page.fault 496 (tag a) (arg a) = error a := by
  cases a with
  | number i =>
    by_cases h : i < -32768 ∨ 32767 < i
    · simp [tag,error,h,Page.outside]
    simp [tag,error,h,arg,Page.fault,Page.stackPage]
    split <;> split <;> omega
  | _ => rfl

def result (b : Nat) (a : Input) :=
  if b = 240 then error a else if b = 0 then 0 else 6

end SelectPage

#print axioms PrefixTable.bucket
#print axioms PrefixTable.ffLookup
#print axioms SelectPage.choose
#print axioms SelectPage.cost
#print axioms SelectPage.stack

namespace PageChain
open PrefixTable SelectPage
abbrev Stack := List (Option Int)
abbrev Receipt := Nat × Nat × Stack

def top : Stack → Input
  | [] => .empty
  | none::_ => .other
  | some i::_ => .number i

def word (a b : Nat) (more : List Nat) := (a*256+b)*256+(more.headD 0)%256

inductive Step where
  | page (code : Nat) (stack : Stack)
  | done (code : Nat)
  deriving BEq

def takeStep (v a b : Nat) (more : List Nat) (s : Stack) : Option Step := do
  let w := word a b more
  let some (26,true) := fetch w v (if more = [] then 16 else 24) | none
  if a = 0xff then
    let (op,t,x) ← action w (top s)
    return .page (Machine.Page.fault op t x) (if op = 496 then s.drop 1 else s)
  if a = 0xdb ∧ (b = 48 ∨ b = 49) then return .done (b-48)
  none

theorem pageStep (v b : Nat) (more : List Nat) (s : Stack) (fit : b < 256) :
    takeStep v 255 b more s =
      some (.page (result b (top s)) (if b = 240 then s.drop 1 else s)) := by
  have lo : 0xff0000 ≤ word 255 b more := by unfold word;omega
  have hi : word 255 b more < 0x1000000 := by unfold word;omega
  have e : word 255 b more / 256 % 256 = b := by unfold word;omega
  simp only [takeStep]
  rw [cost _ _ _ lo hi,choose _ _ lo hi,e]
  by_cases h : b = 240
  · subst b; cases more <;> simp [result,stack]
  · cases more <;> simp [result,h,Machine.Page.direct b fit h,show 256+b ≠ 496 by omega]

set_option maxRecDepth 8192 in
theorem db : candidates 219 = [
    ⟨0xdb0000,0xdb1000,true,16,0⟩,
    ⟨0xdb1000,0xdb2000,true,16,0⟩,
    ⟨0xdb2000,0xdb3000,true,16,0⟩,
    ⟨0xdb3000,0xdb3100,true,16,0⟩,
    ⟨0xdb3100,0xdb3200,true,16,0⟩,
    ⟨0xdb3200,0xdb3300,true,16,0⟩,
    ⟨0xdb3300,0xdb3400,false,0,0⟩,
    ⟨0xdb3400,0xdb3500,true,16,0⟩,
    ⟨0xdb3500,0xdb3600,true,16,0⟩,
    ⟨0xdb3600,0xdb3700,true,24,0⟩,
    ⟨0xdb3700,0xdb3800,false,0,0⟩,
    ⟨0xdb3800,0xdb3900,true,16,0⟩,
    ⟨0xdb3900,0xdb3a00,true,16,0⟩,
    ⟨0xdb3a00,0xdb3b00,true,16,0⟩,
    ⟨0xdb3b00,0xdb3c00,true,16,0⟩,
    ⟨0xdb3c00,0xdb3d00,true,16,0⟩,
    ⟨0xdb3d00,0xdb3e00,true,16,0⟩,
    ⟨0xdb3e00,0xdb3f00,true,16,0⟩,
    ⟨0xdb3f00,0xdb4000,true,16,0⟩,
    ⟨0xdb4000,0xdb5000,true,24,4⟩,
    ⟨0xdb5000,0xdb5100,true,16,4⟩,
    ⟨0xdb5100,0xdc0000,false,0,0⟩,
    ⟨0xdc0000,0xdd0000,true,8,0⟩] := by decide +kernel

theorem stopStep (v b : Nat) (more : List Nat) (s : Stack) (ok : b = 48 ∨ b = 49) :
    takeStep v 219 b more s = some (.done (b-48)) := by
  have l : 0xdb3000 ≤ word 219 b more := by unfold word;omega
  have h : word 219 b more < 0xdb3200 := by unfold word;omega
  have d : word 219 b more / 65536 % 256 = 219 := by omega
  have e : fetch (word 219 b more) v (if more = [] then 16 else 24) = some (26,true) := by
    have z : 16 ≤ if more = [] then 16 else 24 := by split <;> decide
    unfold fetch find
    rw [d,db]
    by_cases p : 0xdb3100 ≤ word 219 b more <;>
      simp [List.takeWhile,show 0xdb0000 ≤ word 219 b more by omega,
        show 0xdb1000 ≤ word 219 b more by omega,show 0xdb2000 ≤ word 219 b more by omega,
        l,p,show ¬ 0xdb3200 ≤ word 219 b more by omega,Machine.decode,z]
  simp [takeStep,e,ok]

def out (cost : Nat) : Receipt := (14,cost,[some cost])

def eval (v g : Nat) : List Nat → Stack → Nat → Option Receipt
  | [],s,u => some (if g < u+5 then out (u+5) else (0,u+5,s))
  | [_],_,_ => none
  | a::b::more,s,u => do
    let op ← takeStep v a b more s
    if g < u+26 then return out (u+26)
    match op with
    | .done c => return (c,u+26,s)
    | .page f t =>
      if f = 0 then eval v g more t (u+26)
      else if g < u+76 then return out (u+76)
      else return (f,u+76,[some 0])

-- Relate a successful prefix to the original top-first stack.
inductive Good : List Nat → Stack → Stack → Nat → Prop where
  | nil (s) : Good [] s s 0
  | stay {xs s t n} : Good xs s t n → Good (255::0::xs) s t (n+1)
  | pop {xs s t n} : Good xs s t n → Good (255::240::xs) (some 0 :: s) t (n+1)

theorem direct (v g u : Nat) (xs : List Nat) (s : Stack) :
    eval v g (255::0::xs) s u =
      if g < u+26 then some (out (u+26)) else eval v g xs s (u+26) := by
  rw [eval,pageStep _ _ _ _ (by decide)]
  by_cases h : g < u+26 <;> simp [result,h]

theorem dynamic (v g u : Nat) (xs : List Nat) (s : Stack) :
    eval v g (255::240::xs) (some 0 :: s) u =
      if g < u+26 then some (out (u+26)) else eval v g xs s (u+26) := by
  rw [eval,pageStep _ _ _ _ (by decide)]
  by_cases h : g < u+26 <;> simp [result,top,error,h]

def unpaid (g u : Nat) := u+26*((g-u)/26+1)

theorem advance {xs s t n} (good : Good xs s t n) (v g u : Nat) (ys : List Nat) (paid : ¬ g < u) :
    eval v g (xs ++ ys) s u =
      if g < u+26*n then some (out (unpaid g u)) else eval v g ys t (u+26*n)
      := by
  induction good generalizing u with
  | nil => simp [paid]
  | stay _ ih | pop _ ih =>
    simp only [List.cons_append]
    first | rw [direct] | rw [dynamic]
    by_cases h : g < u+26
    · rw [ite_eq_left h,ite_eq_left (by omega),show unpaid g u = u+26 by unfold unpaid; omega]
    rw [ite_eq_right h,ih _ (by omega),show ∀ m, u+26+26*m = u+26*(m+1) by intro m; omega]
    simp [show unpaid g (u+26) = unpaid g u by unfold unpaid; omega]

theorem badPage (v g u b : Nat) (ys : List Nat) (t : Stack) (fit : b < 256)
    (bad : result b (top t) ≠ 0) :
    eval v g (255::b::ys) t u = some (
      if g < u+26 then out (u+26) else if g < u+76 then out (u+76)
      else (result b (top t),u+76,[some 0])) := by
  rw [eval,pageStep _ _ _ _ fit]
  by_cases h : g < u+26 <;> by_cases k : g < u+76 <;> simp [h,k,bad]

theorem firstRefusal {xs s t n} (good : Good xs s t n) (v g b : Nat) (ys : List Nat)
    (fit : b < 256) (bad : result b (top t) ≠ 0) :
    eval v g (xs ++ 255::b::ys) s 0 = some (
      if g < 26*(n+1) then out (unpaid g 0)
      else if g < 26*n+76 then out (26*n+76)
      else (result b (top t),26*n+76,[some 0])) := by
  rw [advance good _ _ _ _ (by omega),badPage _ _ _ _ _ _ fit bad]
  simp only [Nat.zero_add]
  by_cases l : g < 26*n
  · simp [l,show g < 26*(n+1) by omega]
  by_cases h : g < 26*(n+1)
  · have e : unpaid g 0 = 26*n+26 := by unfold unpaid;omega
    simp [l,h,e,show g < 26*n+26 by omega]
  simp [l,h,show ¬ g < 26*n+26 by omega]

theorem noRescue {xs s t n} (good : Good xs s t n) (v g b : Nat) (ys zs : List Nat)
    (fit : b < 256) (bad : result b (top t) ≠ 0) :
    eval v g (xs ++ 255::b::ys) s 0 = eval v g (xs ++ 255::b::zs) s 0 := by
  rw [firstRefusal good _ _ _ _ fit bad,firstRefusal good _ _ _ _ fit bad]

theorem stop {xs s t n} (good : Good xs s t n) (v g b : Nat) (tail : List Nat)
    (ok : b = 48 ∨ b = 49) :
    eval v g (xs ++ 219::b::tail) s 0 = some (
      if g < 26*(n+1) then out (unpaid g 0) else (b-48,26*(n+1),t)) := by
  rw [advance good _ _ _ _ (by omega),eval,stopStep _ _ _ _ ok]
  simp only [Nat.zero_add,Nat.mul_add,Nat.mul_one]
  by_cases l : g < 26*n
  · simp [l,show g < 26*n+26 by omega]
  by_cases h : g < 26*n+26
  · have e : unpaid g 0 = 26*n+26 := by unfold unpaid;omega
    simp [l,h,e]
  simp [l,h]

theorem fallthrough {xs s t n} (good : Good xs s t n) (v g : Nat) :
    eval v g xs s 0 = some (if g < 26*n then out (unpaid g 0)
      else if g < 26*n+5 then out (26*n+5) else (0,26*n+5,t)) := by
  have h := advance good v g 0 [] (by omega)
  rw [List.append_nil,eval.eq_1,Nat.zero_add] at h
  rw [h]
  split <;> rfl

def pages (bs : List (Fin 256)) := bs.flatMap (fun b => [255,b.val])

def rejected (xs : List Nat) (s : Stack) : Prop :=
  ∃ pre t n b rest, Good pre s t n ∧ xs = pre ++ 255::b::rest ∧ b < 256 ∧ result b (top t) ≠ 0

theorem zero (s : Stack) : error (top s) = 0 ↔ ∃ t, s = some 0 :: t := by
  cases s with
  | nil => simp [top,error]
  | cons x t =>
    cases x with
    | none => simp [top,error]
    | some i => simp [top,error];split <;> simp_all <;> omega

theorem partition (bs : List (Fin 256)) (s : Stack) :
    (∃ t, Good (pages bs) s t bs.length) ∨ rejected (pages bs) s := by
  induction bs generalizing s with
  | nil => exact .inl ⟨s,.nil s⟩
  | cons b bs ih =>
    change (∃ t, Good (255::b.val::pages bs) s t (bs.length+1)) ∨ rejected (255::b.val::pages bs) s
    by_cases bad : result b.val (top s) ≠ 0
    · exact .inr ⟨[],s,0,b.val,pages bs,.nil _,rfl,b.isLt,bad⟩
    by_cases h : b.val = 240
    · obtain ⟨t,rfl⟩ := (zero s).mp (by simpa [result,h] using bad)
      rw [h]
      rcases ih t with ⟨r,ok⟩|⟨pre,r,n,k,tail,ok,e,i,f⟩
      · exact .inl ⟨r,.pop ok⟩
      · exact .inr ⟨255::240::pre,r,n+1,k,tail,.pop ok,by rw [e];rfl,i,f⟩
    · have z : b.val = 0 := by simp [result,h] at bad;simpa using bad
      rw [z]
      rcases ih s with ⟨r,ok⟩|⟨pre,r,n,k,tail,ok,e,i,f⟩
      · exact .inl ⟨r,.stay ok⟩
      · exact .inr ⟨255::0::pre,r,n+1,k,tail,.stay ok,by rw [e];rfl,i,f⟩

theorem ignored {xs : List Nat} {s : Stack} (h : rejected xs s) (v g : Nat) (ys zs : List Nat) :
    eval v g (xs ++ ys) s 0 = eval v g (xs ++ zs) s 0 := by
  obtain ⟨pre,t,n,k,tail,ok,rfl,i,f⟩ := h
  simp only [List.append_assoc,List.cons_append]
  exact noRescue ok v g k _ _ i f

#guard eval 17 51 [255,0,219,48] [] 0 == some (14,52,[some 52])
#guard eval 16 52 [255,0,219,48,255,1] [] 0 == some (0,52,[])
#guard eval 16 52 [255,240,219,49,255] [some 0,none] 0 == some (1,52,[none])
#guard eval 17 77 [255,0,255,240,219,48] [some 1] 0 == some (14,102,[some 102])
#guard eval 17 102 [255,0,255,240,219,48] [none] 0 == some (7,102,[some 0])
#guard eval 17 102 [255,0,255,240,219,48] [] 0 == some (2,102,[some 0])
#guard eval 17 102 [255,0,255,240,219,48] [some 32768] 0 == some (5,102,[some 0])
#guard eval 17 102 [255,0,255,1,219,48] [] 0 == some (6,102,[some 0])
#guard eval 17 57 [255,240,255,240] [some 0,some 0,some 42] 0 == some (0,57,[some 42])
end PageChain
#print axioms PageChain.pageStep
#print axioms PageChain.db
#print axioms PageChain.stopStep
#print axioms PageChain.direct
#print axioms PageChain.dynamic
#print axioms PageChain.advance
#print axioms PageChain.badPage
#print axioms PageChain.firstRefusal
#print axioms PageChain.noRescue
#print axioms PageChain.stop
#print axioms PageChain.fallthrough
#print axioms PageChain.zero
#print axioms PageChain.partition
#print axioms PageChain.ignored
