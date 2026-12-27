-- Appended after the parsed AnTT terms. Tags are read at top-relative indices.
namespace StackMethods
open Compound.Mutable

def post (xs : Slots) (out : State) (fault depth : Nat) (src : Nat → Nat) : Prop :=
  out.1 = fault ∧ out.2.length = depth ∧
    ∀ k < depth, src k < xs.length ∧ atSlot out.2 k = atSlot xs (src k)

theorem identity (xs : Slots) : slots xs.length (atSlot xs) = xs :=
  (repr xs.length (atSlot xs) xs rfl (fun _ _ => rfl)).symm

theorem swapPost (xs : Slots) (f i j : Nat) :
    post xs (swap (f,xs) i j) (common_swapFault f xs.length i j)
      (common_swapDepth xs.length) (common_swapSource f xs.length i j) := by
  by_cases hf : f = 0
  · subst f
    by_cases hi : i < xs.length
    · by_cases hj : j < xs.length
      · have eq := swapExact _ _ _ (atSlot xs) hi hj
        rw [identity] at eq
        simp only [eq,post,len,common_swapFault,common_swapDepth,common_swapSource,
          hi,hj,↓reduceIte,true_and]
        intro k hk
        rw [get _ _ _ hk,Ordinary.effect,Function.comp_apply,Machine.slot]
        exact ⟨by split <;> first | assumption | split <;> assumption,rfl⟩
      · simp [post,(underflow xs j i (by omega)).2.1,common_swapSource,common_swapDepth,
          common_swapFault,hi,hj]
    · simp [post,(underflow xs i j (by omega)).1,common_swapSource,common_swapDepth,
        common_swapFault,hi]
  · simp [post,(sticky (f,xs) i j hf).1,common_swapSource,common_swapDepth,common_swapFault,hf]

theorem copyPost (xs : Slots) (f i : Nat) :
    post xs (dup (f,xs) i) (common_copyFault f xs.length i)
      (common_copyDepth f xs.length i) (common_copySource f xs.length i) := by
  by_cases hf : f = 0
  · subst f
    by_cases hi : i < xs.length
    · have eq := copyExact _ _ (atSlot xs) hi
      rw [identity] at eq
      simp only [eq,post,len,common_copyFault,common_copyDepth,common_copySource,
        hi,↓reduceIte,true_and]
      intro k hk
      rw [get _ _ _ hk,Ordinary.effect,Function.comp_apply,Machine.slot]
      exact ⟨by split <;> omega,rfl⟩
    · simp [post,(underflow xs i 0 (by omega)).2.2.1,common_copySource,common_copyDepth,
        common_copyFault,hi]
  · simp [post,(sticky (f,xs) i 0 hf).2.1,common_copySource,common_copyDepth,common_copyFault,hf]

theorem dropPost (xs : Slots) (f i : Nat) :
    post xs (dropAt (f,xs) i) (common_dropFault f xs.length i)
      (common_dropDepth f xs.length i) (common_dropSource f xs.length i) := by
  by_cases hf : f = 0
  · subst f
    by_cases hi : i < xs.length
    · have eq := dropExact _ _ (atSlot xs) hi
      rw [identity] at eq
      simp only [eq,post,len,common_dropFault,common_dropDepth,common_dropSource,
        hi,↓reduceIte,true_and]
      intro k hk
      rw [get _ _ _ hk]
      split <;> exact ⟨by omega,rfl⟩
    · simp [post,(underflow xs i 0 (by omega)).2.2.2,common_dropSource,common_dropDepth,
        common_dropFault,hi]
  · simp [post,(sticky (f,xs) i 0 hf).2.2,common_dropSource,common_dropDepth,common_dropFault,hf]

-- The replay driver checks indices before narrowing them for tvm::exchange.
def narrowedSwap (xs : Slots) (f i j : Nat) : State :=
  if f ≠ 0 then (f,xs) else
  if i ≥ xs.length ∨ j ≥ xs.length then (2,xs) else
  let a := atSlot xs (source (i%65536) (j%65536) (i%65536))
  let b := atSlot xs (source (i%65536) (j%65536) (j%65536))
  (0,(xs.set i a).set j b)

theorem narrowedPost (xs : Slots) (f i j : Nat) (bound : xs.length ≤ 65536) :
    post xs (narrowedSwap xs f i j) (common_swapFault f xs.length i j)
      (common_swapDepth xs.length) (common_swapSource f xs.length i j) := by
  suffices narrowedSwap xs f i j = swap (f,xs) i j by
    rw [this]
    exact swapPost xs f i j
  by_cases hf : f = 0
  · subst f
    by_cases h : i ≥ xs.length ∨ j ≥ xs.length
    · simp [narrowedSwap,swap,h]
    · have hi := castExact xs.length i (by omega) bound
      have hj := castExact xs.length j (by omega) bound
      simp [narrowedSwap,swap,h,hi,hj]
  · simp [narrowedSwap,swap,hf]

#guard narrowedSwap [8,3,9] 0 1 1 == (0,[8,3,9])
#guard narrowedSwap [8] 0 0 65536 == (2,[8])
#guard dup (6,[3]) 0 == (6,[3])
#guard dropAt (0,[3,7,1]) 1 == (0,[3,1])
end StackMethods
#print axioms StackMethods.identity
#print axioms StackMethods.swapPost
#print axioms StackMethods.copyPost
#print axioms StackMethods.dropPost
#print axioms StackMethods.narrowedPost

namespace StackMethods
open Compound.Mutable

-- Stack.run branches made entirely of helper calls and explicit fault writes.
inductive Call where
  | exchange (i j : Nat)
  | copy (i : Nat)
  | drop (i : Nat)
  | reject
open Call

def fields : Call → Nat × Nat × Nat
  | exchange i j => (0,i,j)
  | copy i => (1,i,0)
  | drop i => (2,i,0)
  | reject => (3,0,0)

def applyCall (s : State) : Call → State
  | exchange i j => narrowedSwap s.2 s.1 i j
  | copy i => dup s i
  | drop i => dropAt s i
  | reject => (6,s.2)

structure View where
  fault : Nat
  depth : Nat
  origin : Nat → Nat

def project (f n : Nat) (c : Call) : View :=
  let (a,i,j) := fields c
  ⟨common_runFault f n a i j,common_runDepth f n a i,common_runSource f n a i j⟩

def forecast (f n : Nat) : List Call → View
  | [] => ⟨f,n,id⟩
  | c :: cs =>
    let v := project f n c
    let w := forecast v.fault v.depth cs
    ⟨w.fault,w.depth,v.origin ∘ w.origin⟩

def agrees (xs : Slots) (s : State) (v : View) := post xs s v.fault v.depth v.origin

theorem actionPost (s : State) (c : Call) (bound : s.2.length ≤ 65536) :
    agrees s.2 (applyCall s c) (project s.1 s.2.length c) := by
  cases c with
  | exchange i j => exact narrowedPost _ _ i j bound
  | copy i => exact copyPost _ _ i
  | drop i => exact dropPost _ _ i
  | reject => exact ⟨rfl,rfl,fun _ h => ⟨h,rfl⟩⟩

def copies (cs : List Call) := cs.countP (fun c => (fields c).1 == 1)

theorem growth (s : State) (c : Call) (cs : List Call) :
    (applyCall s c).2.length + copies cs ≤ s.2.length + copies (c :: cs) := by
  cases c <;> simp [copies,fields,applyCall,narrowedSwap,dup,dropAt]
  all_goals split <;> try split
  all_goals simp [List.length_eraseIdx] <;> try omega
  split <;> omega

theorem sequencePost (s : State) (cs : List Call)
    (bound : s.2.length + copies cs ≤ 65536) :
    agrees s.2 (cs.foldl applyCall s) (forecast s.1 s.2.length cs) := by
  induction cs generalizing s with
  | nil => exact ⟨rfl,rfl,fun _ h => ⟨h,rfl⟩⟩
  | cons c cs ih =>
    have one := actionPost s c (by omega)
    have rest := ih (applyCall s c) (Nat.le_trans (growth s c cs) bound)
    unfold agrees post at one rest
    obtain ⟨hf,hn,first⟩ := one
    rw [hf,hn] at rest
    refine ⟨rest.1,rest.2.1,?_⟩
    intro k hk
    obtain ⟨h,e⟩ := rest.2.2 k hk
    exact ⟨(first _ h).1,e.trans (first _ h).2⟩

-- None marks the three branches with direct slot updates.
def plan (op arg : Nat) : Option (List Call) :=
  let x := arg / 256 % 16
  let y := arg / 16 % 16
  let z := arg % 16
  if op = 0x55 ∨ op = 0x57 ∨ op = 0x5e then none else
  some (
    if op = 0x10 then if y = 0 ∨ y ≥ z then [reject] else [exchange y z]
    else if op = 0x11 then [exchange 0 arg]
    else if 0x40 ≤ op ∧ op ≤ 0x4f then [exchange 2 (op % 16), exchange 1 y, exchange 0 z]
    else if op = 0x50 then [exchange 1 y, exchange 0 z]
    else if op = 0x51 then [exchange 0 y, copy z]
    else if op = 0x52 then [copy y, exchange 0 1, exchange 0 z]
    else if op = 0x53 then [copy y, copy (z+1)]
    else if op = 0x54 then
      match arg / 4096 with
      | 0 => [exchange 2 x, exchange 1 y, exchange 0 z]
      | 1 => [exchange 1 x, exchange 0 y, copy z]
      | 2 => [exchange 1 x, copy y, exchange 0 1, exchange 0 z]
      | 3 => [exchange 0 x, copy y, copy (z+1)]
      | 4 => [copy x, exchange 0 2, exchange 1 y, exchange 0 z]
      | 5 => [copy x, exchange 0 1, exchange 0 y, copy z]
      | 6 => [copy x, exchange 0 1, copy y, exchange 0 1, exchange 0 z]
      | 7 => [copy x, copy (y+1), copy (z+2)]
      | _ => [reject]
    else if op = 0x56 then [copy arg]
    else if op = 0x58 then [exchange 1 2, exchange 0 1]
    else if op = 0x59 then [exchange 0 1, exchange 1 2]
    else if op = 0x5a then [exchange 0 2, exchange 1 3]
    else if op = 0x5b then [drop 0, drop 0]
    else if op = 0x5c then [copy 1, copy 1]
    else if op = 0x5d then [copy 3, copy 3]
    else if op = 0x5f then
      if y = 0 then List.replicate z (drop 0) else List.replicate y (copy z)
    else if op = 0x66 then [exchange 0 1, copy 1]
    else if op = 0x6c then if y = 0 then [reject] else List.replicate y (drop z)
    else [reject])

theorem planLength (op arg : Nat) (cs : List Call) (h : plan op arg = some cs) :
    cs.length ≤ 15 := by
  unfold plan at h
  dsimp only at h
  by_cases p : op = 0x55 ∨ op = 0x57 ∨ op = 0x5e
  · rw [ite_eq_left p] at h; contradiction
  rw [ite_eq_right p] at h
  have he := Option.some.inj h
  clear h
  subst cs
  have both (p : Prop) [Decidable p] (l r : List Call) (a : l.length ≤ 15) (b : r.length ≤ 15) :
      (if p then l else r).length ≤ 15 := by split <;> assumption
  repeat' first | apply both | (simp only [List.length_cons,List.length_nil]; decide) | (rw [List.length_replicate]; omega) | split

theorem dispatchPost (s : State) (op arg : Nat) (cs : List Call) (h : plan op arg = some cs)
    (bound : s.2.length ≤ 256) :
    agrees s.2 (cs.foldl applyCall s) (forecast s.1 s.2.length cs) := by
  apply sequencePost
  have a := planLength op arg cs h
  have b : copies cs ≤ cs.length := List.countP_le_length
  omega

private def sample (s : State) (op arg : Nat) :=
  (plan op arg).map (fun cs => cs.foldl applyCall s)
#guard sample (0,[9,3]) 0x52 0x1f == some (2,[9,3,3])
#guard sample (0,[8]) 0x5b 0 == some (2,[])
#guard sample (2,[1]) 0x6c 0 == some (6,[1])
#guard sample (2,[1]) 0x5f 0xf0 == some (2,[1])
#guard sample (0,[4]) 0x54 0x7000 == some (0,[4,4,4,4])
#guard sample (0,[1]) 0x57 0 == none
end StackMethods
#print axioms StackMethods.actionPost
#print axioms StackMethods.growth
#print axioms StackMethods.sequencePost
#print axioms StackMethods.planLength
#print axioms StackMethods.dispatchPost
