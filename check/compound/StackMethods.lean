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
