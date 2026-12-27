import ShuffleFirst

namespace Machine.ShuffleReach
open ShuffleBits (peek)
open ShuffleWhole (scan)
open ShuffleFirst (live)
open ShuffleRaw (fetch)
open ShuffleBatch (Step cost)
open ShuffleProgram (required)

def rest (bs : List Bool) := bs.drop (ShuffleRaw.width (peek bs))

theorem shorter {bs : List Bool} {x : Step} (h : fetch bs = some x) :
    (rest bs).length < bs.length := by
  have : bs ≠ [] := by intro e;subst bs;contradiction
  have := List.length_pos_iff.mpr this
  simp [rest,ShuffleRaw.width];omega

-- Maximal initial sequence of complete supported steps.
def decoded (bs : List Bool) : List Step :=
  match _h : fetch bs with
  | none => []
  | some x => x :: decoded (rest bs)
termination_by bs.length
decreasing_by exact shorter _h

variable {α : Type} {bs : List Bool} {x : Step} (g : Nat)

theorem cons (f : fetch bs = some x) : decoded bs = x :: decoded (rest bs) := by
  rw [decoded];split <;> rename_i e <;> rw [f] at e
  · contradiction
  · cases e;rfl

theorem advance (f : fetch bs = some x) : scan bs = none ↔ scan (rest bs) = none := by
  have ne : bs ≠ [] := by intro e;subst bs;contradiction
  rw [scan]
  simp [rest,f,ne]

theorem missing (input : List Bool) (st : List α) (c k : Nat) (paid : c ≤ g) :
    live g input st c k = none ↔ scan input = none ∧
      required (ShuffleBatch.body (decoded input)) ≤ st.length ∧ c+cost (decoded input) ≤ g := by
  rw [live]
  split
  · rename_i h
    have eq : decoded input = [] := by rw [decoded];split <;> simp_all
    simp [eq,cost,ShuffleBatch.body,required,paid]
  · rename_i y h
    have bill : cost (y::decoded (rest input)) = y.fee+cost (decoded (rest input)) := by simp [cost]
    rw [cons h,advance h,bill,← ShuffleBatch.available]
    simp only [ShuffleBatch.body,List.flatMap_cons,Compound.append]
    split
    · rename_i low
      simp [show ¬c+(y.fee+cost (decoded (rest input))) ≤ g by omega]
    · rename_i enough
      cases he : Compound.execute st y.moves with
      | none => simp
      | some mid =>
        have ih := missing (rest input) mid (c+y.fee) (k+1) (by omega)
        rw [← ShuffleBatch.available] at ih
        simpa [ShuffleBatch.body,rest,Nat.add_assoc] using ih
termination_by input.length
decreasing_by apply shorter;assumption

theorem exact (input : List Bool) (st : List α) :
    live g input st 0 0 = none ↔ scan input = none ∧
      required (ShuffleBatch.body (decoded input)) ≤ st.length ∧ cost (decoded input) ≤ g := by
  simpa using missing g input st 0 0 (Nat.zero_le g)

theorem stable (input : List Bool) (st : List α) (more : Nat) (h : g ≤ more)
    (lost : live g input st 0 0 = none) :
    live more input st 0 0 = none := by
  obtain ⟨u,d,p⟩ := (exact g input st).mp lost
  exact (exact more input st).mpr ⟨u,d,Nat.le_trans p h⟩

theorem region (input : List Bool) (st : List α) (bad : scan input = none) :
    (live g input st 0 0).isSome = true ↔
      st.length < required (ShuffleBatch.body (decoded input)) ∨ g < cost (decoded input) := by
  rw [Option.isSome_iff_ne_none,ne_eq,exact]
  simp [bad];omega

theorem frontier (input : List Bool) (st : List α) (bad : scan input = none)
    (depth : required (ShuffleBatch.body (decoded input)) ≤ st.length) :
    live (cost (decoded input)) input st 0 0 = none ∧
    ∀ budget, budget < cost (decoded input) → (live budget input st 0 0).isSome := by
  constructor
  · exact (exact _ input st).mpr ⟨bad,depth,Nat.le_refl _⟩
  · intro budget low; exact (region _ input st bad).mpr (.inr low)

theorem values (input : List Bool) (st : List α) {β : Type} (other : List β)
    (same : st.length = other.length) :
    live g input st 0 0 = none ↔ live g input other 0 0 = none := by
  rw [exact,exact,same]
#print axioms shorter
#print axioms cons
#print axioms advance
#print axioms missing
#print axioms exact
#print axioms stable
#print axioms region
#print axioms frontier
#print axioms values

private def probe (a : List Nat) (n g : Nat) :=
  let bs := ShuffleRaw.bits a
  let xs := decoded bs
  (required (ShuffleBatch.body xs),cost xs,(live g bs (List.range n) 0 0).isSome)
#guard probe [128] 0 0 == (0,0,false)
#guard probe [16,18,128] 3 25 == (3,26,true)
#guard probe [16,18,128] 3 26 == (3,26,false)
#guard probe [16,18,128] 2 100 == (3,26,true)
#guard probe [16,17,128] 0 76 == (0,0,true)
#guard probe [83,1,16,239,128] 14 51 == (14,52,true)
#guard probe [83,1,16,239,128] 14 52 == (14,52,false)
#guard probe [83,1,16,239,128] 13 102 == (14,52,true)
end Machine.ShuffleReach
