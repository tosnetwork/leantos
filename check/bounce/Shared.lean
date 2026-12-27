import Accumulate

namespace Shared
open Accumulate

structure State where
  owner : Nat
  others : List Nat
  heap : Nat → List Int
  refs : Nat → Nat

def accurate (s : State) := ∀ p, s.refs p = (s.owner :: s.others).count p

def unique (s : State) := s.refs s.owner = 1
instance (s : State) : Decidable (unique s) := inferInstanceAs (Decidable (s.refs s.owner = 1))

def target (s : State) (fresh : Nat) := if unique s then s.owner else fresh

def write (s : State) (fresh : Nat) (r : Bounce.Result) : State :=
  let to := target s fresh
  ⟨to, s.others,
   fun p => if p = to then collect (s.heap s.owner) r else s.heap p,
   fun p => if unique s then s.refs p
            else if p = fresh then 1 else if p = s.owner then s.refs p - 1 else s.refs p⟩

variable (s : State) (fresh : Nat) (r : Bounce.Result)

theorem ownerCount (ok : accurate s) :
    s.refs s.owner = s.others.count s.owner + 1 := by
  simpa using ok s.owner

theorem sharedIff (ok : accurate s) :
    ¬ unique s ↔ s.owner ∈ s.others := by
  rw [unique,ownerCount s ok]
  simp [List.count_eq_zero]

theorem unused (ok : accurate s) (free : s.refs fresh = 0) :
    fresh ≠ s.owner ∧ fresh ∉ s.others := by
  rw [ok] at free
  simpa [List.count_eq_zero] using free

theorem counts (ok : accurate s) (free : s.refs fresh = 0) :
    accurate (write s fresh r) := by
  obtain ⟨diff,unheld⟩ := unused s fresh ok free
  intro p
  by_cases u : unique s
  · simpa [write,target,u] using ok p
  by_cases pf : p = fresh
  · subst p
    simp [write,target,u,List.count_eq_zero_of_not_mem unheld]
  by_cases po : p = s.owner
  · subst p
    simp [write,target,u,diff,pf,ownerCount s ok]
  simpa [write,target,u,pf,po,Ne.symm pf,Ne.symm po] using ok p

theorem detached (ok : accurate s) (free : s.refs fresh = 0) (shared : s.owner ∈ s.others) :
    let t := write s fresh r
    t.owner = fresh ∧ t.owner ≠ s.owner ∧ t.refs s.owner + 1 = s.refs s.owner ∧
    t.heap s.owner = s.heap s.owner := by
  have diff := (unused s fresh ok free).1
  have u := (sharedIff s ok).mpr shared
  simp [write,target,u,diff,Ne.symm diff,ownerCount s ok]

theorem aliases (ok : accurate s) (free : s.refs fresh = 0) :
    let t := write s fresh r
    t.others = s.others ∧ t.others.map t.heap = s.others.map s.heap := by
  refine ⟨rfl,List.map_congr_left ?_⟩
  intro p m
  have h : p ≠ target s fresh := by
    unfold target
    split
    · next u =>
      intro eq
      exact (sharedIff s ok).mpr (eq ▸ m) u
    · intro eq
      exact (unused s fresh ok free).2 (eq ▸ m)
  simp [write,h]

theorem exclusive (s : State) (fresh : Nat) (r : Bounce.Result) :
    unique (write s fresh r) := by
  by_cases u : unique s
  · simp [unique,write,target,show s.refs s.owner = 1 from u]
  · simp [unique,write,target,show s.refs s.owner ≠ 1 from u]

theorem valueAfter :
    let t := write s fresh r
    value (t.heap t.owner) = value (s.heap s.owner) + r.collected := by
  simp [write,credit]

theorem again (next : Bounce.Result) (nextFree : Nat) :
    let t := write s fresh r
    let u := write t nextFree next
    u.owner = t.owner ∧ u.refs = t.refs ∧
    value (u.heap u.owner) = value (s.heap s.owner) + r.collected + next.collected := by
  intro t u
  have h : unique t := exclusive s fresh r
  refine ⟨by simp [u,write,target,h],by simp [u,write,h],?_⟩
  exact (valueAfter t nextFree next).trans (congrArg (· + (next.collected : Int)) (valueAfter s fresh r))

end Shared
#print axioms Shared.ownerCount
#print axioms Shared.sharedIff
#print axioms Shared.unused
#print axioms Shared.counts
#print axioms Shared.detached
#print axioms Shared.aliases
#print axioms Shared.exclusive
#print axioms Shared.valueAfter
#print axioms Shared.again
