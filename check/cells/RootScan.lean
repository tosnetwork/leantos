import Cells

namespace Cells.RootScan

-- Read and validate each wire index before advancing to the next root.
def loop (w n : Nat) : Nat → List Nat → Option (List Nat × List Nat)
  | 0, bs => some ([],bs)
  | r+1, bs => do
    let (i,rest) ← Wide.consume w bs
    if i ≥ n then none else
    let (rs,tail) ← loop w n r rest
    pure (i::rs,tail)

theorem spec {w n r bs rs tail} : loop w n r bs = some (rs,tail) ↔
    Wide.takeMany w r bs = some (rs,tail) ∧ ∀ i ∈ rs, i < n := by
  induction r generalizing bs rs with
  | zero => cases rs <;> simp [loop,Wide.takeMany]
  | succ r ih =>
    rw [loop,Wide.takeMany]
    cases h : Wide.consume w bs with
    | none => simp
    | some p =>
      obtain ⟨i,rest⟩ := p
      cases rs <;> by_cases a : i ≥ n <;>
        simp [a,Option.bind_eq_some_iff,ih] <;> grind

theorem finish {w n r bs rs tail t} :
    (do let p ← loop w n r bs
        if t < n*(2+w)-w then none else some p) = some (rs,tail) ↔
      Wide.takeMany w r bs = some (rs,tail) ∧ (∀ i ∈ rs, i < n) ∧ n*(2+w)-w ≤ t := by
  by_cases a : t < n*(2+w)-w
  · simp [a];omega
  simp [a,spec,show n*(2+w)-w ≤ t by omega]

theorem consumed {w n r bs rs tail} (bytes : Inverse.Bytes bs)
    (ok : loop w n r bs = some (rs,tail)) :
    rs.length = r ∧ (∀ i ∈ rs, i < n ∧ i < 256^w) ∧
    bs = Wide.many w rs ++ tail ∧ bs.length = r*w + tail.length := by
  obtain ⟨read,range⟩ := spec.mp ok
  obtain ⟨len,width,eq,_⟩ := Inverse.listRead bytes read
  refine ⟨len,fun i h => ⟨range i h,width i h⟩,eq,?_⟩
  rw [eq,List.length_append,Frames.manyLength,len]
-- Track the saturating count for one arbitrary cell q.
namespace Counter
def scan (n q : Nat) (cache : Bool) : List Nat → Nat → Option (List Nat × Nat)
  | [], c => some ([], c)
  | x::xs, c => do
    if x ≥ n then none else
    let c' := if cache && x == q && c < 2 then c+1 else c
    let (ys,b) ← scan n q cache xs c'
    return ((n-x-1)::ys,b)

theorem exactScan (n q : Nat) (cache : Bool) (xs : List Nat) (c : Nat) (hc : c ≤ 2) :
    scan n q cache xs c =
    if ∀ x ∈ xs, x < n then
      some (xs.map (fun x => n-x-1), if cache then min 2 (c+xs.count q) else c)
    else none := by
  induction xs generalizing c with
  | nil => cases cache <;> simp [scan, Nat.min_eq_right hc]
  | cons x xs ih =>
    by_cases ok : x < n
    · have hn : ¬ x ≥ n := by omega
      have step : (if cache && x == q && c < 2 then c+1 else c) ≤ 2 := by
        split <;> simp_all <;> omega
      simp only [scan, ite_eq_right hn, ih _ step]
      by_cases rest : ∀ y ∈ xs, y < n
      · have both : ∀ y ∈ x::xs, y < n := by simp [ok] <;> exact rest
        rw [ite_eq_left rest, ite_eq_left both]
        cases cache <;> by_cases e : x = q <;> by_cases h : c < 2 <;>
          simp [e, h] <;> omega
      · have bad : ¬ ∀ y ∈ x::xs, y < n := fun f => rest (fun y hy => f y (List.mem_cons_of_mem _ hy))
        rw [ite_eq_right rest, ite_eq_right bad]
        rfl
    · simp [scan, Nat.le_of_not_lt ok, ok]
end Counter

def cppRoots (w n r q : Nat) (cache : Bool) (bs : List Nat) := do
  let (rs,tail) ← Wide.takeMany w r bs
  let (rev,c) ← Counter.scan n q cache rs 0
  return (rev,c,tail)

theorem both (w n r q : Nat) (cache : Bool) (bs : List Nat) :
    cppRoots w n r q cache bs =
      (loop w n r bs).map (fun (rs,tail) =>
        (rs.map (fun x => n-x-1), if cache then min 2 (rs.count q) else 0,tail)) := by
  unfold cppRoots
  cases e : Wide.takeMany w r bs with
  | none =>
    cases f : loop w n r bs with
    | none => rfl
    | some p => obtain ⟨rs,t⟩ := p; have := (spec.mp f).1; simp [e] at this
  | some p =>
    obtain ⟨rs,t⟩ := p
    by_cases ok : ∀ i ∈ rs, i < n
    · rw [spec.mpr ⟨e,ok⟩]
      simp [Counter.exactScan n q cache rs 0 (by decide),ite_eq_left ok]
    · have bad : loop w n r bs = none := by
        cases f : loop w n r bs with
        | none => rfl
        | some p =>
          obtain ⟨ys,s⟩ := p
          obtain ⟨h,g⟩ := spec.mp f
          rw [e] at h
          cases h
          exact absurd g ok
      rw [bad]
      simp [Counter.exactScan n q cache rs 0 (by decide),ite_eq_right ok]

-- Repeated roots retain their positions, including after the count saturates.
#guard cppRoots 1 3 5 1 true [1,2,1,1,0,42] == some ([1,0,1,1,2],2,[42])
#guard cppRoots 1 3 5 1 false [1,2,1,1,0,42] == some ([1,0,1,1,2],0,[42])
#guard (loop 2 3 1 [0]).isNone
#guard (cppRoots 1 3 2 1 true [1,3]).isNone

#print axioms spec
#print axioms finish
#print axioms consumed
#print axioms Counter.exactScan
#print axioms both
end Cells.RootScan
