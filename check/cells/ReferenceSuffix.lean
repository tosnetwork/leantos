import Cells

namespace Cells.ReferenceSuffix
open Layered (Wire)
open Cells.Union (Child)

-- A completed cell is appended in callback order. Only later wire indices
-- are in the buffer. Check both bounds before subtracting on naturals.
def read {α : Type} (total i : Nat) (done : List α) (refs : List Nat) :=
  refs.mapM fun j => if j ≤ i ∨ total ≤ j then none else done[total-1-j]?

theorem slot (i j : Nat) (xs : List Child) :
    (if j ≤ i ∨ i+1+xs.length ≤ j then none else xs.reverse[i+1+xs.length-1-j]?) =
      (if j < i+1 then none else xs[j-(i+1)]?) := by
  by_cases lo : j ≤ i
  · simp [lo,show j < i+1 by omega]
  by_cases hi : i+1+xs.length ≤ j
  · simp [hi,List.getElem?_eq_none (show xs.length ≤ j-(i+1) by omega)]
  simp only [lo,hi,false_or,ite_false,show ¬ j < i+1 by omega]
  rw [List.getElem?_reverse (by omega)]
  congr 1
  omega

theorem children (i : Nat) (xs : List Child) (refs : List Nat) :
    read (i+1+xs.length) i xs.reverse refs = Layered.children (i+1) xs refs := by
  unfold read Layered.children
  rw [show (fun j => if j ≤ i ∨ i+1+xs.length ≤ j then none else xs.reverse[i+1+xs.length-1-j]?) =
    (fun j => if j < i+1 then none else xs[j-(i+1)]?) from funext (fun j => slot i j xs)]

def appendRow (h : Roots.Hash) (back : Bool) (lim total : Nat)
    (done : List Child) (job : Wire × Nat) : Option (List Child) := do
  let inputs ← read total job.2 done job.1.refs
  let v ← Layered.step h back lim job.1 inputs
  return done ++ [v]

def run (h : Roots.Hash) (back : Bool) (lim base : Nat) (ws : List Wire) :=
  (ws.zipIdx base).reverse.foldlM (appendRow h back lim (base+ws.length)) []

theorem build (h : Roots.Hash) (back : Bool) (lim base : Nat) (ws : List Wire) :
    run h back lim base ws = (Layered.build h back lim base ws).map List.reverse := by
  induction ws generalizing base with
  | nil => rfl
  | cons w ws ih =>
    unfold run at *
    rw [List.zipIdx_cons,List.reverse_cons,List.foldlM_append,
      show base+(w::ws).length = base+1+ws.length by simp; omega,ih,Layered.build]
    cases e : Layered.build h back lim (base+1) ws with
    | none => rfl
    | some xs =>
      have eq := Layered.size e
      simp [appendRow,← eq]
      rw [children]
      cases Layered.children (base+1) xs w.refs with
      | none => rfl
      | some links =>
        simp only [Option.bind_some, Function.comp_apply]
        cases Layered.step h back lim w links <;> simp

theorem backends (h : Roots.Hash) (lim base : Nat) (ws : List Wire) :
    run h false lim base ws = run h true lim base ws := by
  rw [build,build,Layered.agree]

-- Reconstruct the inputs of a specific callback from the final buffer.
theorem replay {h : Roots.Hash} {lim base k : Nat} {ws : List Wire} {w : Wire}
    {back : Bool} {done : List Child}
    (ok : run h back lim base ws = some done) (row : ws[k]? = some w) :
    ∃ v links, done.reverse[k]? = some v ∧
      read (base+ws.length) (base+k) (done.take (ws.length-1-k)) w.refs = some links ∧
      Layered.step h back lim w links = some v := by
  rw [build] at ok
  obtain ⟨xs,hx,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨v,links,get,inputs,step⟩ := Layered.atRow hx row
  have len := Layered.size hx
  have lt := List.getElem?_eq_some_iff.mp row
  obtain ⟨lt,_⟩ := lt
  refine ⟨v,links,by simpa using get,?_,step⟩
  have eq : xs.reverse.take (ws.length-1-k) = (xs.drop (k+1)).reverse := by
    rw [List.reverse_drop,len]
    congr 1
    omega
  rw [eq,show base+ws.length = base+k+1+(xs.drop (k+1)).length by rw [List.length_drop];omega,
      children]
  exact inputs

#guard read 6 2 [50,40,30] [5,3,5,4] == some [50,30,50,40]
#guard (read 6 2 [50,40,30] [3,2]).isNone
#guard (read 6 2 [50,40,30] [6]).isNone
#guard read 3 2 ([] : List Nat) [] == some []

#print axioms slot
#print axioms children
#print axioms build
#print axioms backends
#print axioms replay
end Cells.ReferenceSuffix
