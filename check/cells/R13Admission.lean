import Retained
namespace Cells.SharedGraph.Multiple
open Layered (Item)
open Cells.Union (Child)
open Prefixes (convert parseGeneric readOne)
variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs ys : List Child}
  {raw out rs tail : List Nat} {back : Bool}

def strict (h : Roots.Hash) (back : Bool) (lim : Nat) (raw : List Nat) := do
  let (roots,items,table) ← decode h back lim raw
  let values := Layered.lookup table roots
  if values.all (fun x => x.1 == 0) then
    some (values,Normal.fastBytes true true true items roots)
  else none

theorem recover (ok : Prefixes.convert h lim raw = some (ys,out)) (dir : Bool) :
    strict h dir lim raw = some (ys,out) := by
  obtain ⟨x,rest,roots,items,header,p,load,rfl⟩ := Prefixes.unpack ok
  simp only [Layered.load,p,Option.bind_eq_bind,Option.bind_some] at load
  split at load
  · contradiction
  next guard =>
    obtain ⟨ws,proj,r⟩ := Option.bind_eq_some_iff.mp load
    obtain ⟨table,b,rfl,valid,ne,low⟩ := Layered.rootInfo r
    have nz : roots.isEmpty = false := by cases roots with
      | nil => exact False.elim (ne rfl)
      | cons => rfl
    have refs : roots.all (· < items.length) = true := by
      simpa [(Normal.projectAt proj).1] using valid
    have gate : (Layered.lookup table roots).all (fun v => v.1 == 0) = true := by
      simpa using low
    have b' : Layered.build h dir lim 0 ws = some table := by
      cases dir
      · exact b
      rw [←Layered.agree];exact b
    simp only [strict,decode,header,Option.bind_eq_bind,Option.bind_some,p,nz,refs,
      Bool.not_true,Bool.false_or,guard,Bool.false_eq_true,↓reduceIte,proj,b',Option.pure_def,gate]

theorem forward (ok : strict h back lim raw = some (ys,out)) :
    Prefixes.convert h lim raw = some (ys,out) := by
  obtain ⟨⟨roots,items,table⟩,d,e⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at e
  split at e
  · rename_i low
    cases e
    obtain ⟨x,rest,header,_,load⟩ := strictGate d
    rw [ite_eq_left_iff.mpr (by intro n; contradiction)] at load
    obtain ⟨⟨z,r⟩,head,q⟩ := Option.bind_eq_some_iff.mp d
    rw [header] at head
    cases head
    obtain ⟨⟨rs,cs⟩,p,q⟩ := Option.bind_eq_some_iff.mp q
    dsimp only at q
    split at q
    · contradiction
    next guard =>
      obtain ⟨w,pr,q⟩ := Option.bind_eq_some_iff.mp q
      obtain ⟨t,b,q⟩ := Option.bind_eq_some_iff.mp q
      cases q
      have read : Normal.read h lim items roots = some (Layered.lookup table roots) := by
        have load' : Layered.load h false lim x.idx x.crc x.cache x.w x.z raw =
            some (Layered.lookup table roots) := by
          cases back
          · exact load
          rw [Layered.fullAgreement];exact load
        simp only [Layered.load,p,Option.bind_eq_bind,Option.bind_some] at load'
        split at load'
        · contradiction
        exact load'
      simp only [Prefixes.convert,header,Option.bind_eq_bind,Option.bind_some,p,Prefixes.uses,read]
      split
      · rename_i bad
        simp only [Bool.or_eq_true,not_or] at guard bad
        exact False.elim (by grind)
      rfl
  contradiction

theorem strictEq (h : Roots.Hash) (dir : Bool) (lim : Nat) (raw : List Nat) :
    strict h dir lim raw = Prefixes.convert h lim raw := by
  cases p : strict h dir lim raw with
  | some pair =>
    obtain ⟨_,_⟩ := pair
    exact (forward p).symm
  | none =>
    cases q : Prefixes.convert h lim raw with
    | none => rfl
    | some pair =>
      obtain ⟨_,_⟩ := pair
      rw [recover q dir] at p
      contradiction

theorem reject (dir : Bool) :
    Prefixes.convert h lim raw = none ↔
      decode h dir lim raw = none ∨
      ∃ rs cs xs, decode h dir lim raw = some (rs,cs,xs) ∧
        ∃ y ∈ Layered.lookup xs rs, y.1 ≠ 0 := by
  rw [←strictEq h dir]
  cases p : decode h dir lim raw with
  | none => simp [strict,p]
  | some pair =>
    obtain ⟨roots,items,table⟩ := pair
    simp [strict,p,List.all_eq_true,and_assoc]

theorem split (data : Inverse.Bytes raw) (dir : Bool) :
    readOne h lim raw = some ((ys,out),tail) ↔
      ∃ front, raw = front ++ tail ∧ strict h dir lim front = some (ys,out) := by
  simp only [strictEq,Prefixes.splitFrame data]

theorem admitted (data : Inverse.Bytes raw) (dir : Bool) :
    (∃ v, Entry.next h lim raw = some (v,tail) ∧ v.values = ys ∧ v.plain = out) ↔
      (∃ front, raw = front ++ tail ∧ strict h dir lim front = some (ys,out)) ∧
      ∃ x r, parseGeneric raw = some (x,r) ∧ x.cpp ∧ x.rust := by
  rw [Entry.accessible data,split data dir]

theorem refused (data : Inverse.Bytes raw) (dir : Bool) :
    Entry.next h lim raw = none ↔
      (∀ front suffix, raw = front ++ suffix → strict h dir lim front = none) ∨
      ¬ ∃ x r, parseGeneric raw = some (x,r) ∧ x.cpp ∧ x.rust := by
  constructor
  · intro n
    by_cases c : ∃ x r, parseGeneric raw = some (x,r) ∧ x.cpp ∧ x.rust
    · left
      intro front suffix eq
      cases p : strict h dir lim front with
      | none => rfl
      | some pair =>
        obtain ⟨_,_⟩ := pair
        obtain ⟨v,f,_⟩ := (admitted data dir).mpr ⟨⟨front,eq,p⟩,c⟩
        rw [n] at f;contradiction
    · exact Or.inr c
  · intro bad
    cases p : Entry.next h lim raw with
    | none => rfl
    | some pair =>
      obtain ⟨v,t⟩ := pair
      obtain ⟨⟨front,span,read⟩,gate⟩ := (admitted data dir).mp ⟨v,p,rfl,rfl⟩
      rcases bad with none | fail
      · rw [none front t span] at read;contradiction
      · exact False.elim (fail gate)
end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.recover
#print axioms Cells.SharedGraph.Multiple.forward
#print axioms Cells.SharedGraph.Multiple.strictEq
#print axioms Cells.SharedGraph.Multiple.reject
#print axioms Cells.SharedGraph.Multiple.split
#print axioms Cells.SharedGraph.Multiple.admitted
#print axioms Cells.SharedGraph.Multiple.refused

-- Whole-frame admission and first-frame suffix accounting are separate.
open Cells.SharedGraph in
#guard
  let raw := Cells.Normal.emit false false false [0] [ordinary [] [7] []]
  (Multiple.strict (fun _ => List.replicate 32 0) true 8 raw).isSome
open Cells.SharedGraph in
#guard
  let raw := Cells.Normal.emit true true true [0] [ordinary [] [7] []]
  (Cells.Prefixes.readOne (fun _ => List.replicate 32 0) 8 (raw ++ [4,5])).map Prod.snd == some [4,5]
