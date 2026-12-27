import R13Admission
namespace Cells.SharedGraph.Multiple
open Layered (Item)
open Cells.Union (Child)
open Prefixes (parseGeneric fields)
variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs : List Child}
  {raw rs : List Nat} {back : Bool}

inductive Decision where
  | unavailable
  | over
  | level
  | accept (roots used : Nat)
  deriving DecidableEq, Repr

def capacity (rust : Bool) (limit : Nat) := if rust then min limit 16384 else limit

def decideRoots (rust : Bool) (limit n used : Nat) (values : List Child) :=
  if n > capacity rust limit then Decision.over
  else if !rust && !(values.all (fun y => y.1 == 0)) then Decision.level
  else Decision.accept n used

-- Project the root-count and root-level decisions on a complete first frame.
def checkFirst (rust : Bool) (limit : Nat) (h : Roots.Hash) (back : Bool) (lim : Nat)
    (input : List Nat) :=
  if !rust && input.isEmpty then Decision.accept 0 0 else
  match parseGeneric input with
  | none => .unavailable
  | some (x,_) =>
    if x.total > input.length then .unavailable else
    if x.roots.length > capacity rust limit then .over else
    match decode h back lim (input.take x.total) with
    | none => .unavailable
    | some (roots,_,table) => decideRoots rust limit x.roots.length x.total (Layered.lookup table roots)

theorem header (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (tail : List Nat) :
    ∃ x r, parseGeneric (raw ++ tail) = some (x,r) ∧ x.total = raw.length ∧
      x.roots = rs ∧ x.n = cs.length ∧ x.data ≤ (266+4*x.w)*x.n ∧
      raw.length ≤ 30 + rs.length*4 + cs.length*290 ∧ 0 < raw.length := by
  obtain ⟨⟨x,_⟩,_,e⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨roots,items⟩,p,e⟩ := Option.bind_eq_some_iff.mp e
  dsimp only at e
  split at e
  · contradiction
  next guard =>
    obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp e
    cases e
    have widths : Inverse.Widths x.w x.z := by
      simp only [Bool.or_eq_true,not_or,beq_iff_eq,decide_eq_true_eq] at guard
      unfold Inverse.Widths
      omega
    have wire := Layered.exactFrame _ _ _ _ _ _ _ _ p
    have fit : Layered.fits x.w x.z rs cs := by
      unfold Layered.parse at p
      split at p
      · rename_i roots items q
        split at p
        · cases p
          exact Normal.candidateFit bytes widths q
        contradiction
      contradiction
    obtain ⟨r,a,_⟩ := Prefixes.generic (idx:=x.idx) (crc:=x.crc) (cache:=x.cache) (tail:=tail) fit
    rw [wire] at a
    refine ⟨_,_,a,?_,rfl,rfl,Prefixes.capacity fit.2.2.2.2.2.2.2.2,?_,?_⟩
    · rw [←wire,Prefixes.size];rfl
    · rw [←wire];exact Prefixes.cost fit
    · rw [←wire,Prefixes.size];omega

theorem projection (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (tail : List Nat) (rust : Bool) (limit : Nat) :
    checkFirst rust limit h back lim (raw ++ tail) =
      decideRoots rust limit rs.length raw.length (Layered.lookup xs rs) := by
  obtain ⟨x,r,p,t,f,_,_,_,pos⟩ := header bytes read tail
  have ne : (raw ++ tail).isEmpty = false := by cases raw <;> simp_all only [List.length_nil,
    Nat.lt_irrefl,List.cons_append,List.isEmpty_cons]
  unfold checkFirst
  simp only [ne,Bool.and_false,Bool.false_eq_true,↓reduceIte,p,t,f,List.length_append,
    List.take_left,read,decideRoots]
  split <;> split <;> first | omega | rfl | simp_all

theorem overIff (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (tail : List Nat) (rust : Bool) (limit : Nat) :
    checkFirst rust limit h back lim (raw ++ tail) = .over ↔
      limit < rs.length ∨ (rust = true ∧ 16384 < rs.length) := by
  rw [projection bytes read]
  cases rust <;> simp [decideRoots,capacity] <;> first | omega | (split <;> simp_all <;> omega)

theorem cpp (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (tail : List Nat) (limit : Nat) :
    checkFirst false limit h back lim (raw ++ tail) = .accept rs.length raw.length ↔
      rs.length ≤ limit ∧ (Prefixes.convert h lim raw).isSome = true := by
  rw [projection bytes read,← strictEq h back]
  simp only [strict,read,Option.bind_eq_bind,Option.bind_some,decideRoots,capacity]
  cases e : (Layered.lookup xs rs).all (fun y => y.1 == 0) <;> simp
  split <;> simp

theorem rust (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (tail : List Nat) (limit : Nat) :
    checkFirst true limit h back lim (raw ++ tail) = .accept rs.length raw.length ↔
      rs.length ≤ limit ∧ rs.length ≤ 16384 := by
  rw [projection bytes read]
  simp [decideRoots,capacity] <;> omega

theorem empty (h : Roots.Hash) (lim cap : Nat) (back : Bool) :
    checkFirst false cap h back lim [] = .accept 0 0 ∧
      checkFirst true cap h back lim [] = .unavailable := by
  exact ⟨rfl,rfl⟩

-- The direct C++ call checks its entire supplied span. The count check
-- precedes CRC, which precedes the wrapper's level test.
def wholeCpp (limit : Nat) (h : Roots.Hash) (back : Bool) (lim : Nat) (input : List Nat) :=
  let first := checkFirst false limit h back lim input
  if first == .over then some Decision.over
  else if ((parseGeneric input).map (fun v => v.1.crc)).getD false && !Boundary.crcOk input
       then none else some first

theorem whole (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (tail : List Nat) (limit : Nat) :
    ∃ x r, parseGeneric (raw ++ tail) = some (x,r) ∧
      wholeCpp limit h back lim (raw ++ tail) =
        if limit < rs.length then some Decision.over
        else if x.crc && !Boundary.crcOk (raw ++ tail) then none
        else if (Layered.lookup xs rs).all (fun y => y.1 == 0)
        then some (.accept rs.length raw.length) else some .level := by
  obtain ⟨x,r,p,_⟩ := header bytes read tail
  refine ⟨x,r,p,?_⟩
  rw [wholeCpp,projection bytes read]
  by_cases b : limit < rs.length
  · simp [decideRoots,capacity,b]
  cases e : (Layered.lookup xs rs).all (fun y => y.1 == 0) <;>
    simp [decideRoots,capacity,b,e,p] <;> rfl
end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.header
#print axioms Cells.SharedGraph.Multiple.projection
#print axioms Cells.SharedGraph.Multiple.overIff
#print axioms Cells.SharedGraph.Multiple.cpp
#print axioms Cells.SharedGraph.Multiple.rust
#print axioms Cells.SharedGraph.Multiple.empty
#print axioms Cells.SharedGraph.Multiple.whole

-- The built-in ceiling and the separate level check.
open Cells.SharedGraph in
#guard decide (Multiple.decideRoots true 20000 16385 3 [] = .over)
open Cells.SharedGraph in
#guard decide (Multiple.decideRoots false 1 1 3 [(1,[])] = .level)
