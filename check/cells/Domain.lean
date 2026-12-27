import Placement
namespace Cells.SharedGraph.Multiple
open Visit Reindex
open Layered (Item)
open Cells.Union (Child)
variable {ks : List Record} {rs : List Nat} {i j : Nat} {label : Nat → List Nat}
variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs : List Child}
  {raw : List Nat} {back : Bool}

def reachableAgreement (ks : List Record) (rs : List Nat) (label : Nat → List Nat) :=
  ∀ i j, Reach ks rs i → Reach ks rs j →
    label i = label j → Forest.term ks i = Forest.term ks j

def checkSource (ks : List Record) (rs : List Nat) (label : Nat → List Nat) :=
  let slots := (Import.walk ks rs).order
  slots.all fun i => slots.all fun j =>
    decide (label i = label j → Forest.term ks i = Forest.term ks j)

theorem sourceIff (g : Forest.Good ks rs) :
    checkSource ks rs label = true ↔ reachableAgreement ks rs label := by
  simp only [checkSource,List.all_eq_true,Import.domain g.valid g.starts,decide_eq_true_eq]
  exact ⟨fun p i j a b => p i a j b,fun p i a j b => p i j a b⟩

theorem pickedLive (g : Forest.Good ks rs) (hi : i < (Import.load ks rs).2.length) :
    Reach ks rs (pick ks rs i) := by
  have a : i < (retained ks rs).length := by
    simpa [Import.load,Import.merge,Import.compact,retained] using hi
  have b := (Import.retainedIff.mp (List.getElem_mem a)).1
  have u : (retained ks rs)[i] < (Import.walk ks rs).order.length := by
    simpa [Import.post,Visit.rewrite] using b
  simp only [pick,origin,List.getElem?_eq_getElem a,List.getElem?_eq_getElem u,Option.getD_some]
  exact (Import.domain g.valid g.starts).mp (List.getElem_mem u)

theorem represented (g : Forest.Good ks rs) (r : Reach ks rs i) :
    ∃ j, j < (Import.load ks rs).2.length ∧ Forest.term ks i = Forest.term ks (pick ks rs j) := by
  have m := Forest.derived g g rfl
  have d := (Weighed.imported g).1
  have b := reachBound d.valid d.starts (Reindex.mapped m r)
  exact ⟨_,b,(Forest.mapped m r).trans (picked g b).2.symm⟩

def tagOf (xs : List Child) (i : Nat) := Classes.top (Normal.view xs i)

theorem nameSlots :
    (names ks rs xs).Nodup ↔
      ∀ i j, i < (Import.load ks rs).2.length → j < (Import.load ks rs).2.length → i < j →
        tagOf xs (pick ks rs i) ≠ tagOf xs (pick ks rs j) := by
  have len : (Import.load ks rs).2.length = (retained ks rs).length := by
    simp [Import.load,Import.merge,Import.compact,retained]
  unfold names importedTable List.Nodup
  rw [List.map_reverse,List.pairwise_reverse,List.pairwise_iff_getElem,len]
  simp only [List.length_map]
  constructor
  · intro p i j hi hj lt
    have z := p i j hi hj lt
    simp only [List.getElem_map] at z
    simpa only [tagOf,pick,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some]
      using Ne.symm z
  · intro p i j hi hj lt
    simp only [List.getElem_map]
    simpa only [tagOf,pick,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some]
      using Ne.symm (p i j hi hj lt)

theorem sufficient (g : Forest.Good ks rs)
    (ok : reachableAgreement ks rs (tagOf xs)) :
    (names ks rs xs).Nodup := by
  apply nameSlots.mpr
  intro i j hi hj lt eq
  have e := ok _ _ (pickedLive g hi) (pickedLive g hj) eq
  have d := (Weighed.imported g).1
  have nd := Import.noDuplicates g.valid g.plain g.starts g.nonempty
  exact (Nat.ne_of_lt lt) (Forest.unique d.valid nd hi hj
    ((picked g hi).2.symm.trans (e.trans (picked g hj).2)))

theorem necessary (g : Forest.Good ks rs) (ev : Normal.Evaluated h lim ks xs)
    (ok : (names ks rs xs).Nodup) : reachableAgreement ks rs (tagOf xs) := by
  intro i j ri rj eq
  obtain ⟨a,ha,ea⟩ := represented g ri
  obtain ⟨b,hb,eb⟩ := represented g rj
  have lift (x y : Nat) (rx : Reach ks rs x) (hy : y < (Import.load ks rs).2.length)
      (e : Forest.term ks x = Forest.term ks (pick ks rs y)) :
      tagOf xs x = tagOf xs (pick ks rs y) :=
    congrArg Classes.top (Normal.single g.valid g.valid ev ev
      (reachBound g.valid g.starts rx) (picked g hy).1 e)
  have same := (lift _ _ ri ha ea).symm.trans (eq.trans (lift _ _ rj hb eb))
  have unique := nameSlots.mp ok
  rcases Nat.lt_trichotomy a b with lt | rfl | gt
  · exact False.elim (unique a b ha hb lt same)
  · exact ea.trans eb.symm
  · exact False.elim (unique b a hb ha gt same.symm)

theorem exactDomain (read : decode h back lim raw = some (rs,cs,xs)) :
    (∃ v, liveRun h back lim raw = some v) ↔ checkSource (cs.map Normal.key) rs (tagOf xs) = true := by
  obtain ⟨g,ev⟩ := keys read
  rw [liveDomain read,sourceIff g]
  exact ⟨necessary g ev,sufficient g⟩

def shallow (ks : List Record) (label : Nat → List Nat) (i : Nat) :=
  ((cell ks i).special,(cell ks i).odd,(cell ks i).payload,(edges ks i).map label)

def localInput (ks : List Record) (rs : List Nat) (label : Nat → List Nat) :=
  let slots := (Import.walk ks rs).order
  slots.all fun i => slots.all fun j =>
    decide (label i = label j → shallow ks label i = shallow ks label j)

theorem localIff (g : Forest.Good ks rs) :
    localInput ks rs label = true ↔ ∀ i j, Reach ks rs i → Reach ks rs j →
      label i = label j → shallow ks label i = shallow ks label j := by
  simp only [localInput,List.all_eq_true,Import.domain g.valid g.starts,decide_eq_true_eq]
  exact ⟨fun p i j a b => p i a j b,fun p i a j b => p i j a b⟩

theorem localSound (g : Forest.Good ks rs) (ok : localInput ks rs label = true) :
    reachableAgreement ks rs label := by
  have equal (n : Nat) : ∀ i j, Reach ks rs i → Reach ks rs j → label i = label j →
      Forest.grow ks n i = Forest.grow ks n j := by
    induction n with
    | zero => intros;rfl
    | succ n ih =>
      intro i j ri rj e
      have p := (localIff g).mp ok i j ri rj e
      simp only [shallow,Prod.mk.injEq] at p
      obtain ⟨a,b,c,d⟩ := p
      have eq : (edges ks i).map (Forest.grow ks n) = (edges ks j).map (Forest.grow ks n) := by
        apply Classes.mapAligned d
        intro x hx y hy same
        exact ih x y (Fixed.child g.valid g.starts ri hx) (Fixed.child g.valid g.starts rj hy) same
      unfold edges at eq
      simp only [Forest.grow,a,b,c,eq]
  exact equal ks.length

theorem localComplete (g : Forest.Good ks rs) (ev : Normal.Evaluated h lim ks xs)
    (ok : reachableAgreement ks rs (tagOf xs)) :
    localInput ks rs (tagOf xs) = true := by
  apply (localIff g).mpr
  intro i j ri rj eq
  have a := reachBound g.valid g.starts ri
  have b := reachBound g.valid g.starts rj
  obtain ⟨s,o,p,t⟩ := Forest.parts g.valid g.valid a b (ok i j ri rj eq)
  have d : (edges ks i).map (tagOf xs) = (edges ks j).map (tagOf xs) := by
    apply Mixed.lift t
    intro x hx y hy e
    exact congrArg Classes.top (Normal.single g.valid g.valid ev ev
      (Visit.forward g.valid a hx).2 (Visit.forward g.valid b hy).2 e)
  simp only [shallow,s,o,p,d]

theorem localDomain (read : decode h back lim raw = some (rs,cs,xs)) :
    (∃ v, liveRun h back lim raw = some v) ↔ localInput (cs.map Normal.key) rs (tagOf xs) = true := by
  obtain ⟨g,ev⟩ := keys read
  rw [exactDomain read,sourceIff g]
  exact ⟨localComplete g ev,localSound g⟩

def toyRows : List Item :=
  [(⟨false,false,[12],[]⟩,0,[]),(⟨false,false,[23],[]⟩,0,[])]

def toyInput (rs : List Nat) := Normal.emit false false false rs toyRows

-- An abstract assignment with one constant token. No production implementation is used.
def oneToken : Roots.Hash := fun _ => List.replicate 32 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem twoDifferent :
    (decode oneToken false 1024 (toyInput [0,1])).isSome = true ∧
    liveRun oneToken false 1024 (toyInput [0,1]) = none := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem shared :
    (liveRun oneToken false 1024 (toyInput [0,0])).isSome = true := by decide +kernel

def duplicateInput := Normal.emit false false false [0,1] (toyRows.take 1 ++ toyRows.take 1)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 900000 in
theorem duplicated :
    (liveRun oneToken false 1024 duplicateInput).isSome = true := by decide +kernel
end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.sourceIff
#print axioms Cells.SharedGraph.Multiple.pickedLive
#print axioms Cells.SharedGraph.Multiple.represented
#print axioms Cells.SharedGraph.Multiple.nameSlots
#print axioms Cells.SharedGraph.Multiple.sufficient
#print axioms Cells.SharedGraph.Multiple.necessary
#print axioms Cells.SharedGraph.Multiple.exactDomain
#print axioms Cells.SharedGraph.Multiple.localIff
#print axioms Cells.SharedGraph.Multiple.localSound
#print axioms Cells.SharedGraph.Multiple.localComplete
#print axioms Cells.SharedGraph.Multiple.localDomain
#print axioms Cells.SharedGraph.Multiple.twoDifferent
#print axioms Cells.SharedGraph.Multiple.shared
#print axioms Cells.SharedGraph.Multiple.duplicated

-- Synthetic external names only. Repetition of one root does not duplicate it.
open Cells.SharedGraph in
#guard (Multiple.liveRun Multiple.oneToken false 8 (Multiple.toyInput [0,0])).isSome
open Cells.SharedGraph in
#guard (Multiple.liveRun Multiple.oneToken false 8 (Multiple.toyInput [0,1])).isNone
