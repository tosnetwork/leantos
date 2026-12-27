import R13Admission
namespace Cells.SharedGraph.Multiple
open Visit
open Layered (Item)
open Cells.Union (Child)
abbrev Pairs := List (Nat × Nat)

def links (t : Pairs) : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => decide ((x,y) ∈ t) && links t xs ys
  | _,_ => false

def localPair (a b : List Record) (t : Pairs) (i j : Nat) :=
  decide (i < a.length ∧ j < b.length ∧ (cell a i).special = (cell b j).special ∧
    (cell a i).odd = (cell b j).odd ∧ (cell a i).payload = (cell b j).payload) &&
    links t (edges a i) (edges b j)

def checkPairs (a b : List Record) (rs ss : List Nat) (t : Pairs) :=
  links t rs ss && t.all (fun p => localPair a b t p.1 p.2)

variable {a b : List Record} {rs ss : List Nat} {t : Pairs}
theorem linkMap {α : Type} {f g : Nat → α}
    (ok : links t rs ss = true) (p : ∀ i j, (i,j) ∈ t → f i = g j) :
    rs.map f = ss.map g := by
  induction rs generalizing ss with
  | nil => cases ss <;> simp_all [links]
  | cons i r ih =>
    cases ss with
    | nil => contradiction
    | cons j s =>
      simp only [links,Bool.and_eq_true,decide_eq_true_eq] at ok
      rw [List.map_cons,List.map_cons,p i j ok.1,ih ok.2]

theorem soundPairs (v : Depth.Valid a) (w : Depth.Valid b)
    (ok : checkPairs a b rs ss t = true) :
    Forest.roots a rs = Forest.roots b ss := by
  obtain ⟨lr,rows⟩ := Bool.and_eq_true_iff.mp ok
  have sim (n : Nat) : ∀ i j, (i,j) ∈ t → Forest.grow a n i = Forest.grow b n j := by
    induction n with
    | zero => intros;rfl
    | succ n ih =>
      intro i j ij
      have o := List.all_eq_true.mp rows (i,j) ij
      simp only [localPair,Bool.and_eq_true,decide_eq_true_eq] at o
      obtain ⟨⟨_,_,h,k,p⟩,l⟩ := o
      have e := linkMap l ih
      unfold edges at e
      simp only [Forest.grow,h,k,p,e]
  apply linkMap lr
  intro i j ij
  have o := List.all_eq_true.mp rows (i,j) ij
  simp only [localPair,Bool.and_eq_true,decide_eq_true_eq] at o
  rw [←Forest.enough v o.1.1 b.length,←Forest.enough w o.1.2.1 a.length,Nat.add_comm]
  exact sim _ _ _ ij

def witnesses (a b : List Record) : Pairs :=
  (List.range a.length).flatMap fun i =>
    ((List.range b.length).filter fun j => decide (Forest.term a i = Forest.term b j)).map fun j => (i,j)

theorem member {i j : Nat} : (i,j) ∈ witnesses a b ↔
    i < a.length ∧ j < b.length ∧ Forest.term a i = Forest.term b j := by
  simp [witnesses]

theorem linked (u : starts a rs) (v : starts b ss)
    (same : Forest.roots a rs = Forest.roots b ss) :
    links (witnesses a b) rs ss = true := by
  unfold Forest.roots at same
  induction rs generalizing ss with
  | nil => cases ss <;> simp_all [links]
  | cons i r ih =>
    cases ss with
    | nil => contradiction
    | cons j s =>
      obtain ⟨h,k⟩ := List.cons.inj same
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (member.mpr
        ⟨u i (by simp),v j (by simp),h⟩),ih (fun x hx => u x (by simp [hx]))
          (fun y hy => v y (by simp [hy])) k⟩

theorem completePairs (v : Forest.Good a rs) (w : Forest.Good b ss)
    (same : Forest.roots a rs = Forest.roots b ss) :
    checkPairs a b rs ss (witnesses a b) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨linked v.starts w.starts same,List.all_eq_true.mpr ?_⟩
  rintro ⟨i,j⟩ hij
  obtain ⟨p,q,e⟩ := member.mp hij
  obtain ⟨x,y,z,s⟩ := Forest.parts v.valid w.valid p q e
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨p,q,x,y,z⟩,linked
    (fun _ h => (Visit.forward v.valid p h).2) (fun _ h => (Visit.forward w.valid q h).2) s⟩

variable {h : Roots.Hash} {lim : Nat} {cs ds : List Item} {xs ys : List Child}
  {raw alt dst other : List Nat} {back dir : Bool}
  {es fs : List Replay.Event} {ts us : List Stages.Phase}

theorem pairIff (left : decode h back lim raw = some (rs,cs,xs))
    (right : decode h dir lim alt = some (ss,ds,ys)) :
    (∃ cert, checkPairs (cs.map Normal.key) (ds.map Normal.key) rs ss cert = true) ↔
      forest cs rs = forest ds ss := by
  have v := (keys left).1
  have w := (keys right).1
  exact ⟨fun ⟨_,p⟩ => soundPairs v.valid w.valid p,fun same => ⟨_,completePairs v w same⟩⟩

theorem relabeled (left : decode h back lim raw = some (rs,cs,xs))
    (right : decode h dir lim alt = some (ss,ds,ys))
    (cert : checkPairs (cs.map Normal.key) (ds.map Normal.key) rs ss t = true) :
    liveRun h back lim raw = liveRun h dir lim alt ∧
    strict h back lim raw = strict h dir lim alt ∧
    Normal.fast cs rs = Normal.fast ds ss ∧
    Layered.lookup xs rs = Layered.lookup ys ss := by
  obtain ⟨v,x⟩ := keys left
  obtain ⟨w,y⟩ := keys right
  have same := soundPairs v.valid w.valid cert
  have load := (Forest.sameLoad v w).mp same
  have values : Layered.lookup xs rs = Layered.lookup ys ss := by
    apply Mixed.lift same
    intro i hi j hj eq
    exact Normal.single v.valid w.valid x y (v.starts i hi) (w.starts j hj) eq
  have fast : Normal.fast cs rs = Normal.fast ds ss := by
    simp only [Normal.fastEq,Normal.normalize,Fixed.canonical,load]
  refine ⟨liveEquivalent left right same,?_,fast,values⟩
  simp only [strict,left,right,Option.bind_eq_bind,Option.bind_some,Normal.fastBytes,fast,values]

theorem bytePairs (bytes : Inverse.Bytes raw) (bytes' : Inverse.Bytes alt)
    (left : decode h back lim raw = some (rs,cs,xs))
    (right : decode h dir lim alt = some (ss,ds,ys))
    (a : liveRun h back lim raw = some (es,ts,dst))
    (b : liveRun h dir lim alt = some (fs,us,other)) :
    dst = other ↔ ∃ cert, checkPairs (cs.map Normal.key) (ds.map Normal.key) rs ss cert = true := by
  rw [pairIff left right,liveCanonical bytes bytes' a b]
  simp only [meaning,left,right,Option.map_some,Option.some.injEq]
end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.linkMap
#print axioms Cells.SharedGraph.Multiple.soundPairs
#print axioms Cells.SharedGraph.Multiple.member
#print axioms Cells.SharedGraph.Multiple.linked
#print axioms Cells.SharedGraph.Multiple.completePairs
#print axioms Cells.SharedGraph.Multiple.pairIff
#print axioms Cells.SharedGraph.Multiple.relabeled
#print axioms Cells.SharedGraph.Multiple.bytePairs

-- Shared links preserve multiplicity and root order.
open Cells.SharedGraph in
#guard Multiple.links [(2,1)] [2,2] [1,1]
open Cells.SharedGraph in
#guard !(Multiple.links [(2,1),(3,0)] [2,3] [0,1])
