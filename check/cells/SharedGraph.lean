import PrunedChain
namespace Cells.SharedGraph
open Cells.PrunedChain
open Roots (Observation Hash)
open Cells.Union (Child)
open Layered (Item Wire)
variable {m b lim : Nat} {xs : List Observation} {h : Hash}
  {cs : List Item} {ws : List Wire} {ys : List Child}

def links (b : Nat) (ys : List Child) (js : List Nat) :=
  js.map fun j => ys[j-(b+1)]?.getD (0,[])

def branchWire (m : Nat) (xs : List Observation) : Wire :=
  ⟨.branch xs,m,2*(Levels.fields m xs).length,Levels.fields m xs,[],[]⟩

def ordinary (as : List Child) (p js : List Nat) : Item :=
  (⟨false,false,p,js⟩,Union.mask as,[])

def parent (h : Hash) (as : List Child) (p : List Nat) : Child :=
  (Union.mask as,Union.observe h false as p (2*p.length))

-- Indices are absolute. Any suffix position may be reused, including by siblings.
inductive Graph (h : Hash) : Nat → List Item → List Wire → List Child → Prop where
  | nil (b : Nat) : Graph h b [] [] []
  | leaf {b : Nat} {cs : List Item} {ws : List Wire} {ys : List Child} {m : Nat} {xs : List Observation} (rest : Graph h (b+1) cs ws ys) (ok : Special.valid xs)
      (n : xs.length = Levels.count m) (hm : 0 < m ∧ m < 8) :
      Graph h b (Leaf.cut m xs [] :: cs) (branchWire m xs :: ws)
        ((m,Levels.anchor h m xs) :: ys)
  | node {b : Nat} {cs : List Item} {ws : List Wire} {ys : List Child} (rest : Graph h (b+1) cs ws ys) (p js : List Nat)
      (bp : Inverse.Bytes p) (len : p.length ≤ 127) (few : js.length ≤ 4)
      (refs : ∀ j ∈ js, b+1 ≤ j ∧ j < b+1+ys.length) :
      Graph h b (ordinary (links b ys js) p js :: cs)
        (Parent.row (links b ys js) p js :: ws) (parent h (links b ys js) p :: ys)

theorem linkFit (fit : Union.fits ys) (js : List Nat) (b : Nat) :
    Union.fits (links b ys js) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  cases e : ys[i-(b+1)]? with
  | none => decide
  | some a => exact fit a (List.mem_of_getElem? e)

theorem shape (g : Graph h b cs ws ys) : Union.fits ys ∧ cs.length = ys.length ∧
    cs.mapM Layered.project = some ws := by
  induction g with
  | nil => simp [Union.fits]
  | leaf rest ok n hm ih =>
    refine ⟨?_,by simp [ih.2.1],by simp [Leaf.projected ok n,branchWire,ih.2.2]⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|r
    · exact hm.2
    · exact ih.1 _ r
  | @node b _ _ _ rest p js bp len few refs ih =>
    have mask := Union.bounded (linkFit ih.1 js b)
    refine ⟨?_,by simp [ih.2.1],?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|r
      · exact mask
      · exact ih.1 _ r
    · rw [List.mapM_cons]
      simp only [ih.2.2]
      rfl

def validDepth (lim : Nat) (x : Child) := Levels.within x.1 x.2 lim = true

theorem parentDepth (fit : Union.fits ys) (b : Nat) (js p : List Nat) (h : Hash)
    (i : Nat) (hi : i ≤ 3) :
    let x := parent h (links b ys js) p
    (Levels.get x.1 x.2 i).1 = Admit.height (Union.lookup (links b ys js) i) :=
  Parent.perLevel (linkFit fit js b) p _ i hi

open Classical in
theorem leafStep (ok : Special.valid xs) (n : xs.length = Levels.count m)
    (hm : 0 < m ∧ m < 8) (v : Parent.labels h) (back : Bool) (lim : Nat) :
    Layered.step h back lim (branchWire m xs) [] =
    if validDepth lim (m,Levels.anchor h m xs) then some (m,Levels.anchor h m xs) else none := by
  have leaf := Leaf.pruned ok n hm h back lim []
  have g : Special.good (0,h (Levels.data m xs)) := ⟨by exact Nat.zero_lt_succ _,v _⟩
  simp only [g,true_or,true_and,Leaf.read,Leaf.projected ok n,Option.bind_some] at leaf
  split
  · exact leaf.mpr (by assumption)
  · rename_i no
    exact stepFailure back (branchWire m xs) [] (mt leaf.mp no)

open Classical in
theorem nodeStep (ok : Union.fits ys) (few : ys.length ≤ 4)
    (v : Parent.labels h) (small : lim < 65536) (back : Bool) (p js : List Nat) :
    Layered.step h back lim (Parent.row ys p js) ys =
    if validDepth lim (parent h ys p) then some (parent h ys p) else none := by
  have eq := (Parent.accepted ok few p js small v back).trans
    (Parent.boundary (hash:=h) ok p (2*p.length)).symm
  split
  · rename_i yes;exact eq.mpr yes
  · rename_i no
    have layout : Layered.layout (Parent.row ys p js) ys = true :=
      by simp [Parent.row,Layered.layout,few]
    have mat : Layered.make h back (Parent.row ys p js) ys =
        Union.observe h false ys p (2*p.length) := by
      cases back
      · rfl
      rw [← Layered.sameRow ok layout]
      rfl
    exact stepFailure back _ _ (by rw [mat];exact mt eq.mp no)

open Classical in
theorem build (g : Graph h b cs ws ys) (v : Parent.labels h) (small : lim < 65536)
    (back : Bool) : Layered.build h back lim b ws =
      if ∀ y ∈ ys, validDepth lim y then some ys else none := by
  induction g with
  | nil => simp [Layered.build]
  | leaf rest ok n hm ih =>
    rw [Layered.build,ih]
    simp only [List.forall_mem_cons]
    split
    · rename_i yes
      have emp : ∀ m xs, (branchWire m xs).refs = [] := by intros;rfl
      simp only [and_iff_left yes]
      simp [emp,Layered.children,leafStep ok n hm v]
      split <;> rfl
    · rename_i no;simp only [no,and_false,ite_false,Option.bind_eq_bind,Option.bind_none]
  | @node b _ _ ys rest p js bp len few refs ih =>
    have link : Layered.children (b+1) ys js = some (links b ys js) :=
      Layered.linkIff.mpr ⟨refs,rfl⟩
    have step := nodeStep (linkFit (shape rest).1 js b) (by simpa [links]) v small back p js
    rw [Layered.build,ih]
    simp only [List.forall_mem_cons]
    split
    · rename_i yes
      simp only [Option.bind_eq_bind,Option.bind_some,Parent.row] at step ⊢
      rw [link,Option.bind_some,step]
      simp only [and_iff_left yes]
      split <;> rfl
    · rename_i no;simp only [no,and_false,ite_false,Option.bind_eq_bind,Option.bind_none]

theorem sizes (g : Graph h b cs ws ys) (total : b + cs.length ≤ 255) :
    (cs.flatMap (Layered.wire 1)).length ≤ 133*cs.length ∧
    ∀ c ∈ cs, Layered.valid 1 c := by
  induction g with
  | nil => simp
  | leaf rest ok n hm ih =>
    simp only [List.length_cons] at total
    obtain ⟨k,u⟩ := ih (by omega)
    simp only [List.forall_mem_cons,List.length_cons,List.flatMap_cons,List.length_append]
    refine ⟨?_,Leaf.validItem ok n hm.2,u⟩
    have := (Levels.lengths hm.2).2.2
    simp [Layered.wire,Leaf.cut,Wide.many,Levels.width ok n,-List.length_flatMap]
    omega
  | @node b cs ws ys rest p js bp len few refs ih =>
    simp only [List.length_cons] at total
    obtain ⟨k,u⟩ := ih (by omega)
    simp only [List.forall_mem_cons,List.length_cons,List.flatMap_cons,List.length_append]
    refine ⟨?_,?_,u⟩
    · simp [Layered.wire,ordinary,-List.length_flatMap]
      have many : ∀ rs : List Nat, (Wide.many 1 rs).length = rs.length := by
        intro rs
        induction rs with
        | nil => rfl
        | cons a as ih =>
          have e : (Wide.emit 1 a).length = 1 := rfl
          unfold Wide.many at ih ⊢
          rw [List.flatMap_cons,List.length_append,e,ih,Nat.add_comm,List.length_cons]
      have := many js
      omega
    · have mask := Union.bounded (linkFit (shape rest).1 js b)
      simp [Layered.valid,Wide.valid,Record.valid,ordinary,mask,few]
      refine ⟨⟨by omega,bp⟩,?_⟩
      intro j hj
      have := refs j hj
      have := (shape rest).2.1
      omega

open Classical in
theorem decodeGraph (g : Graph h 0 cs ws ys) (total : cs.length ≤ 255) (_nonempty : cs ≠ [])
    (v : Parent.labels h) (small : lim < 65536) (back : Bool) :
    decode h back lim (Layered.frame false false false 1 2 [0] cs) =
      if ∀ y ∈ ys, validDepth lim y then some ys else none := by
  obtain ⟨k,u⟩ := sizes g (by simpa)
  have fit : Layered.fits 1 2 [0] cs := by
    refine ⟨by decide,by decide,by decide,by decide,?_,by decide,?_,by simp,u⟩ <;>
      simp [-List.length_flatMap] <;> omega
  unfold decode
  rw [Layered.roundtrip _ _ _ _ _ _ _ fit]
  simp only [Option.bind_eq_bind,Option.bind_some,(shape g).2.2]
  exact build g v small back

-- The first parent refers twice to each of two independent pruned leaves.
theorem repeated (hm : 0 < m ∧ m < 8) (ok : Special.valid xs) (n : xs.length = Levels.count m)
    {k : Nat} {zs : List Observation} (hk : 0 < k ∧ k < 8) (vz : Special.valid zs)
    (nz : zs.length = Levels.count k) (h : Hash) :
    let a := (m,Levels.anchor h m xs)
    let c := (k,Levels.anchor h k zs)
    let kids := [a,c,a,c]
    Graph h 0 [ordinary kids [70] [1,2,1,2], Leaf.cut m xs [], Leaf.cut k zs []]
      [Parent.row kids [70] [1,2,1,2],branchWire m xs,branchWire k zs]
      [parent h kids [70],a,c] := by
  exact Graph.node (Graph.leaf (Graph.leaf (Graph.nil 3) vz nz hk) ok n hm)
    [70] [1,2,1,2] (by simp [Inverse.Bytes]) (by decide) (by decide) (by simp)
end Cells.SharedGraph
#print axioms Cells.SharedGraph.linkFit
#print axioms Cells.SharedGraph.shape
#print axioms Cells.SharedGraph.parentDepth
#print axioms Cells.SharedGraph.leafStep
#print axioms Cells.SharedGraph.nodeStep
#print axioms Cells.SharedGraph.build
#print axioms Cells.SharedGraph.sizes
#print axioms Cells.SharedGraph.decodeGraph
#print axioms Cells.SharedGraph.repeated

open Cells.SharedGraph in
#guard (links 3 [(1,[]),(2,[])] [4,5,4,5]).map Prod.fst == [1,2,1,2]
open Cells.SharedGraph in
#guard (ordinary [(1,[]),(2,[])] [0] [1,2]).2.1 == 3
