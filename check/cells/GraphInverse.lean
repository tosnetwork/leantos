import SharedGraph
namespace Cells.SharedGraph
open Cells.PrunedChain
open Roots (Hash)
open Cells.Union (Child)
open Layered (Item Wire)
variable {b lim : Nat} {h : Hash} {cs : List Item} {ws : List Wire} {ys : List Child}
  {x : Child} {w : Wire} {c : Item} {raw : List Nat} {back : Bool}

-- No mask, field count, reference order or payload size assumption.
def family (c : Item) :=
  c.1.odd = false ∧ c.2.2 = [] ∧ (c.1.special = true → c.1.payload.head? = some 1)

theorem recoverNode (g : Graph h (b+1) cs ws ys) (m : Nat) (p js : List Nat)
    (ok : Layered.valid 1 (⟨false,false,p,js⟩,m,[]))
    (refs : ∀ j ∈ js, b+1 ≤ j ∧ j < b+1+ys.length)
    (step : Layered.step h false lim ⟨.ordinary,m,2*p.length,p,js,[]⟩ (links b ys js) = some x) :
    Graph h b ((⟨false,false,p,js⟩,m,[])::cs) (⟨.ordinary,m,2*p.length,p,js,[]⟩::ws) (x::ys) := by
  obtain ⟨_,layout,t,v,_⟩ := Layered.rowInfo step
  simp [Layered.layout] at layout
  have tag : m = Union.mask (links b ys js) := layout.2
  have res : x = parent h (links b ys js) p := by
    subst m
    exact Prod.ext t v
  obtain ⟨⟨⟨few,_,size,bytes⟩,_⟩,_,_⟩ := ok
  have len : p.length ≤ 127 := by simp at size;omega
  rw [res,tag]
  exact Graph.node g p js bytes len few refs

theorem recoverLeaf (g : Graph h (b+1) cs ws ys) (m q : Nat) (data js : List Nat)
    (step : Layered.step h false lim
      ⟨.branch (Layered.values m data),m,2*(1::q::data).length,1::q::data,js,[]⟩
      (links b ys js) = some x) :
    Graph h b ((⟨true,false,1::q::data,js⟩,m,[])::cs)
      (⟨.branch (Layered.values m data),m,2*(1::q::data).length,1::q::data,js,[]⟩::ws)
      (x::ys) := by
  obtain ⟨small,layout,t,v,_⟩ := Layered.rowInfo step
  simp only [Layered.layout,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,links,
    List.length_map,List.length_eq_zero_iff] at layout
  obtain ⟨⟨⟨⟨empty,pos⟩,count⟩,good⟩,eq⟩ := layout
  have valid : Special.valid (Layered.values m data) :=
    fun a ha => (Admit.goodIff _).mp (List.all_eq_true.mp good a ha)
  have res : x = (m,Levels.anchor h m (Layered.values m data)) := Prod.ext t v
  rw [res,empty,eq]
  exact Graph.leaf g valid count ⟨pos,small⟩

theorem recoverRow (g : Graph h (b+1) cs ws ys) (scope : family c)
    (ok : Layered.valid 1 c) (proj : Layered.project c = some w)
    (refs : ∀ j ∈ w.refs, b+1 ≤ j ∧ j < b+1+ys.length)
    (step : Layered.step h false lim w (links b ys w.refs) = some x) :
    Graph h b (c::cs) (w::ws) (x::ys) := by
  obtain ⟨⟨sp,odd,p,js⟩,m,s⟩ := c
  obtain ⟨oddEq,stored,kind⟩ := scope
  dsimp only at oddEq stored kind
  subst odd s
  cases sp with
  | false =>
    change some (⟨.ordinary,m,2*p.length,p,js,[]⟩ : Wire) = some w at proj
    cases proj
    exact recoverNode g m p js ok refs step
  | true =>
    specialize kind rfl
    cases p with
    | nil => contradiction
    | cons a tail =>
      change some a = some 1 at kind
      cases kind
      cases tail with
      | nil => contradiction
      | cons q data =>
        change some (⟨.branch (Layered.values m data),m,2*(1::q::data).length,
          1::q::data,js,[]⟩ : Wire) = some w at proj
        cases proj
        exact recoverLeaf g m q data js step

theorem recoverTable (scope : ∀ c ∈ cs, family c) (ok : ∀ c ∈ cs, Layered.valid 1 c)
    (proj : cs.mapM Layered.project = some ws)
    (built : Layered.build h false lim b ws = some ys) :
    Graph h b cs ws ys ∧ ∀ y ∈ ys, validDepth lim y := by
  induction cs generalizing ws ys b with
  | nil =>
    simp at proj
    subst ws
    simp [Layered.build] at built
    subst ys
    exact ⟨Graph.nil _,by simp⟩
  | cons a cs ih =>
    rw [List.mapM_cons] at proj
    obtain ⟨w,p,more⟩ := Option.bind_eq_some_iff.mp proj
    obtain ⟨rows,ps,last⟩ := Option.bind_eq_some_iff.mp more
    cases last
    rw [Layered.build] at built
    obtain ⟨suffix,e,next⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨children,f,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨out,s,done⟩ := Option.bind_eq_some_iff.mp next
    cases done
    obtain ⟨g,d⟩ := ih (fun c hc => scope c (by simp [hc])) (fun c hc => ok c (by simp [hc])) ps e
    obtain ⟨refs,rfl⟩ := Layered.linkIff.mp f
    have upper := (Layered.rowInfo s).2.2.2.2.2.2.2
    refine ⟨recoverRow g (scope _ (by simp)) (ok _ (by simp)) p refs s,?_⟩
    refine List.forall_mem_cons.mpr ⟨?_,d⟩
    simp only [validDepth,Levels.within,List.all_eq_true,decide_eq_true_eq]
    exact fun j hj => upper j (by have := List.mem_range.mp hj;omega)

-- This predicate imposes no successful parse. The low-level decoder
-- ignores roots, so a single root and a nonempty table are explicit.
def inScope (raw : List Nat) :=
  ∀ rs cs, Layered.parse false false false 1 2 raw = some (rs,cs) →
    rs = [0] ∧ cs ≠ [] ∧ ∀ c ∈ cs, family c

def represented (h : Hash) (lim : Nat) (raw : List Nat) (ys : List Child) :=
  ∃ cs ws, cs ≠ [] ∧ cs.length ≤ 255 ∧
    Layered.frame false false false 1 2 [0] cs = raw ∧
    Graph h 0 cs ws ys ∧ ∀ y ∈ ys, validDepth lim y

theorem inverse (bytes : Inverse.Bytes raw) (scope : inScope raw)
    (success : decode h back lim raw = some ys) : represented h lim raw ys := by
  obtain ⟨⟨rs,items⟩,p,e⟩ := Option.bind_eq_some_iff.mp success
  obtain ⟨rfl,ne,f⟩ := scope rs items p
  obtain ⟨wires,proj,built⟩ := Option.bind_eq_some_iff.mp e
  have fit : Layered.fits 1 2 [0] items := by
    unfold Layered.parse at p
    split at p
    · rename_i roots' items' q
      split at p
      · cases p
        exact Normal.candidateFit bytes (by unfold Inverse.Widths; decide) q
      contradiction
    contradiction
  have both : Layered.build h false lim 0 wires = some ys := by
    cases back
    · exact built
    rw [Layered.agree]
    exact built
  have count := fit.2.2.2.2.1
  refine ⟨items,wires,ne,?_,Layered.exactFrame _ _ _ _ _ _ _ _ p,
    recoverTable f fit.2.2.2.2.2.2.2.2 proj both⟩
  simp at count
  omega

theorem scopeOfGraph (g : Graph h b cs ws ys) : ∀ c ∈ cs, family c := by
  induction g with
  | nil => simp
  | leaf rest ok n hm ih =>
    exact List.forall_mem_cons.mpr ⟨by simp [family,Leaf.cut,Levels.fields],ih⟩
  | node rest p js bp len few refs ih =>
    exact List.forall_mem_cons.mpr ⟨by simp [family,ordinary],ih⟩

theorem characterization (bytes : Inverse.Bytes raw) (v : Parent.labels h)
    (small : lim < 65536) (back : Bool) :
    inScope raw ∧ decode h back lim raw = some ys ↔ represented h lim raw ys := by
  refine ⟨fun x => inverse bytes x.1 x.2,?_⟩
  rintro ⟨items,wires,ne,count,rfl,g,d⟩
  constructor
  · intro rs cs p
    obtain ⟨k,u⟩ := sizes g (by simpa)
    have fit : Layered.fits 1 2 [0] items := by
      refine ⟨by decide,by decide,by decide,by decide,?_,by decide,?_,by simp,u⟩ <;>
        simp [-List.length_flatMap] <;> omega
    rw [Layered.roundtrip _ _ _ _ _ _ _ fit] at p
    cases p
    exact ⟨rfl,ne,scopeOfGraph g⟩
  · rw [decodeGraph g count ne v small back]
    split
    · rfl
    · contradiction

def allowed (c : Item) : Bool :=
  !c.1.odd && c.2.2.isEmpty && (!c.1.special || c.1.payload.head? == some 1)

theorem allowedIff (c : Item) : allowed c = true ↔ family c := by
  cases e : c.1.special <;> simp [allowed,family,e,and_assoc]

def readFamily (h : Hash) (back : Bool) (lim : Nat) (raw : List Nat) := do
  let (rs,cs) ← Layered.parse false false false 1 2 raw
  if rs == [0] && !cs.isEmpty && cs.all allowed then
    let rows ← cs.mapM Layered.project
    Layered.build h back lim 0 rows
  else none

theorem checked (back : Bool) :
    readFamily h back lim raw = some ys ↔
      inScope raw ∧ decode h back lim raw = some ys := by
  unfold readFamily decode inScope
  cases e : Layered.parse false false false 1 2 raw with
  | none => simp
  | some a =>
    obtain ⟨rs,cs⟩ := a
    simp only [Option.bind_eq_bind,Option.bind_some,Option.some.injEq,
      Prod.mk.injEq]
    have ne : (!cs.isEmpty) = true ↔ cs ≠ [] := by cases cs <;> simp
    split
    · rename_i guard; simp only [Bool.and_eq_true,beq_iff_eq,ne,List.all_eq_true,allowedIff] at guard
      exact ⟨fun b => ⟨by rintro _ _ ⟨rfl,rfl⟩;exact ⟨guard.1.1,guard.1.2,guard.2⟩,b⟩,fun t => t.2⟩
    · rename_i bad; simp only [Bool.and_eq_true,beq_iff_eq,ne,List.all_eq_true,allowedIff] at bad
      constructor
      · intro e;contradiction
      · intro t
        have g := t.1 rs cs ⟨rfl,rfl⟩
        exact False.elim (bad ⟨⟨g.1,g.2.1⟩,g.2.2⟩)

theorem readIff (bytes : Inverse.Bytes raw) (v : Parent.labels h)
    (small : lim < 65536) (back : Bool) :
    readFamily h back lim raw = some ys ↔ represented h lim raw ys :=
  (checked back).trans (characterization bytes v small back)
end Cells.SharedGraph
#print axioms Cells.SharedGraph.recoverNode
#print axioms Cells.SharedGraph.recoverLeaf
#print axioms Cells.SharedGraph.recoverRow
#print axioms Cells.SharedGraph.recoverTable
#print axioms Cells.SharedGraph.inverse
#print axioms Cells.SharedGraph.scopeOfGraph
#print axioms Cells.SharedGraph.characterization
#print axioms Cells.SharedGraph.allowedIff
#print axioms Cells.SharedGraph.checked
#print axioms Cells.SharedGraph.readIff

open Cells.SharedGraph in
#guard allowed (Cells.PrunedChain.Leaf.cut 1 [(258,List.replicate 32 7)] [])
open Cells.SharedGraph in
#guard !allowed (⟨true,false,[2],[]⟩,0,[])
