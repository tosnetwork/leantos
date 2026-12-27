import Multiple

namespace Cells.SharedGraph.Multiple
open Layered (Item Wire)
open Cells.Union (Child)

variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs : List Child}
  {raw dst rs : List Nat} {back : Bool} {es : List Replay.Event} {ts : List Stages.Phase}

theorem parsedFit (bytes : Inverse.Bytes raw) (ok : decode h back lim raw = some (rs,cs,xs)) :
    ∃ w z, Layered.fits w z rs cs := by
  obtain ⟨⟨x,_⟩,_,e⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨roots,items⟩,p,e⟩ := Option.bind_eq_some_iff.mp e
  dsimp only at e
  split at e
  · contradiction
  next guard =>
    obtain ⟨wires,_,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨table,_,e⟩ := Option.bind_eq_some_iff.mp e
    cases e
    have widths : Inverse.Widths x.w x.z := by
      simp only [Bool.or_eq_true,not_or,beq_iff_eq,decide_eq_true_eq] at guard
      unfold Inverse.Widths
      omega
    unfold Layered.parse at p
    split at p
    · rename_i roots items q
      split at p
      · cases p
        exact ⟨_,_,Normal.candidateFit bytes widths q⟩
      contradiction
    contradiction

theorem reenter {ws : List Wire}
    (g : Forest.Good (cs.map Normal.key) rs)
    (fit : Layered.fits (Normal.width rs cs) (Normal.offset true rs cs) rs cs)
    (p : cs.mapM Layered.project = some ws) (b : Layered.build h back lim 0 ws = some xs) :
    decode h back lim (Normal.emit true true true rs cs) = some (rs,cs,xs) := by
  obtain ⟨r,pr,_⟩ := Prefixes.generic (idx:=true) (crc:=true) (cache:=true) (tail:=[]) fit
  rw [List.append_nil] at pr
  let w := Normal.width rs cs
  let z := Normal.offset true rs cs
  have starts : rs.all (· < cs.length) = true := by
    simpa [Visit.starts] using g.starts
  have space : Normal.scale true (0+(cs.flatMap (Layered.wire w)).length) < 256^z := by
    rw [Nat.zero_add]
    exact Width.fit (Normal.lengthOf true rs cs)
  have caps := Normal.capacity true w (rs ++ cs.flatMap (fun c => c.1.refs)) 0 0 cs z fit.2.2.1 space
  have index := (List.all_eq_true (p:=fun k => decide (k < 256^z))).mpr
    (fun k hk => decide_eq_true (caps k hk))
  unfold decode Normal.emit
  rw [pr]
  simp only [Option.bind_eq_bind,Option.bind_some,Prefixes.fields,Layered.roundtrip _ _ _ _ _ _ _ fit]
  split
  · rename_i guard
    have nz : rs.isEmpty = false := by cases rs with
      | nil => exact False.elim (g.nonempty rfl)
      | cons => rfl
    unfold w z at index
    simp only [nz,starts,index,Bool.not_true,Bool.and_false,
      Bool.false_or,Bool.or_false,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at guard
    obtain ⟨_,_,_,_,_⟩ := fit
    omega
  simp [p,b]

open Weighed in
theorem editsFit {items : List Item} {rs : List Nat} {ws : List Wire}
    (starts : Forest.Good (items.map Normal.key) rs)
    (fit : Layered.fits (Normal.width rs items) (Normal.offset true rs items) rs items)
    (p : items.mapM Layered.project = some ws) (b : Layered.build h false lim 0 ws = some xs)
    (flags : List Bool) :
    ∃ out wires, decorate h lim items flags = some out ∧
      out.map Normal.key = items.map Normal.key ∧
      Layered.fits (Normal.width rs out) (Normal.offset true rs out)
        rs out ∧
      out.mapM Layered.project = some wires ∧
      ∀ back, Layered.build h back lim 0 wires = some xs := by
  let w := Normal.width rs items
  let f := StoredGraph.supply (selected flags) xs
  let edited := StoredGraph.put f 0 items
  let off := Normal.offset true rs edited
  have eq : edited.length = items.length := (StoredGraph.shape _ _).1
  have weq : Normal.width rs edited = w := by simp only [Normal.width,eq,w]
  have agreed := StoredGraph.supplied (selected flags) xs
  obtain ⟨a,d,_,_,n,nr,_,refs,v⟩ := fit
  have good : ∀ x ∈ edited, Layered.valid w x :=
    fun x mem => (StoredGraph.preserve p b v f agreed x mem).1
  have volumeBound := volume good d
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil rs starts.nonempty
  have pos : j < items.length := by simpa only [List.length_map] using starts.starts _ hj
  have mini := Layered.minSize w edited
  have bound := (Width.capacity _ 4).mp (Nat.le_trans ((Width.capacity _ w).mpr n) d)
  have size : 0 < Normal.lengthOf true rs edited ∧ Normal.lengthOf true rs edited < 256^8 := by
    unfold Normal.lengthOf Normal.scale
    rw [weq]
    simp only [ite_true]
    omega
  have lo : 0 < off := Width.positive size.1
  have hi : off ≤ 8 := (Width.capacity _ _).mpr size.2
  have body : (edited.flatMap (Layered.wire w)).length < 256^off := by
    have q := Width.fit (Normal.lengthOf true rs edited)
    change Normal.lengthOf true rs edited < 256^off at q
    unfold Normal.lengthOf Normal.scale at q
    rw [weq] at q
    simp only [ite_true] at q
    omega
  have dst : Layered.fits w off rs edited := ⟨a,d,lo,hi,eq ▸ n,nr,body,refs,good⟩
  refine ⟨edited,StoredGraph.rows f 0 ws,?_,(StoredGraph.shape _ _).2.1,?_,
    StoredGraph.projection p f 0,?_⟩
  · simp only [decorate,p,b,Option.bind_eq_bind,Option.bind_some];rfl
  · rw [weq];exact dst
  · intro dir
    have q := StoredGraph.rebuild b f
    rw [show StoredGraph.agrees f 0 xs = true from agreed] at q
    cases dir
    · exact q
    rw [←Layered.agree];exact q


theorem preserved (bytes : Inverse.Bytes raw)
    (read : decode h back lim raw = some (rs,cs,xs))
    (runOK : run h back lim raw = some (es,ts,dst)) :
    let a := Weighed.arrange cs rs
    ∃ out ys, out.map Normal.key = a.body.map Normal.key ∧
      (∀ dir, decode h dir lim dst = some (a.starts,out,ys)) ∧
      Layered.lookup ys a.starts = Layered.lookup xs rs := by
  obtain ⟨_,_,fit⟩ := parsedFit bytes read
  obtain ⟨ys,ws,p,b,o⟩ := transported read
  have good := (keys read).1
  have available := Normal.available good
  have valid := Normal.fits available (Normal.outputLegal (cache:=true) good fit)
  rw [← Weighed.canonical] at available valid
  obtain ⟨out,wires,d,k,f,t,q⟩ := editsFit available valid p b (Weighed.arrange cs rs).flags
  have wr := ((rawUnique read).mp runOK).2
  simp only [Weighed.write,d,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq] at wr
  refine ⟨out,ys,k,?_,o.symm⟩
  intro dir
  rw [← wr]
  rw [← k] at available
  exact reenter available f t (q dir)

def description (w : Wire) (links : List Child) : Prop :=
  match w.kind with
  | .proof => ∃ a, links = [a] ∧ w.tag = a.1 / 2 ∧ w.payload = Levels.payload a.2
  | .update => ∃ a b, links = [a,b] ∧ w.tag = (a.1 ||| b.1) / 2 ∧
      w.payload = 4 :: Special.fields [Levels.atSlot a.2 0,Levels.atSlot b.2 0]
  | .library => links = [] ∧ w.tag = 0 ∧ w.payload.length = 33 ∧ w.payload.head? = some 2
  | .branch fields => links = [] ∧ w.tag > 0 ∧ fields.length = Levels.count w.tag ∧
      fields.all Admit.good = true ∧ w.payload = Levels.fields w.tag fields
  | .ordinary => links.length ≤ 4 ∧ w.tag = Union.mask links

theorem layout {w : Wire} {links : List Child} (ok : Layered.layout w links = true) :
    description w links := by
  cases e : w.kind with
  | proof =>
    match links with
    | [] => simp [Layered.layout,e] at ok
    | [a] => simp [Layered.layout,e] at ok;simp [description,e,ok]
    | _::_::_ => simp [Layered.layout,e] at ok
  | update =>
    have n : links.length = 2 := by simp [Layered.layout,e] at ok;exact ok.1.1
    cases links with
    | nil => contradiction
    | cons a tail =>
      cases tail with
      | nil => simp at n
      | cons b rest =>
        simp at n
        subst rest
        simp [Layered.layout,e,Union.maskUpdate,Union.childFields] at ok
        simp only [description,e]
        exact ⟨a,b,rfl,ok⟩
  | library => simpa [description,Layered.layout,e,and_assoc] using ok
  | branch fields => simpa [description,Layered.layout,e,and_assoc] using ok
  | ordinary => simpa [description,Layered.layout,e] using ok

theorem everyRow (read : decode h back lim raw = some (rs,cs,xs))
    {i : Nat} {item : Item} (pos : cs[i]? = some item) :
    ∃ w y, Layered.project item = some w ∧ xs[i]? = some y ∧
      description w (Layered.lookup xs w.refs) ∧
      y.1 = w.tag ∧ (w.stored = [] ∨ w.stored = Special.fields y.2) ∧
      ∀ j ≤ 3, (Levels.get y.1 y.2 j).1 ≤ lim := by
  have len := (keys read).2.1
  obtain ⟨⟨x,_⟩,_,e⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨roots,items⟩,_,e⟩ := Option.bind_eq_some_iff.mp e
  dsimp only at e
  split at e
  · contradiction
  next =>
    obtain ⟨wires,p,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨table,b,e⟩ := Option.bind_eq_some_iff.mp e
    cases e
    obtain ⟨w,slot,pr⟩ := (Normal.projectAt p).2 i item pos
    have ix : i < xs.length := by
      simpa [len] using (List.getElem?_eq_some_iff.mp pos).choose
    have step := (Layered.exactSlot b slot).2
    rw [List.getElem?_eq_getElem ix] at step
    obtain ⟨_,lay,tag,_,_,_,s,depth⟩ := Layered.rowInfo step
    exact ⟨w,_,pr,List.getElem?_eq_getElem ix,layout lay,tag,s,depth⟩

theorem destination (bytes : Inverse.Bytes raw)
    (ok : run h back lim raw = some (es,ts,dst)) :
    ∃ roots items table outRoots outItems outTable,
      decode h back lim raw = some (roots,items,table) ∧
      (∀ dir, decode h dir lim dst = some (outRoots,outItems,outTable)) ∧
      Layered.lookup outTable outRoots = Layered.lookup table roots := by
  obtain ⟨rs,cs,xs,read,_⟩ := domain.mp ⟨_,ok⟩
  obtain ⟨out,ys,_,r,eq⟩ := preserved bytes read ok
  exact ⟨rs,cs,xs,_,out,ys,read,r,eq⟩
end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.parsedFit
#print axioms Cells.SharedGraph.Multiple.reenter
#print axioms Cells.SharedGraph.Multiple.editsFit
#print axioms Cells.SharedGraph.Multiple.preserved
#print axioms Cells.SharedGraph.Multiple.layout
#print axioms Cells.SharedGraph.Multiple.everyRow
#print axioms Cells.SharedGraph.Multiple.destination

-- Read the actual writer result in the other direction and check truncation.
open Cells.SharedGraph in
#guard
  let h := fun _ : List Nat => List.replicate 32 0
  let raw := Cells.Normal.emit false false false [0] [ordinary [] [7] []]
  match Multiple.run h false 8 raw with
  | some (_,_,dst) => (Multiple.decode h true 8 dst).isSome
  | none => false
open Cells.SharedGraph in
#guard
  let raw := Cells.Normal.emit true true true [0] [ordinary [] [8] []]
  (Multiple.decode (fun _ => List.replicate 32 0) false 8 raw.dropLast).isNone
