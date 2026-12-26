import Overlay

namespace Cells.Prefixes
open Layered (Item fits frame)
open Boundary (Reader declared)
open Wide (consume)
open Cells.Union (Child)
variable {w z n lim : Nat} {bs xs rest tail rs : List Nat} {items : List Item}
  {h : Roots.Hash} {ys : List Child} {idx crc cache back : Bool}

theorem nextWord (data : Inverse.Bytes bs) (ok : consume w bs = some (n,rest)) :
    consume w (bs ++ tail) = some (n, rest ++ tail) := by
  obtain ⟨b,rfl,_⟩ := Inverse.wordRead data ok
  rw [List.append_assoc,Wide.word w n b]

theorem header (data : Inverse.Bytes bs) (pos : 0 < w)
    (ok : declared idx crc w z bs = some n) :
    declared idx crc w z (bs ++ tail) = some n := by
  obtain ⟨⟨a,s⟩,p,e⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨b,t⟩,q,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨c,u⟩,r,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨d,v⟩,g,e⟩ := Option.bind_eq_some_iff.mp e
  have ds := Inverse.dropBytes data 6
  obtain ⟨_,eq,dt⟩ := Inverse.wordRead ds p
  have du := (Inverse.wordRead dt q).2.2
  have dv := (Inverse.wordRead du r).2.2
  have len := congrArg List.length eq
  simp only [List.length_drop,List.length_append,Frame.emitLength] at len
  have enough : 6 ≤ bs.length := by omega
  simp [declared,List.drop_append_of_le_length enough,nextWord ds p,
    nextWord dt q,nextWord du r,nextWord dv g]
  simpa using e

theorem length (fit : fits w z rs items) :
    declared idx crc w z (frame idx crc cache w z rs items) =
      some (frame idx crc cache w z rs items).length := by
  simpa using Boundary.extent idx crc cache fit []

theorem cut (fit : fits w z rs items) (data : Inverse.Bytes bs)
    (split : bs ++ tail = frame idx crc cache w z rs items) (ne : tail ≠ [])
    (k : Reader) : Boundary.isolate k idx crc w z bs = none := by
  cases d : declared idx crc w z bs with
  | none => simp [Boundary.isolate,d]
  | some m =>
    have e := header (tail:=tail) data fit.1 d
    rw [split,length fit] at e
    have el := Option.some.inj e
    have ht : 0 < tail.length := List.length_pos_iff.mpr ne
    rw [←split,List.length_append] at el
    exact Boundary.short d (by omega)

theorem bytes (src : List UInt8) : Inverse.Bytes (src.map UInt8.toNat) := by
  intro b hb
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
  exact v.toNat_lt

theorem truncated {src : List UInt8}
    (ok : Layered.load h back lim idx crc cache w z (src.map UInt8.toNat) = some ys)
    (lt : n < src.length) (k : Reader) (h' : Roots.Hash) (lim' : Nat) (cache' : Bool) :
    Boundary.load h' lim' k idx crc cache' w z ((src.take n).map UInt8.toNat) = none := by
  obtain ⟨rs,items,p,f,_⟩ := Normal.source (bytes src) ok
  have add : (src.take n).map UInt8.toNat ++ (src.drop n).map UInt8.toNat =
      frame idx crc cache w z rs items := by
    rw [←List.map_append,List.take_append_drop,Layered.exactFrame _ _ _ _ _ _ _ _ p]
  have ne : (src.drop n).map UInt8.toNat ≠ [] := by
    rw [←List.length_pos_iff,List.length_map,List.length_drop]
    omega
  rw [Boundary.load,cut f (bytes _) add ne k]
  rfl

variable {u l : Nat} {ss : List Nat} {other : List Item}
  {idx' crc' cache' : Bool}

def flags (idx crc cache : Bool) (w : Nat) := Frame.flag idx crc w + cache.toNat*32

theorem bits (w4 : w ≤ 4) (u4 : u ≤ 4)
    (eq : flags idx crc cache w = flags idx' crc' cache' u) :
    idx = idx' ∧ crc = crc' ∧ cache = cache' ∧ w = u := by
  have small (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have eqb (a b : Bool) (e : a.toNat = b.toNat) : a = b := by
    cases a <;> cases b <;> simp_all
  have hc := small cache
  have hd := small cache'
  have hh := small crc
  have hi := small crc'
  unfold flags Frame.flag at eq
  exact ⟨eqb _ _ (by omega),eqb _ _ (by omega),eqb _ _ (by omega),by omega⟩

theorem fixedHead (idx crc cache : Bool) (w z : Nat) (rs : List Nat)
    (items : List Item) (extra : List Nat) :
    let raw := frame idx crc cache w z rs items ++ extra
    (raw[4]?,raw[5]?) = (some (flags idx crc cache w),some z) := by
  cases crc <;> rfl

theorem samePrefix (fit : fits w z rs items) (fit' : fits u l ss other)
    (eq : frame idx crc cache w z rs items ++ tail = frame idx' crc' cache' u l ss other) :
    idx = idx' ∧ crc = crc' ∧ cache = cache' ∧ w = u ∧ z = l ∧ tail = [] := by
  have m := fixedHead idx crc cache w z rs items tail
  have q := fixedHead idx' crc' cache' u l ss other []
  dsimp only at m q
  rw [eq] at m
  rw [List.append_nil] at q
  have e := m.symm.trans q
  simp only [Prod.mk.injEq,Option.some.injEq] at e
  obtain ⟨fe,rfl⟩ := e
  obtain ⟨rfl,rfl,rfl,rfl⟩ := bits fit.2.1 fit'.2.1 fe
  have d := Boundary.extent idx crc cache fit tail
  rw [eq,length fit'] at d
  have len := Option.some.inj d
  rw [←eq,List.length_append] at len
  have zero : tail.length = 0 := by omega
  exact ⟨rfl,rfl,rfl,rfl,rfl,List.length_eq_zero_iff.mp zero⟩

theorem proper {src : List UInt8} (h' : Roots.Hash) (lim' : Nat)
    (ok : Layered.load h back lim idx crc cache w z (src.map UInt8.toNat) = some ys)
    (lt : n < src.length) (back' : Bool) :
    Layered.load h' back' lim' idx' crc' cache' u l ((src.take n).map UInt8.toNat) = none := by
  obtain ⟨_,_,p,f,_⟩ := Normal.source (bytes src) ok
  cases e : Layered.load h' back' lim' idx' crc' cache' u l ((src.take n).map UInt8.toNat) with
  | none => rfl
  | some v =>
    obtain ⟨_,_,p',f',_⟩ := Normal.source (bytes _) e
    have cutEq := (congrArg (List.map UInt8.toNat) (List.take_append_drop n src))
    rw [List.map_append,←Layered.exactFrame _ _ _ _ _ _ _ _ p',
      ←Layered.exactFrame _ _ _ _ _ _ _ _ p] at cutEq
    have bad := (samePrefix f' f cutEq).2.2.2.2.2
    simp at bad
    omega

theorem size (idx crc cache : Bool) (w z : Nat) (rs : List Nat) (items : List Item) :
    (frame idx crc cache w z rs items).length =
      6+w+w+w+z+rs.length*w+(if idx then items.length*z else 0)+
        (items.flatMap (Layered.wire w)).length+(if crc then 4 else 0) := by
  cases idx <;> cases crc <;>
    simp [-List.length_flatMap,frame,Frames.manyLength,Frame.emitLength,Layered.indexLength,
      Frames.checksumLength] <;> omega

theorem cost (fit : fits w z rs items) :
    (frame idx crc cache w z rs items).length ≤ 30 + rs.length*4 + items.length*290 := by
  have area := Overlay.bound fit.2.1 fit.2.2.2.2.2.2.2.2
  have ri := Nat.mul_le_mul_left rs.length fit.2.1
  have si := Nat.mul_le_mul_left items.length fit.2.2.2.1
  rw [size]
  obtain ⟨_,_,_,_,_⟩ := fit
  split <;> split <;> omega

theorem ceiling (fit : fits w z rs items) :
    (frame idx crc cache w z rs items).length < 2^41 := by
  have a := cost (idx:=idx) (crc:=crc) (cache:=cache) fit
  obtain ⟨_,hw,_,_,b,c,_⟩ := fit
  have u := Nat.pow_le_pow_right (by decide : 0 < 256) hw
  omega

theorem endpoint (fit : fits w z rs items) :
    Boundary.endAt idx crc items.length z (6+w+w+w+z+rs.length*w)
      (items.flatMap (Layered.wire w)).length =
      some (frame idx crc cache w z rs items).length := by
  have a := ceiling (idx:=idx) (crc:=crc) (cache:=cache) fit
  rw [Boundary.declaredAt (cache:=cache) (tail:=[]) fit (by omega), List.append_nil,length fit]

theorem checked (fit : fits w z rs items) (strict : Bool) :
    Boundary.check idx crc strict items.length z (6+w+w+w+z+rs.length*w)
      (items.flatMap (Layered.wire w)).length n = true ↔
    Boundary.enough (if strict then .storage else .stream)
      (frame idx crc cache w z rs items).length n = true := by
  have a := ceiling (idx:=idx) (crc:=crc) (cache:=cache) fit
  rw [Boundary.criterion,Boundary.enoughIff,←size idx crc cache]
  cases strict <;> simp <;> omega

def badRefs (rs : List Nat) (items : List Item) : Prop :=
  rs = [] ∨ (∃ j ∈ rs, items.length ≤ j) ∨
    ∃ i x, items[i]? = some x ∧ ∃ j ∈ x.1.refs, j ≤ i ∨ items.length ≤ j

theorem forward (ok : Normal.read h lim items rs = some ys) :
    ¬badRefs rs items := by
  have a := (Normal.successful ok).1
  rintro (empty|⟨j,jr,bad⟩|⟨i,x,atx,j,jx,bad⟩)
  · exact a.nonempty empty
  · have b := a.starts j jr
    rw [List.length_map] at b
    omega
  · have row : (items.map Normal.key)[i]? = some (Normal.key x) := by simp [atx]
    have t := a.valid _ (Depth.listed row) j jx
    simp only [List.length_map] at t
    omega

theorem illegal (data : Inverse.Bytes bs)
    (p : Layered.parse idx crc cache w z bs = some (rs,items)) (bad : badRefs rs items) :
    Layered.load h back lim idx crc cache w z bs = none := by
  cases r : Layered.load h back lim idx crc cache w z bs with
  | none => rfl
  | some ys =>
    obtain ⟨_,_,q,_,ok⟩ := Normal.source data r
    rw [p] at q
    cases q
    exact (forward ok bad).elim

theorem badFrame (fit : fits w z rs items)
    (data : Inverse.Bytes (frame idx crc cache w z rs items))
    (bad : badRefs rs items) (k : Reader) :
    Boundary.load h lim k idx crc cache w z (frame idx crc cache w z rs items) = none := by
  rw [Boundary.load,Boundary.exactBuffer fit k]
  exact illegal data (Layered.roundtrip _ _ _ _ _ _ _ fit) bad

theorem guard (fit : fits w z rs items)
    (data : Inverse.Bytes (frame idx crc cache w z rs items))
    (bad : badRefs rs items) (k : Reader) (n : Nat) :
    Boundary.load h lim k idx crc cache w z
      ((frame idx crc cache w z rs items).take n) = none := by
  by_cases q : (frame idx crc cache w z rs items).length ≤ n
  · rw [List.take_of_length_le q]
    exact badFrame fit data bad k
  have part : Inverse.Bytes ((frame idx crc cache w z rs items).take n) :=
    fun _ he => data _ (List.mem_of_mem_take he)
  have e := List.take_append_drop n (frame idx crc cache w z rs items)
  have ne : (frame idx crc cache w z rs items).drop n ≠ [] := by
    rw [←List.length_pos_iff,List.length_drop]
    omega
  rw [Boundary.load,cut fit part e ne k]
  rfl

theorem prefixRead {src : List UInt8}
    (ok : Layered.load h back lim idx crc cache w z (src.map UInt8.toNat) = some ys)
    (k : Reader) (n : Nat) :
    Boundary.load h lim k idx crc cache w z ((src.take n).map UInt8.toNat) =
      if src.length ≤ n then some ys else none := by
  split
  · rename_i enough
    rw [List.take_of_length_le enough]
    apply Boundary.reopen (bytes _)
    cases back
    · exact ok
    rw [Layered.fullAgreement]
    exact ok
  · rename_i short
    exact truncated ok (by omega) k h lim cache

theorem accepted {src : List UInt8}
    (ok : Layered.load h back lim idx crc cache w z (src.map UInt8.toNat) = some ys)
    (k : Reader) (n : Nat) :
    Boundary.load h lim k idx crc cache w z ((src.take n).map UInt8.toNat) =
      some ys ↔ src.length ≤ n := by
  rw [prefixRead ok]
  split <;> simp_all

theorem budget {src : List UInt8}
    (ok : Layered.load h back lim idx crc cache w z (src.map UInt8.toNat) = some ys) :
    src.length < 2^41 := by
  obtain ⟨_,_,p,f,_⟩ := Normal.source (bytes src) ok
  have a := ceiling (idx:=idx) (crc:=crc) (cache:=cache) f
  rwa [Layered.exactFrame _ _ _ _ _ _ _ _ p,List.length_map] at a

theorem grouped {src : List UInt8}
    (ok : Layered.load h back lim idx crc cache w z (src.map UInt8.toNat) = some ys)
    (mode : cache' = true → idx' = true) :
    ∃ rs items ws xs, Layered.parse idx crc cache w z (src.map UInt8.toNat) = some (rs,items) ∧
      items.mapM Layered.project = some ws ∧ Layered.build h false lim 0 ws = some xs ∧
      ∀ label : Child → List Nat,
        let q := Classes.order items rs xs label
        let raw := Classes.output idx' crc' cache' items rs xs label
        let out := raw.map UInt8.ofNat
        let a := Normal.width q.1 q.2
        let b := Normal.offset cache' q.1 q.2
        out.map UInt8.toNat = Normal.fastBytes idx' crc' cache' items rs ∧
        ¬badRefs q.1 q.2 ∧ out.length < 2^41 ∧
        (∀ k n, Boundary.load h lim k idx' crc' cache' a b ((out.take n).map UInt8.toNat) =
          if out.length ≤ n then some ys else none) ∧
        ∀ n < out.length, ∀ h' back' lim' i c f r s,
          Layered.load h' back' lim' i c f r s ((out.take n).map UInt8.toNat) = none := by
  obtain ⟨rs,items,ws,xs,p,proj,b,all⟩ :=
    Classes.replay (crc:=crc') ok mode
  refine ⟨rs,items,ws,xs,p,proj,b,?_⟩
  intro label
  obtain ⟨eq,pars,yes⟩ := all label
  refine ⟨eq,?_,budget yes,prefixRead yes,?_⟩
  · obtain ⟨_,_,e,_,read⟩ := Normal.source (bytes _) yes
    rw [pars] at e
    cases e
    exact forward read
  · intro n hn h' back' lim' i c f r s
    exact proper h' lim' yes hn back'

end Cells.Prefixes
#print axioms Cells.Prefixes.nextWord
#print axioms Cells.Prefixes.header
#print axioms Cells.Prefixes.length
#print axioms Cells.Prefixes.cut
#print axioms Cells.Prefixes.bytes
#print axioms Cells.Prefixes.truncated
#print axioms Cells.Prefixes.bits
#print axioms Cells.Prefixes.fixedHead
#print axioms Cells.Prefixes.samePrefix
#print axioms Cells.Prefixes.proper
#print axioms Cells.Prefixes.size
#print axioms Cells.Prefixes.cost
#print axioms Cells.Prefixes.ceiling
#print axioms Cells.Prefixes.endpoint
#print axioms Cells.Prefixes.checked
#print axioms Cells.Prefixes.forward
#print axioms Cells.Prefixes.illegal
#print axioms Cells.Prefixes.badFrame
#print axioms Cells.Prefixes.guard
#print axioms Cells.Prefixes.prefixRead
#print axioms Cells.Prefixes.accepted
#print axioms Cells.Prefixes.budget
#print axioms Cells.Prefixes.grouped
