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

namespace Cells.Prefixes
open Layered (Item fits frame wire)
open Wide (consume takeMany)
variable {w z : Nat} {rs tail bs : List Nat} {items : List Item}
  {idx crc cache back : Bool} {h : Roots.Hash} {lim : Nat} {ys : List Cells.Union.Child}

-- Generic frames. C++ checks the root table after Info. Rust reads
-- the table in read_header. The model combines just these header checks.
structure Fields where
  w : Nat
  z : Nat
  idx : Bool
  crc : Bool
  cache : Bool
  n : Nat
  roots : List Nat
  data : Nat

def Fields.cursor (x : Fields) := 6+x.w+x.w+x.w+x.z+x.roots.length*x.w
def Fields.total (x : Fields) := x.cursor + (if x.idx then x.n*x.z else 0) +
  x.data + (if x.crc then 4 else 0)

def parseGeneric : List Nat → Option (Fields × List Nat)
  | 181::238::156::114::b::z::xs => do
    let w := b%8
    let (n,s) ← consume w xs
    let (r,t) ← consume w s
    let (a,u) ← consume w t
    let (d,v) ← consume z u
    if a != 0 then none else
    let (roots,rest) ← takeMany w r v
    return (⟨w,z,b/128%2 == 1,b/64%2 == 1,b/32%2 == 1,n,roots,d⟩,rest)
  | _ => none

def Fields.common (x : Fields) : Prop :=
  0 < x.w ∧ x.w ≤ 4 ∧ 0 < x.z ∧ x.z ≤ 8 ∧ (x.cache → x.idx) ∧
  0 < x.n ∧ x.roots ≠ [] ∧ x.roots.length ≤ 16384 ∧
  (∀ j ∈ x.roots, j < x.n) ∧ x.n*(2+x.w)-x.w ≤ x.data

def Fields.cpp (x : Fields) := x.common ∧ x.n < 2^31 ∧
  x.data ≤ x.n*1024 ∧ x.data ≤ 2^40
def Fields.rust (x : Fields) := x.common ∧ x.data ≤ (266+4*x.w)*x.n

def fields (idx crc cache : Bool) (w z : Nat) (rs : List Nat) (items : List Item) : Fields :=
  ⟨w,z,idx,crc,cache,items.length,rs,(items.flatMap (wire w)).length⟩

theorem masks (hw : w ≤ 4) :
    let b := flags idx crc cache w
    b%8 = w ∧ (b/128%2 == 1) = idx ∧ (b/64%2 == 1) = crc ∧ (b/32%2 == 1) = cache := by
  cases idx <;> cases crc <;> cases cache <;> simp [flags,Frame.flag] <;> omega

theorem generic (fit : fits w z rs items) :
    ∃ rest, parseGeneric (frame idx crc cache w z rs items ++ tail) =
      some (fields idx crc cache w z rs items,rest) ∧
      rest = (frame idx crc cache w z rs items ++ tail).drop
        (fields idx crc cache w z rs items).cursor := by
  obtain ⟨_,hw,_,_,n,r,d,rf,_⟩ := fit
  obtain ⟨e,p,q,s⟩ := masks (idx:=idx) (crc:=crc) (cache:=cache) hw
  unfold flags at e p q s
  have zero : 0 < 256 ^ w := Nat.pow_pos (by decide)
  have step (k m t : Nat) (v : List Nat) :
      (Wide.emit k m ++ v).drop (k+t) = v.drop t := by
    rw [←List.drop_drop,show (Wide.emit k m ++ v).drop k = v from by simpa only [Frame.emitLength] using (List.drop_append_length (l₁:=Wide.emit k m) (l₂:=v))]
  have last (v : List Nat) : (Wide.many w rs ++ v).drop (rs.length*w) = v := by
    rw [← Frames.manyLength]
    simp
  refine ⟨_,?_,rfl⟩
  unfold Fields.cursor fields
  rw [show 6+w+w+w+z+rs.length*w = 6+(w+(w+(w+(z+rs.length*w)))) by omega]
  rw [←List.drop_drop]
  cases crc <;>
    simp only [frame,ite_true,ite_false,Bool.false_eq_true,List.append_assoc,List.cons_append,
      List.nil_append,parseGeneric,e,p,q,s,Wide.word _ _ n,List.drop_succ_cons,List.drop_zero,
      step,last] <;>
    simp [-List.length_flatMap,Wide.word _ _ r,Wide.word _ _ zero,Wide.word _ _ d,
      Wide.sequence w rs _ rf]

-- Two descriptors, at most four hash/depth pairs, up to 128 payload
-- bytes and at most four references at the actual width.
theorem capacity (ok : ∀ a ∈ items, Layered.valid w a) :
    (items.flatMap (wire w)).length ≤ (266+4*w)*items.length := by
  induction items with
  | nil => simp
  | cons a tail ih =>
    rw [List.forall_mem_cons] at ok
    specialize ih ok.2
    obtain ⟨⟨⟨r,_,d,_⟩,_⟩,_,m⟩ := ok.1
    have bits : a.1.odd.toNat ≤ 1 := by cases a.1.odd <;> decide
    have refs := Nat.mul_le_mul_right w r
    have count : Levels.count a.2.1 ≤ 3 := by
      unfold Levels.count Levels.slot
      exact List.length_filter_le _ _
    have bytes : a.2.2.length ≤ 136 := by
      rcases m with e|e
      · rw [e];decide
      · unfold Layered.width at e;omega
    have sz : (wire w a).length = a.2.2.length + a.1.payload.length + a.1.refs.length*w + 2 := by
      simp [wire,Frames.manyLength,Nat.add_assoc]
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

theorem nativeLimits (fit : fits w z rs items) (ok : Normal.read h lim items rs = some ys)
    (flagsOk : cache → idx) :
    let x := fields idx crc cache w z rs items
    (x.cpp ∧ x.rust) ↔ items.length < 2^31 ∧ rs.length ≤ 16384 ∧
      Minimum.required items.length w ≤ x.data := by
  intro x
  have g := (Normal.successful ok).1
  have roots : ∀ j ∈ rs, j < items.length := by
    intro j hj
    simpa using g.starts j hj
  have pos : 0 < items.length := by
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ g.nonempty
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (roots j hj)
  rw [Minimum.native _ _ pos]
  constructor
  · intro a
    exact ⟨a.1.2.1,a.1.1.2.2.2.2.2.2.2.1,a.1.1.2.2.2.2.2.2.2.2.2⟩
  rintro ⟨small,limit,low⟩
  have common : x.common :=
    ⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.1,flagsOk,pos,g.nonempty,limit,roots,low⟩
  have area := Overlay.bound fit.2.1 fit.2.2.2.2.2.2.2.2
  refine ⟨⟨common,small,?_,?_⟩,common,capacity fit.2.2.2.2.2.2.2.2⟩
  · exact Nat.le_trans area (Nat.mul_le_mul_left items.length (by decide : 282 ≤ 1024))
  · exact Nat.le_trans area (Nat.le_trans (Nat.mul_le_mul_right 282 (Nat.le_of_lt small)) (by decide))

theorem correspondence (data : Inverse.Bytes bs)
    (ok : Layered.load h back lim idx crc cache w z bs = some ys) (tail : List Nat) :
    ∃ x, parseGeneric (bs ++ tail) = some (x,(bs ++ tail).drop x.cursor) ∧
      x.total = bs.length ∧ x.total < 2^41 ∧
      ((x.cpp ∧ x.rust) ↔ x.n < 2^31 ∧ x.roots.length ≤ 16384 ∧
        Minimum.required x.n x.w ≤ x.data) := by
  obtain ⟨rs,items,p,fit,read⟩ := Normal.source data ok
  have flagsOk : cache → idx := by
    unfold Layered.load at ok
    obtain ⟨⟨r,c⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at ok
    split at ok
    · contradiction
    rename_i guard
    simp at guard
    exact guard.1.1.1.1.1
  rw [← Layered.exactFrame _ _ _ _ _ _ _ _ p]
  obtain ⟨rest,out,rfl⟩ := generic (tail:=tail) (idx:=idx) (crc:=crc) (cache:=cache) fit
  refine ⟨fields idx crc cache w z rs items,out,(size idx crc cache w z rs items).symm,?_,
    nativeLimits fit read flagsOk⟩
  change 6+w+w+w+z+rs.length*w+(if idx then items.length*z else 0)+
    (items.flatMap (wire w)).length+(if crc then 4 else 0) < 2^41
  rw [← size idx crc cache]
  exact ceiling fit

end Cells.Prefixes
#print axioms Cells.Prefixes.masks
#print axioms Cells.Prefixes.generic
#print axioms Cells.Prefixes.capacity
#print axioms Cells.Prefixes.nativeLimits
#print axioms Cells.Prefixes.correspondence

namespace Cells.Prefixes
open Layered (Item fits frame wire entries)
variable {w z i pos n : Nat} {rs refs tail bs tab : List Nat} {items : List Item}
  {crc cache back : Bool} {h : Roots.Hash} {lim : Nat} {ys : List Cells.Union.Child}

def stop (cache : Bool) (e : Nat) := if cache then e/2 else e

def marker (cache : Bool) (refs : List Nat) (i e : Nat) : Prop :=
  cache = true → e%2 = (decide (refs.count i > 1)).toNat

theorem decodeEntry (cache : Bool) (refs : List Nat) (i e n : Nat) :
    stop cache e = n ∧ marker cache refs i e ↔
      e = if cache then 2*n + (decide (refs.count i > 1)).toNat else n := by
  cases cache <;> by_cases b : refs.count i > 1 <;> simp [stop,marker,b] <;> omega

-- A streaming reader checks its position after each record and checks
-- the cache bit against the combined root and child occurrences.
def aligned (cache : Bool) (w : Nat) (refs : List Nat) (i pos : Nat) :
    List Item → List Nat → Prop
  | [], es => es = []
  | _::_, [] => False
  | x::xs, e::es =>
    stop cache e = pos + (wire w x).length ∧ marker cache refs i e ∧
    aligned cache w refs (i+1) (stop cache e) xs es

theorem canonical :
    aligned cache w refs i pos items tab ↔ tab = entries cache w refs i pos items := by
  induction items generalizing i pos tab with
  | nil => simp [aligned,entries]
  | cons a xs ih =>
    cases tab with
    | nil => simp [aligned,entries]
    | cons e es =>
      rw [aligned,ih,entries,List.cons.injEq]
      constructor
      · rintro ⟨eq,tag,t⟩
        exact ⟨(decodeEntry _ _ _ _ _).mp ⟨eq,tag⟩,eq ▸ t⟩
      · rintro ⟨code,t⟩
        obtain ⟨eq,tag⟩ := (decodeEntry _ _ _ _ _).mpr code
        exact ⟨eq,tag,by rw [eq]; exact t⟩

-- The random access reader uses consecutive end offsets, bounds each
-- slice and requires the record to occupy that slice exactly.
def slices (cache : Bool) (w pos total : Nat) : List Nat → List Nat → Option (List Item)
  | [], _ => if pos = total then some [] else none
  | e::es, bs => do
    let next := stop cache e
    if next > total || next < pos + 2 then none else
    let (x,left) ← Layered.read w (bs.take (next-pos))
    if !left.isEmpty then none else
    let xs ← slices cache w next total es (bs.drop (next-pos))
    return x::xs

theorem sliced (ok : ∀ a ∈ items, Layered.valid w a)
    (matchIndex : aligned cache w refs i pos items tab) :
    slices cache w pos (pos + (items.flatMap (wire w)).length) tab
      (items.flatMap (wire w) ++ tail) = some items := by
  induction items generalizing pos i tab with
  | nil =>
    simp [aligned] at matchIndex
    simp [matchIndex,slices]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    cases tab with
    | nil => contradiction
    | cons e es =>
      obtain ⟨eq,_,more⟩ := matchIndex
      have len : 2 ≤ (wire w x).length := by simp [wire]
      have read : Layered.read w (wire w x) = some (x,[]) := by
        simpa using Layered.record w x [] ok.1
      have step := ih ok.2 more
      rw [eq] at step
      rw [List.flatMap_cons,List.length_append,List.append_assoc,slices,eq]
      have lower : ¬ pos + (wire w x).length < pos+2 := by omega
      simp [-List.length_flatMap,lower,read,← Nat.add_assoc,step]

theorem countEntries :
    (entries cache w refs i pos items).length = items.length := by
  induction items generalizing i pos with
  | nil => rfl
  | cons a xs ih => simp [entries,ih]

def uses (rs : List Nat) (items : List Item) := rs ++ items.flatMap (fun x => x.1.refs)

theorem afterRoots (fit : fits w z rs items)
    (room : ∀ e ∈ entries cache w (uses rs items) 0 0 items, e < 256^z) :
    let b := frame true crc cache w z rs items
    let x := fields true crc cache w z rs items
    let data := items.flatMap (wire w)
    ∃ raw extra, parseGeneric (b ++ tail) = some (x,raw) ∧
      Wide.takeMany z items.length raw =
        some (entries cache w (uses rs items) 0 0 items,data ++ extra) ∧
      extra.length = (if crc then 4 else 0) + tail.length := by
  intro b x data
  obtain ⟨rest,p,rfl⟩ := generic (tail:=tail) (idx:=true) (crc:=crc) (cache:=cache) fit
  have step (k m t : Nat) (v : List Nat) :
      (Wide.emit k m ++ v).drop (k+t) = v.drop t := by
    rw [←List.drop_drop,show (Wide.emit k m ++ v).drop k = v from by
      simpa only [Frame.emitLength] using (List.drop_append_length (l₁:=Wide.emit k m) (l₂:=v))]
  have last (v : List Nat) : (Wide.many w rs ++ v).drop (rs.length*w) = v := by
    rw [← Frames.manyLength]
    simp
  have decode (v : List Nat) : Wide.takeMany z items.length
      (Layered.tableBytes cache w z rs items ++ v) =
        some (entries cache w (uses rs items) 0 0 items,v) := by
    simpa only [countEntries,Layered.tableBytes,uses] using
      Wide.sequence z (entries cache w (uses rs items) 0 0 items) v room
  suffices aux : ∃ extra, Wide.takeMany z items.length ((b ++ tail).drop x.cursor) =
      some (entries cache w (uses rs items) 0 0 items,data ++ extra) ∧
      extra.length = (if crc then 4 else 0) + tail.length by
    obtain ⟨extra,a,c⟩ := aux
    exact ⟨_,extra,p,a,c⟩
  unfold b x Fields.cursor fields data
  rw [show 6+w+w+w+z+rs.length*w = 6+(w+(w+(w+(z+rs.length*w)))) by omega]
  rw [←List.drop_drop]
  cases crc <;>
    simp only [frame,ite_true,ite_false,Bool.false_eq_true,List.append_assoc,List.cons_append,
      List.nil_append,List.drop_succ_cons,List.drop_zero,step,last,decode]
  · exact ⟨tail,rfl,by simp⟩
  · refine ⟨_,rfl,?_⟩
    simp [Frames.checksumLength]


-- Compute each next position from the bytes left by the stream reader,
-- independently of the offset word and of wire lengths.
def streamEnds (cache : Bool) (w : Nat) (refs : List Nat) (i pos : Nat) :
    Nat → List Nat → List Nat → Prop
  | 0, _, es => es = []
  | _+1, _, [] => False
  | n+1, input, e::es =>
    match Layered.read w input with
    | none => False
    | some (_,rest) =>
      let next := pos + (input.length - rest.length)
      stop cache e = next ∧ marker cache refs i e ∧
      streamEnds cache w refs (i+1) next n rest es

theorem streamExact (ok : ∀ a ∈ items, Layered.valid w a) :
    streamEnds cache w refs i pos items.length (items.flatMap (wire w) ++ tail) tab ↔
    aligned cache w refs i pos items tab := by
  induction items generalizing i pos tab with
  | nil => simp [streamEnds,aligned]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    cases tab with
    | nil => simp [streamEnds,aligned]
    | cons e es =>
      simp only [List.length_cons,List.flatMap_cons,List.append_assoc,streamEnds,
        Layered.record w x _ ok.1,List.length_append,Nat.add_sub_cancel,ih ok.2,aligned]
      constructor
      · rintro ⟨eq,tag,t⟩
        exact ⟨eq,tag,by rw [eq];exact t⟩
      · rintro ⟨eq,tag,t⟩
        exact ⟨eq,tag,by rw [eq] at t;exact t⟩

theorem indexed (data : Inverse.Bytes bs)
    (ok : Layered.load h back lim true crc cache w z bs = some ys)
    (tail : List Nat) :
    ∃ x raw table body items extra,
      parseGeneric (bs ++ tail) = some (x,raw) ∧
      Wide.takeMany x.z x.n raw = some (table,body) ∧
      Layered.scan x.w x.n body = some (items,extra) ∧
      body.length = x.data + extra.length ∧
      extra.length = (if crc then 4 else 0) + tail.length ∧
      slices x.cache x.w 0 x.data table body = some items ∧
      (∀ t, streamEnds x.cache x.w (uses x.roots items) 0 0 x.n body t ↔ t = table) ∧
      Normal.read h lim items x.roots = some ys := by
  obtain ⟨rs,items,p,fit,read⟩ := Normal.source data ok
  have room : ∀ e ∈ entries cache w (uses rs items) 0 0 items, e < 256^z := by
    obtain ⟨⟨r,c⟩,q,e⟩ := Option.bind_eq_some_iff.mp ok
    rw [p] at q
    cases q
    dsimp only at e
    split at e
    · contradiction
    rename_i guard
    simp at guard
    exact guard.2
  rw [←Layered.exactFrame _ _ _ _ _ _ _ _ p]
  obtain ⟨raw,extra,parsed,table,len⟩ := afterRoots (crc:=crc) (tail:=tail) fit room
  have valid := fit.2.2.2.2.2.2.2.2
  have al : aligned cache w (uses rs items) 0 0 items
      (entries cache w (uses rs items) 0 0 items) := canonical.mpr rfl
  exact ⟨fields true crc cache w z rs items,raw,_,_,items,extra,parsed,table,
    Layered.records w items extra valid,List.length_append,len,
    by simpa only [fields,Nat.zero_add] using sliced (tail:=extra) valid al,
    fun _ => (streamExact valid).trans canonical,read⟩

end Cells.Prefixes
#print axioms Cells.Prefixes.decodeEntry
#print axioms Cells.Prefixes.canonical
#print axioms Cells.Prefixes.sliced
#print axioms Cells.Prefixes.countEntries
#print axioms Cells.Prefixes.afterRoots
#print axioms Cells.Prefixes.indexed
#print axioms Cells.Prefixes.streamExact

namespace Cells.Prefixes
open Layered (Item wire)
variable {w i pos total n : Nat} {rs refs rest bs tab : List Nat} {items : List Item}
  {cache : Bool} {x : Item}

-- Recover actual input bytes, including every stored observation between
-- the descriptor and the payload. No successful full-frame load is assumed.
theorem record (data : Inverse.Bytes bs) (ok : Layered.read w bs = some (x,rest)) :
    bs = wire w x ++ rest := by
  match bs with
  | [] | [_] => simp [Layered.read] at ok
  | a::b::tail =>
    rw [Layered.read] at ok
    dsimp only at ok
    generalize hn : (if a%32 < 16 then 0 else Layered.width (a/32)) = n at ok
    split at ok
    · contradiction
    rename_i guard
    obtain ⟨⟨c,t⟩,q,e⟩ := Option.bind_eq_some_iff.mp ok
    cases e
    have bytes : Inverse.Bytes (a%16::b::tail.drop n) := by
      have y := data b (by simp)
      have suffix : Inverse.Bytes tail := Inverse.dropBytes data 2
      simpa [Inverse.Bytes,y,show a%16 < 256 by omega] using
        (show Inverse.Bytes (tail.drop n) from Inverse.dropBytes suffix n)
    have eq := (Inverse.recordRead bytes q).2.1
    simp only [Wide.wire,List.cons_append,List.cons.injEq] at eq
    have desc : 32*(a/32) + (if (tail.take n).isEmpty then 0 else 16) + a%16 = a := by
      have len : (tail.take n).length = n := List.length_take_of_le (by omega)
      split at hn
      · subst n
        simp only [List.take_zero,List.isEmpty_nil,ite_true]
        omega
      · have : 0 < n := by rw [← hn];unfold Layered.width;omega
        have nonempty : (tail.take n).isEmpty = false := by
          cases z : tail.take n with
          | nil => rw [z,List.length_nil] at len;omega
          | cons => rfl
        rw [nonempty,ite_eq_right (by decide)]
        omega
    simp only [wire,List.cons_append,List.append_assoc,← eq.1,desc,← eq.2.1]
    rw [← List.append_assoc c.payload,← eq.2.2,List.take_append_drop]

theorem scanned (data : Inverse.Bytes bs) (ok : Layered.scan w n bs = some (items,rest)) :
    bs = items.flatMap (wire w) ++ rest := by
  induction n generalizing bs items with
  | zero =>
    simp [Layered.scan] at ok
    obtain ⟨rfl,rfl⟩ := ok
    rfl
  | succ n ih =>
    rw [Layered.scan] at ok
    obtain ⟨⟨a,t⟩,ha,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨as,u⟩,hu,ok⟩ := Option.bind_eq_some_iff.mp ok
    simp at ok
    obtain ⟨rfl,rfl⟩ := ok
    rw [record data ha,ih (Normal.recordRead data ha).2.2 hu,List.flatMap_cons,List.append_assoc]

def tags (cache : Bool) (refs : List Nat) : Nat → List Nat → Prop
  | _, [] => True
  | j, e::es => marker cache refs j e ∧ tags cache refs (j+1) es

def written (cache : Bool) (w : Nat) (refs : List Nat) (i pos total : Nat)
    (tab bs : List Nat) (items : List Item) : Prop :=
  (∀ a ∈ items, Layered.valid w a) ∧
  tab = Layered.entries cache w refs i pos items ∧
  total = pos + (items.flatMap (wire w)).length ∧
  ∃ tail, bs = items.flatMap (wire w) ++ tail

def bounded (cache : Bool) (w : Nat) (refs : List Nat) (i pos total : Nat)
    (tab bs : List Nat) (items : List Item) : Prop :=
  total ≤ pos + bs.length ∧ slices cache w pos total tab bs = some items ∧ tags cache refs i tab

theorem intervals (data : Inverse.Bytes bs)
    (ok : bounded cache w refs i pos total tab bs items) :
    written cache w refs i pos total tab bs items := by
  induction tab generalizing items bs i pos with
  | nil =>
    obtain ⟨_,read,_⟩ := ok
    rw [slices] at read
    split at read
    · cases read
      simp [written,Layered.entries, *]
    contradiction
  | cons e es ih =>
    obtain ⟨bound,read,tag,more⟩ := ok
    rw [slices] at read
    dsimp only at read
    split at read
    · contradiction
    rename_i guard
    simp only [Bool.or_eq_true,decide_eq_true_eq] at guard
    obtain ⟨⟨a,left⟩,cell,read⟩ := Option.bind_eq_some_iff.mp read
    dsimp only at read
    split at read
    · contradiction
    rename_i done
    simp at done
    subst left
    obtain ⟨xs,tailRead,r⟩ := Option.bind_eq_some_iff.mp read
    cases r
    let next := stop cache e
    have room : next-pos ≤ bs.length := by unfold next;omega
    have chunk : Inverse.Bytes (bs.take (next-pos)) :=
      fun b hb => data b (List.mem_of_mem_take hb)
    have head := record chunk cell
    rw [List.append_nil] at head
    have len : next = pos + (wire w a).length := by
      rw [← head,List.length_take_of_le room]
      unfold next
      omega
    obtain ⟨valid,table,size,tail,raw⟩ := ih (Inverse.dropBytes data (next-pos))
      (i:=i+1) (pos:=next) ⟨by rw [List.length_drop];omega,tailRead,more⟩
    refine ⟨List.forall_mem_cons.mpr ⟨(Normal.recordRead chunk cell).1,valid⟩,
      canonical.mp ⟨len,tag,canonical.mpr table⟩,?_,tail,?_⟩
    · rw [List.flatMap_cons,List.length_append,size,len,Nat.add_assoc]
    · rw [List.flatMap_cons,List.append_assoc,← raw,← head,List.take_append_drop]

theorem markers : tags cache refs i (Layered.entries cache w refs i pos items) := by
  induction items generalizing i pos with
  | nil => trivial
  | cons a xs ih =>
    rw [Layered.entries,tags]
    exact ⟨((decodeEntry _ _ _ _ _).mpr rfl).2,ih⟩

theorem randomAccess (data : Inverse.Bytes bs) :
    bounded cache w refs i pos total tab bs items ↔
      written cache w refs i pos total tab bs items := by
  refine ⟨intervals data,?_⟩
  rintro ⟨v,rfl,rfl,tail,rfl⟩
  exact ⟨by rw [List.length_append];omega,
    sliced v ((canonical (refs:=refs) (i:=i)).mpr rfl),markers⟩

def streaming (cache : Bool) (w : Nat) (refs : List Nat) (i pos total : Nat)
    (tab bs : List Nat) (items : List Item) : Prop :=
  ∃ tail, Layered.scan w tab.length bs = some (items,tail) ∧
    total = pos + (bs.length - tail.length) ∧
    streamEnds cache w refs i pos tab.length bs tab

theorem sequential (data : Inverse.Bytes bs) :
    streaming cache w refs i pos total tab bs items ↔
      written cache w refs i pos total tab bs items := by
  constructor
  · rintro ⟨tail,r,size,offsets⟩
    obtain ⟨len,valid,_,_⟩ := Normal.scanRead data r
    have raw := scanned data r
    rw [raw,← len] at offsets
    rw [raw,List.length_append,Nat.add_sub_cancel] at size
    exact ⟨valid,canonical.mp ((streamExact valid).mp offsets),size,tail,raw⟩
  · rintro ⟨v,rfl,rfl,tail,rfl⟩
    unfold streaming
    rw [countEntries]
    exact ⟨tail,Layered.records _ _ _ v,by rw [List.length_append,Nat.add_sub_cancel],
      (streamExact v).mpr (canonical.mpr rfl)⟩

theorem agree (data : Inverse.Bytes bs) :
    bounded cache w (uses rs items) 0 0 total tab bs items ↔
      streaming cache w (uses rs items) 0 0 total tab bs items :=
  (randomAccess data).trans (sequential data).symm

-- Truncating take alone can accept a span whose end is past the input.
theorem short :
    let row : Item := (⟨false,false,[],[]⟩,0,[])
    slices false 1 0 3 [3] [0,0] = some [row] ∧
    ¬ bounded false 1 [] 0 0 3 [3] [0,0] [row] := by
  exact ⟨rfl,fun h => (by decide : ¬ 3 ≤ 0 + [0,0].length) h.1⟩

theorem unique {other : List Item} (data : Inverse.Bytes bs)
    (a : bounded cache w (uses rs items) 0 0 total tab bs items)
    (b : streaming cache w (uses rs other) 0 0 total tab bs other) :
    items = other :=
  Option.some.inj (a.2.1.symm.trans ((agree data).mpr b).2.1)

-- The fixed header and index have been decoded. The cell data is the
-- exact declared span, separated from any checksum and following frames.
def envelope (crc cache : Bool) (w z : Nat) (rs tab bs : List Nat) :=
  let raw := [181,238,156,114,Frame.flag true crc w + cache.toNat*32,z] ++
    (Wide.emit w tab.length ++ (Wide.emit w rs.length ++ (Wide.emit w 0 ++
      (Wide.emit z bs.length ++ (Wide.many w rs ++ (Wide.many z tab ++ bs))))))
  if crc then raw ++ Frame.checksum raw else raw

variable {z : Nat} {crc back outIdx outCrc outCache : Bool} {hash : Roots.Hash}
  {limit : Nat} {ys : List Cells.Union.Child}

def shape (w z : Nat) (rs tab bs : List Nat) : Prop :=
  0 < w ∧ w ≤ 4 ∧ 0 < z ∧ z ≤ 8 ∧ tab.length < 256^w ∧
  rs.length < 256^w ∧ bs.length < 256^z ∧ (∀ r ∈ rs, r < 256^w) ∧
  ∀ e ∈ tab, e < 256^z

theorem recover (data : Inverse.Bytes bs)
    (read : bounded cache w (uses rs items) 0 0 bs.length tab bs items) :
    bs = items.flatMap (wire w) ∧ tab = Layered.entries cache w (uses rs items) 0 0 items ∧
    (∀ a ∈ items, Layered.valid w a) := by
  obtain ⟨v,eq,len,t,raw⟩ := intervals data read
  have sz := congrArg List.length raw
  rw [List.length_append] at sz
  have empty : t = [] := List.length_eq_zero_iff.mp (by omega)
  exact ⟨by simpa [empty] using raw,eq,v⟩

theorem rebuild (data : Inverse.Bytes bs)
    (read : bounded cache w (uses rs items) 0 0 bs.length tab bs items)
    (dim : shape w z rs tab bs) :
    envelope crc cache w z rs tab bs = Layered.frame true crc cache w z rs items ∧
    Layered.fits w z rs items := by
  obtain ⟨rfl,rfl,v⟩ := recover data read
  obtain ⟨a,b,c,d,e,f,g,h,_⟩ := dim
  rw [countEntries] at e
  exact ⟨by simp only [envelope,countEntries,Layered.frame,ite_true,Layered.tableBytes,uses],
    a,b,c,d,e,f,g,h,v⟩

theorem writeback (data : Inverse.Bytes bs)
    (read : streaming cache w (uses rs items) 0 0 bs.length tab bs items)
    (dim : shape w z rs tab bs)
    (ok : Normal.read hash limit items rs = some ys) (mode : outCache → outIdx) :
    Layered.load hash back limit true crc cache w z (envelope crc cache w z rs tab bs) = some ys ∧
    let q := Normal.normalize items rs
    let bytes := Normal.fastBytes outIdx outCrc outCache items rs
    Layered.load hash true limit outIdx outCrc outCache (Normal.width q.1 q.2)
      (Normal.offset outCache q.1 q.2) bytes = some ys ∧
      Normal.fastBytes outIdx outCrc outCache q.2 q.1 = bytes := by
  have physical := (agree data).mpr read
  obtain ⟨eq,fit⟩ := rebuild (crc:=crc) data physical dim
  have room := dim.2.2.2.2.2.2.2.2
  rw [(recover data physical).2.1] at room
  obtain ⟨cs,proj,roots⟩ := Option.bind_eq_some_iff.mp ok
  rw [eq,Layered.accepted fit (fun _ => rfl) (fun _ => room) proj]
  constructor
  · cases back
    · exact roots
    rw [← Layered.rootAgreement]
    exact roots
  · simp only [Normal.verified]
    exact ⟨Normal.encoded fit ok mode,Normal.repeatBytes _ _ _ ok⟩
end Cells.Prefixes
#print axioms Cells.Prefixes.record
#print axioms Cells.Prefixes.scanned
#print axioms Cells.Prefixes.intervals
#print axioms Cells.Prefixes.markers
#print axioms Cells.Prefixes.randomAccess
#print axioms Cells.Prefixes.sequential
#print axioms Cells.Prefixes.agree
#print axioms Cells.Prefixes.short
#print axioms Cells.Prefixes.unique
#print axioms Cells.Prefixes.recover
#print axioms Cells.Prefixes.rebuild
#print axioms Cells.Prefixes.writeback
namespace Cells.Prefixes
open Cells.Union (Child)
open Layered (Item frame)
variable {h : Roots.Hash} {lim w z n : Nat} {idx crc cache back : Bool}
  {rs bs out : List Nat} {items : List Item} {ys : List Child}

def convert (hash : Roots.Hash) (limit : Nat) (input : List Nat) :
    Option (List Child × List Nat) := do
  let (x,_) ← parseGeneric input
  let (starts,rows) ← Layered.parse x.idx x.crc x.cache x.w x.z input
  if x.cache && !x.idx || x.w == 0 || x.w > 4 || x.z == 0 || x.z > 8 ||
      (x.idx && !(Layered.entries x.cache x.w (uses starts rows) 0 0 rows).all
        (· < 256^x.z)) then none else
  let result ← Normal.read hash limit rows starts
  return (result,Normal.fastBytes true true true rows starts)

theorem unpack (ok : convert h lim bs = some (ys,out)) :
    ∃ x rest rs items, parseGeneric bs = some (x,rest) ∧
      Layered.parse x.idx x.crc x.cache x.w x.z bs = some (rs,items) ∧
      Layered.load h false lim x.idx x.crc x.cache x.w x.z bs = some ys ∧
      out = Normal.fastBytes true true true items rs := by
  obtain ⟨⟨x,rest⟩,p,t⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨r,a⟩,q,t⟩ := Option.bind_eq_some_iff.mp t
  dsimp only at t
  split at t
  · contradiction
  rename_i guard
  obtain ⟨u,e,s⟩ := Option.bind_eq_some_iff.mp t
  cases s
  refine ⟨x,rest,r,a,p,q,?_,rfl⟩
  unfold uses at guard
  simp only [Layered.load,q,Option.bind_eq_bind,Option.bind,guard]
  exact e

theorem feed (fit : Layered.fits w z rs items)
    (p : Layered.parse idx crc cache w z bs = some (rs,items))
    (ok : Layered.load h false lim idx crc cache w z bs = some ys) :
    convert h lim bs = some (ys,Normal.fastBytes true true true items rs) := by
  obtain ⟨rest,a,_⟩ := generic (idx:=idx) (crc:=crc) (cache:=cache) (tail:=[]) fit
  rw [List.append_nil,Layered.exactFrame _ _ _ _ _ _ _ _ p] at a
  simp only [convert,a,Option.bind_eq_bind,Option.bind,fields,p,uses]
  simp only [Layered.load,p,Option.bind_eq_bind,Option.bind] at ok
  split at ok
  · contradiction
  rename_i guard
  simp only [guard]
  rw [show Normal.read h lim items rs = some ys from ok]
  rfl

theorem characterize (data : Inverse.Bytes bs) :
    convert h lim bs = some (ys,out) ↔
      ∃ idx crc cache w z rs items,
        Layered.load h back lim idx crc cache w z bs = some ys ∧
        Layered.parse idx crc cache w z bs = some (rs,items) ∧
        out = Normal.fastBytes true true true items rs := by
  constructor
  · intro ok
    obtain ⟨x,_,r,a,_,p,q,e⟩ := unpack ok
    refine ⟨x.idx,x.crc,x.cache,x.w,x.z,r,a,?_,p,e⟩
    cases back
    · exact q
    rw [← Layered.fullAgreement]
    exact q
  rintro ⟨i,c,k,u,v,r,a,ok,p,rfl⟩
  obtain ⟨_,_,q,fit,_⟩ := Normal.source data ok
  rw [p] at q
  cases q
  apply feed fit p
  cases back
  · exact ok
  rw [Layered.fullAgreement]
  exact ok

theorem stable (data : Inverse.Bytes bs) (ok : convert h lim bs = some (ys,out)) :
    convert h lim out = some (ys,out) := by
  obtain ⟨x,_,r,a,_,p,q,rfl⟩ := unpack ok
  obtain ⟨_,_,p',fit,read⟩ := Normal.source data q
  rw [p] at p'
  cases p'
  have g := (Normal.successful read).1
  have f := Normal.fits (Normal.available g) (Normal.outputLegal (cache:=true) g fit)
  have a := Normal.exact (idx:=true) (crc:=true) (cache:=true) fit read
  have b := Normal.encoded (idx:=true) (crc:=true) (cache:=true) fit read (fun _ => rfl)
  dsimp only at a b
  rw [← Layered.fullAgreement] at b
  have r := feed f a b
  simp only [Normal.verified,Normal.repeatBytes _ _ _ read] at r
  rw [Normal.verified]
  exact r

theorem shorter {src : List UInt8} (ok : convert h lim (src.map UInt8.toNat) = some (ys,out))
    (lt : n < src.length) (other : Roots.Hash) (cap : Nat) :
    convert other cap ((src.take n).map UInt8.toNat) = none := by
  obtain ⟨_,_,_,_,_,_,q,_⟩ := unpack ok
  cases a : convert other cap ((src.take n).map UInt8.toNat) with
  | none => rfl
  | some v =>
    obtain ⟨x,_,_,_,_,_,b,_⟩ := unpack a
    rw [proper other cap q lt false] at b
    contradiction

theorem invalid (fit : Layered.fits w z rs items)
    (data : Inverse.Bytes (frame idx crc cache w z rs items)) (bad : badRefs rs items) :
    convert h lim (frame idx crc cache w z rs items) = none := by
  obtain ⟨rest,a,_⟩ := generic (idx:=idx) (crc:=crc) (cache:=cache) (tail:=[]) fit
  rw [List.append_nil] at a
  cases q : convert h lim (frame idx crc cache w z rs items) with
  | none => rfl
  | some v =>
    obtain ⟨x,_,_,_,p,_,ok,_⟩ := unpack q
    rw [a] at p
    cases p
    have b := illegal (h:=h) (lim:=lim) (back:=false) data
      (Layered.roundtrip idx crc cache w z rs items fit) bad
    dsimp only [fields] at ok
    rw [b] at ok
    contradiction

theorem certified (data : Inverse.Bytes bs) (ok : convert h lim bs = some (ys,out)) :
    ∃ x rs items, parseGeneric bs = some (x,bs.drop x.cursor) ∧
      x.total = bs.length ∧ x.total < 2^41 ∧
      ((x.cpp ∧ x.rust) ↔ x.n < 2^31 ∧ x.roots.length ≤ 16384 ∧
        Minimum.required x.n x.w ≤ x.data) ∧
      frame x.idx x.crc x.cache x.w x.z rs items = bs ∧
      Layered.fits x.w x.z rs items ∧ ¬badRefs rs items ∧
      Normal.read h lim items rs = some ys ∧ out = Normal.encode true true true items rs := by
  obtain ⟨x,_,r,a,p,q,load,e⟩ := unpack ok
  obtain ⟨_,_,q',fit,read⟩ := Normal.source data load
  rw [q] at q'
  cases q'
  obtain ⟨y,parse,size,cap,bounds⟩ := correspondence data load []
  rw [List.append_nil,p] at parse
  cases parse
  rw [Normal.verified] at e
  exact ⟨x,r,a,p,size,cap,bounds,Layered.exactFrame _ _ _ _ _ _ _ _ q,
    fit,Prefixes.forward read,read,e⟩

end Cells.Prefixes
#print axioms Cells.Prefixes.unpack
#print axioms Cells.Prefixes.feed
#print axioms Cells.Prefixes.characterize
#print axioms Cells.Prefixes.stable
#print axioms Cells.Prefixes.shorter
#print axioms Cells.Prefixes.invalid
#print axioms Cells.Prefixes.certified
namespace Cells.Prefixes
open Layered (Item)
open Cells.Union (Child)
variable {i j w z n lim : Nat} {refs tab rs bs out : List Nat} {items : List Item}
  {h : Roots.Hash} {ys : List Child}

-- The C++ reader increments only below two. The Rust reader saturates
-- a byte before clamping to two. Counters start at zero in both cases.
def bump (rust : Bool) (x : Nat) : Nat :=
  if rust then min (min (x+1) 255) 2 else if x < 2 then x+1 else x

def tally (rust : Bool) : List Nat → List Nat → Option (List Nat)
  | a, [] => some a
  | a, k::ks => if k < a.length then tally rust (a.modify k (bump rust)) ks else none

def tracks (a : List Nat) : Prop := ∀ x ∈ a, x ≤ 2

theorem step (rust : Bool) (a : List Nat) (ok : tracks a) (i : Nat) :
    tracks (a.modify i (bump rust)) := by
  intro x hx
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hx
  rw [List.getElem?_modify] at hk
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hk
  have b := ok _ (List.mem_iff_getElem?.mpr ⟨_,hv⟩)
  unfold bump
  repeat' first | omega | split

theorem counted (rust : Bool) (a : List Nat) (ok : tracks a)
    (bound : ∀ k ∈ refs, k < a.length) :
    ∃ b, tally rust a refs = some b ∧ b.length = a.length ∧
      ∀ i x, a[i]? = some x → b[i]? = some (min (x + refs.count i) 2) := by
  induction refs generalizing a with
  | nil =>
    refine ⟨a,rfl,rfl,?_⟩
    intro i x e
    have b := ok _ (List.mem_iff_getElem?.mpr ⟨_,e⟩)
    simpa [Nat.min_eq_left b] using e
  | cons k ks ih =>
    have pos := bound k (by simp)
    obtain ⟨b,p,s,t⟩ := ih _ (step rust a ok k)
      (by simpa using fun i (hi : i ∈ ks) => bound i (by simp [hi]))
    refine ⟨b,by simp [tally,pos,p],by simpa using s,?_⟩
    intro i x e
    have h := ok _ (List.mem_iff_getElem?.mpr ⟨_,e⟩)
    have u := t i (if k = i then bump rust x else x) (by simp [List.getElem?_modify,e])
    rw [u,List.count_cons]
    by_cases eq : k = i
    · simp only [beq_iff_eq,eq,ite_true,Option.some.injEq,bump]
      repeat' first | omega | split
    simp [eq]

def schedule (back : Bool) (rs : List Nat) (items : List Item) :=
  uses rs (if back then items.reverse else items)

theorem orders (back : Bool) : (schedule back rs items).Perm (uses rs items) := by
  unfold schedule uses
  apply List.Perm.append_left
  apply List.Perm.flatMap_right
  cases back <;> simp

theorem safe (ok : ¬badRefs rs items) : ∀ k ∈ uses rs items, k < items.length := by
  intro k hk
  apply Nat.lt_of_not_ge
  intro ge
  apply ok
  rcases List.mem_append.mp hk with ha|hb
  · exact .inr (.inl ⟨k,ha,ge⟩)
  obtain ⟨x,hx,hk⟩ := List.mem_flatMap.mp hb
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
  exact .inr (.inr ⟨i,x,hi,k,hk,.inr ge⟩)

def counters (rust back : Bool) (rs : List Nat) (items : List Item) :=
  tally rust (List.replicate items.length 0) (schedule back rs items)

theorem totals (ok : ¬badRefs rs items) (rust back : Bool) :
    ∃ a, counters rust back rs items = some a ∧ a.length = items.length ∧
      ∀ i, i < items.length → a[i]? = some (min ((uses rs items).count i) 2) := by
  have perm := orders (rs:=rs) (items:=items) back
  obtain ⟨b,p,s,t⟩ := counted (refs:=schedule back rs items) rust
    (List.replicate items.length 0) (by simp [tracks])
    (fun k hk => by simpa using safe ok k (perm.mem_iff.mp hk))
  refine ⟨b,p,by simpa using s,?_⟩
  intro i hi
  simpa [perm.count_eq i] using t i 0 (by simp [hi])

theorem atTag {e : Nat} (valid : tags true refs j tab) (get : tab[i]? = some e) :
    e % 2 = (decide (refs.count (j+i) > 1)).toNat := by
  induction tab generalizing i j with
  | nil => simp at get
  | cons x xs ih =>
    rw [tags] at valid
    cases i with
    | zero =>
      simp at get
      subst x
      exact valid.1 rfl
    | succ i =>
      rw [List.getElem?_cons_succ] at get
      rw [show j+i.succ = j+1+i by omega]
      exact ih valid.2 get

-- One slot per cell. A row can be referenced both as a root and as a
-- child. The same child repeated in a row contributes once per edge.
def checkedBits (w : Nat) (rs : List Nat) (items : List Item) : Prop :=
  ∀ rust back, ∃ a, counters rust back rs items = some a ∧ a.length = items.length ∧
    ∀ i, i < items.length → ∃ x e, a[i]? = some x ∧
      (Layered.entries true w (uses rs items) 0 0 items)[i]? = some e ∧
      x = min ((uses rs items).count i) 2 ∧
      (∀ candidate : Nat, (candidate % 2 = (decide (x > 1)).toNat ↔ candidate % 2 = e % 2))

theorem counterBits (ok : ¬badRefs rs items) : checkedBits w rs items := by
  intro rust back
  obtain ⟨a,p,s,t⟩ := totals ok rust back
  refine ⟨a,p,s,?_⟩
  intro i hi
  have get := List.getElem?_eq_getElem (l:=Layered.entries true w (uses rs items) 0 0 items)
    (i:=i) (by rw [countEntries];exact hi)
  refine ⟨_,_,t i hi,get,rfl,?_⟩
  have mark := atTag markers get
  rw [Nat.zero_add] at mark
  intro candidate
  simp only [mark,show (min ((uses rs items).count i) 2 > 1) ↔ ((uses rs items).count i > 1) by omega]

theorem fromBytes (data : Inverse.Bytes bs) (ok : convert h lim bs = some (ys,out)) :
    ∃ x rs items, parseGeneric bs = some (x,bs.drop x.cursor) ∧
      Layered.frame x.idx x.crc x.cache x.w x.z rs items = bs ∧
      (x.cache = true → checkedBits x.w rs items) ∧
      Normal.read h lim items rs = some ys ∧
      (let q := Normal.normalize items rs
       out = Normal.emit true true true q.1 q.2 ∧
       checkedBits (Normal.width q.1 q.2) q.1 q.2 ∧
       Normal.read h lim q.2 q.1 = some ys ∧ convert h lim out = some (ys,out)) := by
  obtain ⟨x,r,a,p,_,_,_,src,_,good,read,e⟩ := certified data ok
  have dest := Normal.preserved read
  refine ⟨x,r,a,p,src,fun _ => counterBits good,read,?_,counterBits (Prefixes.forward dest),dest,stable data ok⟩
  exact e

-- Changing a cache bit while keeping the body and number of entries
-- fixed cannot be explained by choosing a different set of cell rows.
theorem mismatch {a : List Nat} {rust back : Bool} {e x : Nat}
    (data : Inverse.Bytes bs) (valid : ¬badRefs rs items)
    (scan : Layered.scan w tab.length bs = some (items,[]))
    (done : counters rust back rs items = some a)
    (slot : a[i]? = some x) (get : tab[i]? = some e)
    (bad : e % 2 ≠ (decide (x > 1)).toNat) (other : List Item) :
    ¬bounded true w (uses rs other) 0 0 bs.length tab bs other ∧
    ¬streaming true w (uses rs other) 0 0 bs.length tab bs other := by
  rw [agree data,and_self]
  intro accept
  have same := (recover data ((agree data).mpr accept)).2.1
  obtain ⟨tail,p,_⟩ := accept
  rw [scan] at p
  cases p
  obtain ⟨b,t,s,check⟩ := counterBits (w:=w) valid rust back
  rw [done] at t
  cases t
  have lt : i < items.length := by rw [← s];exact (List.getElem?_eq_some_iff.mp slot).choose
  obtain ⟨y,f,q,u,_,test⟩ := check i lt
  rw [slot] at q
  cases q
  rw [same] at get
  rw [get] at u
  cases u
  exact bad ((test e).mpr rfl)

end Cells.Prefixes
#print axioms Cells.Prefixes.step
#print axioms Cells.Prefixes.counted
#print axioms Cells.Prefixes.orders
#print axioms Cells.Prefixes.safe
#print axioms Cells.Prefixes.totals
#print axioms Cells.Prefixes.atTag
#print axioms Cells.Prefixes.counterBits
#print axioms Cells.Prefixes.fromBytes
#print axioms Cells.Prefixes.mismatch
namespace Cells.Prefixes
open Cells.Union (Child)
abbrev Result := List Child × List Nat
variable {h : Roots.Hash} {lim n : Nat} {bs out tail : List Nat} {ys : List Child}

-- The cursor is represented by the unread suffix. Parse each frame's
-- own header and restrict checksum validation to the declared span.
def readOne (hash : Roots.Hash) (limit : Nat) (input : List Nat) :
    Option (Result × List Nat) := do
  let (x,_) ← parseGeneric input
  if x.total > input.length then none else
  let value ← convert hash limit (input.take x.total)
  return (value,input.drop x.total)

theorem atFrame {idx crc cache : Bool} {w z : Nat} {rs : List Nat} {items : List Layered.Item}
    (fit : Layered.fits w z rs items) (exact : Layered.frame idx crc cache w z rs items = bs)
    (ok : convert h lim bs = some (ys,out)) (tail : List Nat) :
    readOne h lim (bs ++ tail) = some ((ys,out),tail) := by
  subst bs
  obtain ⟨rest,p,_⟩ := generic (idx:=idx) (crc:=crc) (cache:=cache) (tail:=tail) fit
  have s : (fields idx crc cache w z rs items).total =
      (Layered.frame idx crc cache w z rs items).length := (size _ _ _ _ _ _ _).symm
  simp [readOne,p,s,ok]

theorem both (data : Inverse.Bytes bs) (ok : convert h lim bs = some (ys,out))
    (tail : List Nat) :
    readOne h lim (bs ++ tail) = some ((ys,out),tail) ∧
    readOne h lim (out ++ tail) = some ((ys,out),tail) := by
  obtain ⟨x,r,a,_,_,_,_,eq,fit,_,read,e⟩ := certified data ok
  have g := (Normal.successful read).1
  have f := Normal.fits (Normal.available g) (Normal.outputLegal (cache:=true) g fit)
  exact ⟨atFrame fit eq ok tail,atFrame (idx:=true) (crc:=true) f e.symm (stable data ok) tail⟩

theorem splitFrame (data : Inverse.Bytes bs) :
    readOne h lim bs = some ((ys,out),tail) ↔
    ∃ front, bs = front ++ tail ∧ convert h lim front = some (ys,out) := by
  constructor
  · intro ok
    obtain ⟨⟨x,_⟩,_,q⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at q
    split at q
    · contradiction
    obtain ⟨v,p,t⟩ := Option.bind_eq_some_iff.mp q
    cases t
    exact ⟨_,(List.take_append_drop _ _).symm,p⟩
  rintro ⟨front,rfl,ok⟩
  exact (both (fun b hb => data b (List.mem_append_left _ hb)) ok _).1

theorem firstCut {src : List UInt8} (ok : convert h lim (src.map UInt8.toNat) = some (ys,out))
    (lt : n < src.length) (other : Roots.Hash) (cap : Nat) :
    readOne other cap ((src.take n).map UInt8.toNat) = none := by
  cases q : readOne other cap ((src.take n).map UInt8.toNat) with
  | none => rfl
  | some v =>
    obtain ⟨⟨a,b⟩,t⟩ := v
    obtain ⟨front,e,c⟩ := (splitFrame (bytes _)).mp q
    have len := congrArg List.length e
    rw [List.length_map,List.length_take,List.length_append] at len
    have r := shorter (n:=front.length) ok (by omega) other cap
    have eq := congrArg (List.take front.length) e
    rw [List.map_take,List.take_take,Nat.min_eq_left (by omega),List.take_left] at eq
    rw [List.map_take,eq,c] at r
    contradiction

-- Stop at the first failed frame, retaining the input of that call.
-- This is a caller checkpoint, not a failed native seek position.
def readMany (hash : Roots.Hash) (limit : Nat) :
    Nat → List Nat → List Result × List Nat
  | 0, input => ([],input)
  | fuel+1, input =>
    match readOne hash limit input with
    | none => ([],input)
    | some (value,rest) =>
      let next := readMany hash limit fuel rest
      (value :: next.1,next.2)

abbrev Packet := List Nat × Result
def ready (hash : Roots.Hash) (limit : Nat) (ps : List Packet) :=
  ∀ p ∈ ps, Inverse.Bytes p.1 ∧ convert hash limit p.1 = some p.2

def pieces (canonical : Bool) (ps : List Packet) :=
  ps.flatMap (fun p => if canonical then p.2.2 else p.1)

variable {ps : List Packet}

theorem afterMany (good : ready h lim ps) (canonical : Bool) (extra : Nat)
    (tail : List Nat) :
    readMany h lim (ps.length + extra) (pieces canonical ps ++ tail) =
      let next := readMany h lim extra tail
      (ps.map Prod.snd ++ next.1,next.2) := by
  induction ps with
  | nil => simp [pieces]
  | cons p ps ih =>
    obtain ⟨src,roots,raw⟩ := p
    obtain ⟨data,ok⟩ := good (src,roots,raw) (by simp)
    have t := both data ok (pieces canonical ps ++ tail)
    have one : readOne h lim ((if canonical then raw else src) ++
        (pieces canonical ps ++ tail)) = some ((roots,raw),pieces canonical ps ++ tail) := by
      cases canonical
      · exact t.1
      exact t.2
    have eq := ih (fun x hx => good x (by simp [hx]))
    rw [List.length_cons,Nat.succ_add,readMany]
    simp only [pieces,List.flatMap_cons,List.append_assoc] at one eq ⊢
    rw [one]
    simp [eq]

theorem batch (good : ready h lim ps) (canonical : Bool) (tail : List Nat) :
    readMany h lim ps.length (pieces canonical ps ++ tail) = (ps.map Prod.snd,tail) := by
  simpa [readMany] using afterMany good canonical 0 tail

theorem lastCut {src : List UInt8} (good : ready h lim ps) (canonical : Bool)
    (ok : convert h lim (src.map UInt8.toNat) = some (ys,out)) (lt : n < src.length)
    (extra : Nat) :
    let partialFrame := (src.take n).map UInt8.toNat
    readMany h lim (ps.length + (extra+1)) (pieces canonical ps ++ partialFrame) =
      (ps.map Prod.snd,partialFrame) := by
  dsimp only
  rw [afterMany good]
  simp only [readMany,firstCut ok lt,List.append_nil]

-- A single-root consumer may read an optional one-byte flag immediately
-- after the declared frame. An absent byte means false.
def metadata (hash : Roots.Hash) (limit : Nat) (input : List Nat) := do
  let (([y],encoded),suffix) ← readOne hash limit input | none
  return (y,encoded,suffix.headD 0 != 0,suffix.drop 1)

theorem flagAtEnd {y : Child} (data : Inverse.Bytes bs)
    (ok : convert h lim bs = some ([y],out)) (tail : List Nat) :
    metadata h lim (bs ++ tail) = some (y,out,tail.headD 0 != 0,tail.drop 1) ∧
    metadata h lim (out ++ tail) = some (y,out,tail.headD 0 != 0,tail.drop 1) := by
  obtain ⟨a,b⟩ := both data ok tail
  simp [metadata,a,b]

theorem flagRoundTrip {y : Child} (data : Inverse.Bytes bs)
    (ok : convert h lim bs = some ([y],out)) (own : Bool) (tail : List Nat) :
    metadata h lim (bs ++ own.toNat :: tail) = some (y,out,own,tail) ∧
    metadata h lim out = some (y,out,false,[]) := by
  have a := (flagAtEnd data ok (own.toNat :: tail)).1
  have b := (flagAtEnd data ok []).2
  cases own <;> simp_all


-- Successful consumption recovers an exact partition of the input.
theorem partitioned {observed : List Result} (data : Inverse.Bytes bs)
    (done : readMany h lim n bs = (observed,tail)) (full : observed.length = n) :
    ∃ ps, ready h lim ps ∧ ps.map Prod.snd = observed ∧ bs = pieces false ps ++ tail := by
  induction n generalizing observed bs with
  | zero =>
    rw [readMany] at done
    cases done
    exact ⟨[],by simp [ready],rfl,rfl⟩
  | succ n ih =>
    rw [readMany] at done
    cases r : readOne h lim bs with
    | none =>
      rw [r] at done
      cases done
      contradiction
    | some value =>
      obtain ⟨⟨y,raw⟩,rest⟩ := value
      obtain ⟨src,eq,c⟩ := (splitFrame data).mp r
      subst bs
      rw [r] at done
      cases q : readMany h lim n rest with
      | mk more rem =>
        simp only [q,Prod.mk.injEq] at done
        obtain ⟨rfl,rfl⟩ := done
        have dr : Inverse.Bytes rest := fun b hb => data b (List.mem_append_right _ hb)
        obtain ⟨ps,ok,p,e⟩ := ih dr q (by simpa using full)
        refine ⟨(src,y,raw)::ps,?_,by simp [p],?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl|h
          · exact ⟨fun b hb => data b (List.mem_append_left _ hb),c⟩
          exact ok a h
        simp [e,pieces]

end Cells.Prefixes
#print axioms Cells.Prefixes.atFrame
#print axioms Cells.Prefixes.both
#print axioms Cells.Prefixes.splitFrame
#print axioms Cells.Prefixes.firstCut
#print axioms Cells.Prefixes.afterMany
#print axioms Cells.Prefixes.batch
#print axioms Cells.Prefixes.lastCut
#print axioms Cells.Prefixes.flagAtEnd
#print axioms Cells.Prefixes.flagRoundTrip
#print axioms Cells.Prefixes.partitioned

namespace Cells.Prefixes

variable {h : Roots.Hash} {lim n : Nat} {bs tail : List Nat} {ys : List Result}

theorem resumeOne {v : Result} (data : Inverse.Bytes bs)
    (done : readOne h lim bs = some (v,tail)) (more : List Nat) :
    readOne h lim (bs ++ more) = some (v,tail ++ more) := by
  obtain ⟨r,out⟩ := v
  obtain ⟨src,eq,c⟩ := (splitFrame data).mp done
  subst bs
  rw [List.append_assoc]
  exact (both (fun b hb => data b (List.mem_append_left _ hb)) c _).1

theorem retained (data : Inverse.Bytes bs)
    (done : readMany h lim n bs = (ys,tail)) :
    ys.length ≤ n ∧ Inverse.Bytes tail ∧
    (ys.length < n → readOne h lim tail = none) := by
  induction n generalizing bs ys with
  | zero =>
    rw [readMany] at done
    cases done
    exact ⟨Nat.le_refl _,data,by simp⟩
  | succ n ih =>
    rw [readMany] at done
    cases r : readOne h lim bs with
    | none =>
      rw [r] at done
      cases done
      exact ⟨Nat.zero_le _,data,fun _ => r⟩
    | some v =>
      obtain ⟨⟨y,out⟩,rest⟩ := v
      obtain ⟨src,eq,_⟩ := (splitFrame data).mp r
      subst bs
      rw [r] at done
      obtain ⟨⟨more,left⟩,q⟩ := show ∃ p, readMany h lim n rest = p from ⟨_,rfl⟩
      simp only [q,Prod.mk.injEq] at done
      obtain ⟨rfl,rfl⟩ := done
      obtain ⟨le,d,stop⟩ := ih (fun b hb => data b (List.mem_append_right _ hb)) q
      exact ⟨Nat.succ_le_succ le,d,fun lt => stop (Nat.lt_of_succ_lt_succ lt)⟩

theorem resume (data : Inverse.Bytes bs)
    (done : readMany h lim n bs = (ys,tail)) (more : List Nat) :
    readMany h lim n (bs ++ more) =
      let next := readMany h lim (n - ys.length) (tail ++ more)
      (ys ++ next.1,next.2) := by
  induction n generalizing bs ys with
  | zero =>
    rw [readMany] at done
    cases done
    rfl
  | succ n ih =>
    rw [readMany] at done
    cases r : readOne h lim bs with
    | none =>
      rw [r] at done
      cases done
      simp
    | some v =>
      obtain ⟨⟨y,out⟩,rest⟩ := v
      have e := resumeOne data r more
      obtain ⟨src,eq,_⟩ := (splitFrame data).mp r
      subst bs
      rw [r] at done
      obtain ⟨⟨moreYs,left⟩,q⟩ := show ∃ p, readMany h lim n rest = p from ⟨_,rfl⟩
      simp only [q,Prod.mk.injEq] at done
      obtain ⟨rfl,rfl⟩ := done
      have step := ih (fun b hb => data b (List.mem_append_right _ hb)) q
      rw [readMany,e]
      simp [step]

def incremental (hash : Roots.Hash) (cap : Nat) :
    List (List Nat) → Nat → List Nat → List Result × List Nat
  | [], fuel, pending => readMany hash cap fuel pending
  | chunk :: chunks, fuel, pending =>
    let step := readMany hash cap fuel pending
    let next := incremental hash cap chunks (fuel - step.1.length) (step.2 ++ chunk)
    (step.1 ++ next.1,next.2)

theorem allCuts (chunks : List (List Nat)) (data : Inverse.Bytes bs)
    (valid : ∀ chunk ∈ chunks, Inverse.Bytes chunk) :
    incremental h lim chunks n bs = readMany h lim n (bs ++ chunks.flatten) := by
  induction chunks generalizing n bs with
  | nil => simp [incremental]
  | cons x xs ih =>
    obtain ⟨⟨rows,rest⟩,q⟩ := show ∃ p, readMany h lim n bs = p from ⟨_,rfl⟩
    have dr := (retained data q).2.1
    have dx := valid x (by simp)
    have d : Inverse.Bytes (rest ++ x) := by
      intro b hb
      exact (List.mem_append.mp hb).elim (dr b) (dx b)
    rw [resume data q,incremental]
    simp only [q,ih d (fun chunk hc => valid chunk (by simp [hc])),
      List.flatten_cons,List.append_assoc]

theorem fragmented {ps : List Packet} (good : ready h lim ps)
    (chunks : List (List Nat)) (data : Inverse.Bytes bs)
    (valid : ∀ chunk ∈ chunks, Inverse.Bytes chunk) (canonical : Bool)
    (eq : bs ++ chunks.flatten = pieces canonical ps ++ tail) :
    incremental h lim chunks ps.length bs = (ps.map Prod.snd,tail) := by
  rw [allCuts chunks data valid,eq,batch good]

theorem incomplete (chunks : List (List Nat)) (data : Inverse.Bytes bs)
    (valid : ∀ chunk ∈ chunks, Inverse.Bytes chunk)
    (done : incremental h lim chunks n bs = (ys,tail)) (short : ys.length < n) :
    readOne h lim tail = none ∧ Inverse.Bytes tail := by
  rw [allCuts chunks data valid] at done
  have full : Inverse.Bytes (bs ++ chunks.flatten) := by
    intro b hb
    rcases List.mem_append.mp hb with left|right
    · exact data b left
    obtain ⟨c,hc,ins⟩ := List.mem_flatten.mp right
    exact valid c hc b ins
  have t := retained full done
  exact ⟨t.2.2 short,t.2.1⟩
end Cells.Prefixes
#print axioms Cells.Prefixes.resumeOne
#print axioms Cells.Prefixes.retained
#print axioms Cells.Prefixes.resume
#print axioms Cells.Prefixes.allCuts
#print axioms Cells.Prefixes.fragmented
#print axioms Cells.Prefixes.incomplete

namespace Cells.Prefixes
variable {h : Roots.Hash} {lim n : Nat} {bs tail : List Nat} {ys : List Result}

theorem reduceFuel (data : Inverse.Bytes bs)
    (done : readMany h lim n bs = (ys,tail)) :
    readMany h lim ys.length bs = (ys,tail) := by
  induction n generalizing bs ys with
  | zero =>
    rw [readMany] at done
    cases done
    rfl
  | succ n ih =>
    rw [readMany] at done
    cases r : readOne h lim bs with
    | none =>
      rw [r] at done
      cases done
      rfl
    | some v =>
      obtain ⟨⟨y,out⟩,rest⟩ := v
      obtain ⟨src,eq,_⟩ := (splitFrame data).mp r
      subst bs
      rw [r] at done
      obtain ⟨⟨more,left⟩,q⟩ := show ∃ p, readMany h lim n rest = p from ⟨_,rfl⟩
      simp only [q,Prod.mk.injEq] at done
      obtain ⟨rfl,rfl⟩ := done
      have step := ih (fun b hb => data b (List.mem_append_right _ hb)) q
      simp only [List.length_cons,readMany,r,step]

theorem reversible (chunks : List (List Nat)) (data : Inverse.Bytes bs)
    (valid : ∀ chunk ∈ chunks, Inverse.Bytes chunk)
    (done : incremental h lim chunks n bs = (ys,tail)) :
    ∃ ps, ready h lim ps ∧ ps.map Prod.snd = ys ∧ bs ++ chunks.flatten = pieces false ps ++ tail := by
  rw [allCuts chunks data valid] at done
  have full : Inverse.Bytes (bs ++ chunks.flatten) := by
    intro b hb
    rcases List.mem_append.mp hb with left|right
    · exact data b left
    obtain ⟨c,hc,ins⟩ := List.mem_flatten.mp right
    exact valid c hc b ins
  exact partitioned full (reduceFuel full done) rfl

theorem partialTail {ps : List Packet} {src : List UInt8} {roots : List Cells.Union.Child}
    {out : List Nat} (good : ready h lim ps) (canonical : Bool)
    (ok : convert h lim (src.map UInt8.toNat) = some (roots,out)) (lt : n < src.length)
    (extra : Nat) (chunks : List (List Nat)) (data : Inverse.Bytes bs)
    (valid : ∀ chunk ∈ chunks, Inverse.Bytes chunk)
    (eq : bs ++ chunks.flatten = pieces canonical ps ++ (src.take n).map UInt8.toNat) :
    incremental h lim chunks (ps.length + (extra+1)) bs =
      (ps.map Prod.snd,(src.take n).map UInt8.toNat) := by
  rw [allCuts chunks data valid,eq]
  exact lastCut good canonical ok lt extra
end Cells.Prefixes
#print axioms Cells.Prefixes.reduceFuel
#print axioms Cells.Prefixes.reversible
#print axioms Cells.Prefixes.partialTail

namespace Cells.StoredGraph
open Cells.Layered
open Cells.Union (Child)
variable {h : Roots.Hash} {lim i w z : Nat} {xs ys : List Child}
  {items : List Item} {cs : List Wire} {rs : List Nat}
  {c : Wire} {x : Child} {idx crc cache back : Bool} {f : Nat → List Nat}

abbrev Bank := Nat → List Nat

def put (f : Bank) : Nat → List Item → List Item
  | _, [] => []
  | j,a::as => (a.1,a.2.1,f j)::put f (j+1) as

def rows (f : Bank) : Nat → List Wire → List Wire
  | _, [] => []
  | j,r::rs => {r with stored := f j}::rows f (j+1) rs

def agrees (f : Bank) : Nat → List Child → Bool
  | _, [] => true
  | j,y::ys => ((f j).isEmpty || f j == Special.fields y.2) && agrees f (j+1) ys

theorem change (ok : step h back lim c xs = some x) (s : List Nat) :
    step h back lim {c with stored := s} xs =
      if s.isEmpty || s == Special.fields x.2 then some x else none := by
  rcases c with ⟨k,t,d,p,r,b⟩
  unfold step at *
  split at ok
  · rename_i valid
    dsimp only at ok
    split at ok
    · rename_i checks
      cases ok
      simp only [Bool.and_eq_true] at checks
      split
      case isFalse bad => exact False.elim (bad valid)
      dsimp only
      apply ite_congr
      · simp only [Bool.and_eq_true]
        exact propext ⟨fun e => e.1.2,fun e => ⟨⟨checks.1.1,e⟩,checks.2⟩⟩
      · intro _; rfl
      · intro _; rfl
    contradiction
  · contradiction

theorem rebuild (ok : build h back lim i cs = some xs) (f : Bank) :
    build h back lim i (rows f i cs) = if agrees f i xs then some xs else none := by
  induction cs generalizing i xs with
  | nil => simp [build] at ok; subst xs; rfl
  | cons c cs ih =>
    obtain ⟨tail,b,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨links,l,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨child,s,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    simp only [rows,build,ih b,agrees]
    by_cases a : agrees f (i+1) tail = true
    · simp only [a,ite_true,Option.bind_eq_bind,Option.bind,l,change s,Bool.and_true]
      by_cases q : ((f i).isEmpty || f i == Special.fields child.2) = true <;> simp only [q, ↓reduceIte] <;> rfl
    · simp [Bool.eq_false_iff.mpr a]

theorem projection (p : items.mapM project = some cs) (f : Bank) (j : Nat) :
    (put f j items).mapM project = some (rows f j cs) := by
  induction items generalizing cs j with
  | nil => simp at p; subst cs; rfl
  | cons a as ih =>
    rw [List.mapM_cons] at p
    obtain ⟨c,t,q⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨tail,b,e⟩ := Option.bind_eq_some_iff.mp q
    cases e
    obtain ⟨new,refs⟩ := Normal.remap a t c.refs (f j)
    conv at new => lhs; rw [refs]
    simp only [put,rows,List.mapM_cons,ih b]
    rw [show project (a.1,a.2.1,f j) = some {c with stored := f j} from new]
    rfl

theorem exactBank (f : Bank) :
    agrees f i xs = true ↔ ∀ j y, xs[j]? = some y →
      f (i+j) = [] ∨ f (i+j) = Special.fields y.2 := by
  induction xs generalizing i with
  | nil => simp [agrees]
  | cons y ys ih =>
    simp only [agrees,Bool.and_eq_true,Bool.or_eq_true,List.isEmpty_iff,beq_iff_eq,ih]
    constructor
    · rintro ⟨a,b⟩ (_|j) v t
      · simp at t; subst v; exact a
      · simpa only [show i+1+j=i+j.succ by omega] using b j v t
    · intro a
      exact ⟨a 0 y rfl,fun j v t => by
        simpa only [show i+j.succ=i+1+j by omega] using a j.succ v t⟩

def supply (pick : Nat → Bool) (xs : List Child) : Bank :=
  fun j => if pick j then Special.fields (xs[j]?.getD (0,[])).2 else []

theorem supplied (pick : Nat → Bool) (xs : List Child) :
    agrees (supply pick xs) 0 xs = true := by
  rw [exactBank]
  intro j y e
  cases h : pick j <;> simp [supply,h,e]

theorem lengths {os : List Roots.Observation} (v : Special.valid os) :
    (Special.fields os).length = 34*os.length ∧ Inverse.Bytes (Special.fields os) := by
  induction os with
  | nil => simp [Special.fields,Inverse.Bytes]
  | cons a as ih =>
    obtain ⟨len,bytes⟩ := ih (Special.tail v)
    have g := v a (by simp)
    constructor
    · simp only [Special.fields,List.flatMap_cons,List.length_append,List.length_cons,
        g.2.1,Special.depthBytes,List.length_nil] at len ⊢
      omega
    · have d := Special.depth g
      simp only [Inverse.Bytes,Special.fields,List.flatMap_cons,List.mem_append] at bytes ⊢
      intro x mem
      rcases mem with (q|q)|(q|q)
      · exact g.2.2 _ q
      · exact bytes _ (.inl q)
      · exact d _ q
      · exact bytes _ (.inr q)

theorem tag {a : Item} (p : project a = some c) : c.tag = a.2.1 := by
  rcases a with ⟨⟨s,o,pl,r⟩,m,z⟩
  simp only [project] at *
  split at p
  · contradiction
  split at p
  · simp_all; subst c; rfl
  split at p
  · contradiction
  split at p <;> simp_all <;> subst c <;> rfl

theorem shape (f : Bank) (j : Nat) :
    (put f j items).length = items.length ∧
    (put f j items).map Normal.key = items.map Normal.key ∧
    ∀ k a, items[k]? = some a → (put f j items)[k]? = some (a.1,a.2.1,f (j+k)) := by
  induction items generalizing j with
  | nil => simp [put]
  | cons a as ih =>
    obtain ⟨len,keys,atK⟩ := ih (j+1)
    refine ⟨by simp [put,len],by rw [put,List.map_cons,List.map_cons,keys]; rfl,?_⟩
    rintro (_|k) x hx
    · simp at hx; subst x; rfl
    · simpa only [put,List.getElem?_cons_succ,show j+k.succ=j+1+k by omega] using atK k x hx

theorem preserve (p : items.mapM project = some cs) (b : build h false lim 0 cs = some xs)
    (v : ∀ a ∈ items, valid w a) (f : Bank)
    (ok : agrees f 0 xs = true) :
    ∀ a ∈ put f 0 items, valid w a ∧ Inverse.Bytes a.2.2 := by
  intro a mem
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hk
  rw [(shape f 0).1] at lt
  have e := List.getElem?_eq_getElem lt
  obtain ⟨c,t,pc⟩ := (Normal.projectAt p).2 _ _ e
  obtain ⟨y,links,loc,_,stepOK⟩ := atRow b t
  obtain ⟨_,_,_,_,len,good,_⟩ := rowInfo stepOK
  obtain ⟨size,data⟩ := lengths good
  rw [len,tag pc] at size
  have aeq := (shape f 0).2.2 k _ e
  rw [hk] at aeq
  cases aeq
  obtain ⟨r,m,_⟩ := v _ (List.mem_of_getElem? e)
  rcases (exactBank f).mp ok k y loc with empty|full
  · exact ⟨⟨r,m,.inl empty⟩,by dsimp only; rw [empty]; simp [Inverse.Bytes]⟩
  · exact ⟨⟨r,m,.inr (by simpa only [full,width] using size)⟩,by simpa only [full] using data⟩

theorem rewriteRoots (b : build h false lim 0 cs = some xs)
    (r : roots h false lim cs rs = some ys) (f : Bank) :
    roots h back lim (rows f 0 cs) rs = if agrees f 0 xs then some ys else none := by
  have forward : roots h false lim (rows f 0 cs) rs = (if agrees f 0 xs then some ys else none) := by
    unfold roots at r ⊢
    rw [rebuild b]
    rw [b] at r
    cases a : agrees f 0 xs
    · rfl
    exact r
  cases back
  · exact forward
  · rw [← rootAgreement]
    exact forward

def limitOK (cache : Bool) (w z : Nat) (items : List Item) :=
  Normal.scale cache (items.flatMap (wire w)).length < 256^z

theorem framed (fit : fits w z rs (put f 0 items))
    (mode : cache = true → idx = true)
    (space : limitOK cache w z (put f 0 items))
    (p : items.mapM project = some cs)
    (b : build h false lim 0 cs = some xs)
    (r : roots h false lim cs rs = some ys) :
    load h back lim idx crc cache w z (frame idx crc cache w z rs (put f 0 items)) =
      if agrees f 0 xs then some ys else none := by
  rw [accepted fit mode _ (projection p f 0),rewriteRoots b r]
  intro _
  apply Normal.capacity _ _ _ _ _ _ _ fit.2.2.1
  simpa only [Nat.zero_add,limitOK] using space

theorem writeRead (fit : fits w z rs items)
    (mode : cache = true → idx = true)
    (p : items.mapM project = some cs)
    (b : build h false lim 0 cs = some xs)
    (r : roots h false lim cs rs = some ys)
    (ok : agrees f 0 xs = true)
    (space : limitOK cache w z (put f 0 items)) :
    let output := put f 0 items
    let bs := frame idx crc cache w z rs output
    fits w z rs output ∧ parse idx crc cache w z bs = some (rs,output) ∧
    (∀ direction, load h direction lim idx crc cache w z bs = some ys) ∧
    Prefixes.convert h lim bs = some (ys,Normal.encode true true true items rs) := by
  obtain ⟨lo,hi,zlo,zhi,n,nr,_,refs,v⟩ := fit
  have derived : fits w z rs (put f 0 items) := by
    refine ⟨lo,hi,zlo,zhi,?_,nr,?_,refs,fun a ha => (preserve p b v f ok a ha).1⟩
    · rw [(shape f 0).1]; exact n
    · unfold limitOK Normal.scale at space
      split at space <;> omega
  have success : ∀ direction, load h direction lim idx crc cache w z
      (frame idx crc cache w z rs (put f 0 items)) = some ys := by
    intro direction
    rw [framed derived mode space p b r,ok]
    rfl
  have parsed := Layered.roundtrip idx crc cache w z rs _ derived
  refine ⟨derived,parsed,success,?_⟩
  have conv := Prefixes.feed derived parsed (success false)
  rw [Normal.verified] at conv
  simpa only [Normal.encode,Normal.normalize,(shape f 0).2.1] using conv

theorem mismatch (fit : fits w z rs (put f 0 items))
    (mode : cache = true → idx = true)
    (space : limitOK cache w z (put f 0 items))
    (p : items.mapM project = some cs)
    (b : build h false lim 0 cs = some xs)
    (r : roots h false lim cs rs = some ys)
    (loc : xs[i]? = some x) (nz : f i ≠ []) (bad : f i ≠ Special.fields x.2) :
    let bs := frame idx crc cache w z rs (put f 0 items)
    parse idx crc cache w z bs = some (rs,put f 0 items) ∧
    (∀ direction, load h direction lim idx crc cache w z bs = none) ∧
    Prefixes.convert h lim bs = none := by
  have no : agrees f 0 xs ≠ true := by
    intro same
    have a := (exactBank f).mp same i x loc
    rw [Nat.zero_add] at a
    exact a.elim nz bad
  have fail : ∀ direction, load h direction lim idx crc cache w z
      (frame idx crc cache w z rs (put f 0 items)) = none := by
    intro direction
    rw [framed fit mode space p b r,ite_eq_right no]
  refine ⟨Layered.roundtrip _ _ _ _ _ _ _ fit,fail,?_⟩
  obtain ⟨tail,parsed,_⟩ := Prefixes.generic (idx:=idx) (crc:=crc) (cache:=cache) (tail:=[]) fit
  rw [List.append_nil] at parsed
  cases e : Prefixes.convert h lim (frame idx crc cache w z rs (put f 0 items)) with
  | none => rfl
  | some y =>
    obtain ⟨a,d⟩ := y
    obtain ⟨_,_,_,_,q,_,loadOK,_⟩ := Prefixes.unpack e
    rw [parsed] at q
    cases q
    have badLoad := (fail false).symm.trans loadOK
    contradiction

def store (hash : Roots.Hash) (cap : Nat) (pick : Nat → Bool) (src : List Nat) := do
  let (header,_) ← Prefixes.parseGeneric src
  let (starts,entries) ← parse header.idx header.crc header.cache header.w header.z src
  let wires ← entries.mapM project
  let table ← build hash false cap 0 wires
  return (header.w, header.z, starts, put (supply pick table) 0 entries)

theorem transform (bytes : Inverse.Bytes src)
    (good : Prefixes.convert h lim src = some (ys,out)) (pick : Nat → Bool) :
    ∃ u l starts edited, store h lim pick src = some (u,l,starts,edited) ∧
      (∀ a ∈ edited, valid u a ∧ Inverse.Bytes a.2.2) ∧
      ∀ (index check cacheBits : Bool), (cacheBits = true → index = true) →
        limitOK cacheBits u l edited →
        let dst := frame index check cacheBits u l starts edited
        parse index check cacheBits u l dst = some (starts,edited) ∧
        (∀ dir, load h dir lim index check cacheBits u l dst = some ys) ∧
        Prefixes.convert h lim dst = some (ys,out) := by
  obtain ⟨hdr,starts,items,head,_,_,_,eq,fit,_,read,outEq⟩ := Prefixes.certified bytes good
  obtain ⟨ws,p,r⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨table,b,_⟩ := rootInfo r
  let f := supply pick table
  have ok := supplied pick table
  have parsed := Layered.roundtrip hdr.idx hdr.crc hdr.cache _ _ _ _ fit
  rw [eq] at parsed
  refine ⟨hdr.w,hdr.z,starts,put f 0 items,?_,preserve p b fit.2.2.2.2.2.2.2.2 f ok,?_⟩
  · simp only [store,head,Option.bind_eq_bind,Option.bind,parsed,p,b]
    rfl
  · intro index check cacheBits mode space
    rw [outEq]
    exact (writeRead (crc:=check) fit mode p b r ok space).2
#print axioms change
#print axioms rebuild
#print axioms projection
#print axioms exactBank
#print axioms supplied
#print axioms lengths
#print axioms tag
#print axioms shape
#print axioms preserve
#print axioms rewriteRoots
#print axioms framed
#print axioms writeRead
#print axioms mismatch
#print axioms transform
end Cells.StoredGraph

namespace Cells.Weighed
open Layered (Item Wire)
open Cells.Union (Child)
variable {cs : List Record} {rs : List Nat} {items : List Item} {ys : List Child}
  {i j w z lim : Nat} {h : Roots.Hash} {idx crc cache : Bool}

structure Plan where
  starts : List Nat
  body : List Item
  flags : List Bool

def plan (cs : List Record) (rs : List Nat) : Plan :=
  let weights := (Weight.stages cs).2.2
  let zero := fun i => weights i == 0
  let order := (Visit.run cs rs zero).order
  ⟨rs.map (Reindex.slot order.zipIdx), (Visit.rewrite cs order).map Normal.restore,
    order.map zero⟩

def arrange (items : List Item) (rs : List Nat) : Plan :=
  let (starts,ordered) := Import.post (items.map Normal.key) rs
  let (t,cs) := Import.prepare ordered
  plan cs (starts.map (Reindex.slot t))

theorem schedule (items : List Item) (rs : List Nat) :
    arrange items rs = plan (Import.load (items.map Normal.key) rs).2
      (Import.load (items.map Normal.key) rs).1 := by
  simp only [arrange,Import.prepareEq,Import.load,Import.merge]

theorem canonical (items : List Item) (rs : List Nat) :
    ((arrange items rs).starts,(arrange items rs).body) = Normal.normalize items rs := by
  rw [schedule]
  simp only [plan,Normal.normalize,Fixed.canonical,Visit.reorder,Weight.stagesEq]
  rfl

theorem flags (cs : List Record) (rs : List Nat) :
    (plan cs rs).flags.length = (plan cs rs).body.length := by
  simp [plan,Visit.rewrite]

theorem imported (g : Forest.Good cs rs) :
    Forest.Good (Import.load cs rs).2 (Import.load cs rs).1 ∧
    ∀ i < (Import.load cs rs).2.length,
      Reindex.Reach (Import.load cs rs).2 (Import.load cs rs).1 i := by
  have q := Import.loaded (Forest.initial g)
  have s := Graph.rootedIff.mp (Graph.targetRoots q)
  exact ⟨⟨q.dst,q.dstPlain,s.2,s.1⟩,fun _ hi => Reindex.noDead q hi⟩

def order (cs : List Record) (rs : List Nat) :=
  (Visit.run cs rs (Weight.labels cs)).order

theorem tracked (g : Forest.Good cs rs) (mem : Reindex.Reach cs rs i) :
    let ids := order cs rs
    let atWire := Reindex.slot ids.zipIdx i
    (ids[atWire]? = some i) ∧
    (plan cs rs).body[atWire]? = some (Normal.restore (Reindex.move ids.zipIdx (Visit.cell cs i))) ∧
    (plan cs rs).flags[atWire]? = some (Weight.labels cs i) ∧
    ((plan cs rs).flags[atWire]? = some true ↔
       Weight.caps cs (Weight.initial cs) i <
       1 + Weight.total (Weight.final cs (Weight.caps cs (Weight.initial cs))) (Visit.edges cs i)) := by
  have m : i ∈ order cs rs := (Visit.exactDomain g.valid g.starts _).mpr mem
  have e : (order cs rs)[Reindex.slot (order cs rs).zipIdx i]? = some i := by
    rw [Visit.position m,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem m)]
    simp [List.getElem_idxOf]
  have p : plan cs rs =
    ⟨rs.map (Reindex.slot (order cs rs).zipIdx),
      (Visit.rewrite cs (order cs rs)).map Normal.restore,(order cs rs).map (Weight.labels cs)⟩ := by
    simp only [plan,Weight.stagesEq]
    rfl
  dsimp only
  rw [p]
  simp only [List.getElem?_map, Visit.mapped m, e,Option.map_some,Option.some.injEq,
    Weight.zeroIff g.valid (Visit.reachBound g.valid g.starts mem), and_self]

theorem importedSlot (g : Forest.Good (items.map Normal.key) rs)
    (hi : i < (Import.load (items.map Normal.key) rs).2.length) :
    let q := Import.load (items.map Normal.key) rs
    let slot := Reindex.slot (order q.2 q.1).zipIdx i
    (arrange items rs).flags[slot]? = some (Weight.labels q.2 i) := by
  rw [schedule]
  exact (tracked (imported g).1 ((imported g).2 i hi)).2.2.1

theorem volume (valid : ∀ a ∈ items, Layered.valid w a) (hw : w ≤ 4) :
    (items.flatMap (Layered.wire w)).length ≤ 282*items.length := by
  induction items with
  | nil => simp
  | cons x tail ih =>
    obtain ⟨⟨⟨r,_,d,_⟩,_⟩,m,s⟩ := valid x (by simp)
    have marked : x.2.2.length ≤ 136 := by
      have small : Levels.count x.2.1 ≤ 3 := by
        have test : ∀ v : Fin 8, Levels.count v.val ≤ 3 := by decide
        exact test ⟨_,m⟩
      rcases s with e|e
      · simp [e]
      · rw [e,Layered.width]; omega
    have bits : x.1.odd.toNat ≤ 1 := by cases x.1.odd <;> decide
    have refs := Nat.mul_le_mul r hw
    specialize ih (fun y a => valid y (by simp [a]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have e : (Layered.wire w x).length =
        x.1.payload.length + x.1.refs.length*w + 2 + x.2.2.length := by
      simp [Layered.wire,Frames.manyLength]
      omega
    omega

def selected (flags : List Bool) (i : Nat) := flags[i]?.getD false

def decorate (hash : Roots.Hash) (cap : Nat) (xs : List Item) (flags : List Bool) := do
  let cs ← xs.mapM Layered.project
  let table ← Layered.build hash false cap 0 cs
  return StoredGraph.put (StoredGraph.supply (selected flags) table) 0 xs

theorem marked (p : items.mapM Layered.project = some wires)
    (b : Layered.build h false lim 0 wires = some xs)
    (a : items[i]? = some entry) (v : xs[i]? = some child) (flags : List Bool) :
    ∃ edited, decorate h lim items flags = some edited ∧
      edited[i]? = some (entry.1,entry.2.1,
        if selected flags i then Special.fields child.2 else []) ∧
      ((edited[i]?.map fun x => x.2.2.isEmpty) = some false ↔ selected flags i = true) := by
  let f := StoredGraph.supply (selected flags) xs
  have eq := (StoredGraph.shape f 0).2.2 i entry a
  simp only [f,StoredGraph.supply,Nat.zero_add,v,Option.getD_some] at eq
  obtain ⟨c,t,_⟩ := (Normal.projectAt p).2 _ _ a
  obtain ⟨y,links,loc,_,stepOK⟩ := Layered.atRow b t
  rw [v] at loc
  cases loc
  obtain ⟨_,_,_,_,len,good,_⟩ := Layered.rowInfo stepOK
  have e := (StoredGraph.lengths good).1
  rw [len] at e
  have nonempty : Special.fields child.2 ≠ [] := by intro z; rw [z,List.length_nil] at e; omega
  refine ⟨StoredGraph.put f 0 items,?_,eq,?_⟩
  · simp only [decorate,p,Option.bind_eq_bind,Option.bind,b]; rfl
  · change ((StoredGraph.put (StoredGraph.supply (selected flags) xs) 0 items)[i]?.map _ = _) ↔ _
    rw [eq]
    cases selected flags i <;> simp [nonempty]

theorem offsets (fit : Layered.fits w z rs items)
    (width : w = Normal.width rs items)
    (ok : Normal.read h lim items rs = some ys) (flags : List Bool)
    (mode : cache = true → idx = true) :
    ∃ edited, decorate h lim items flags = some edited ∧
      let off := Normal.offset cache rs edited
      let bs := Normal.emit idx crc cache rs edited
      0 < off ∧ off ≤ 8 ∧
      Layered.parse idx crc cache w off bs = some (rs,edited) ∧
      (∀ direction, Layered.load h direction lim idx crc cache w off bs = some ys) ∧
      Prefixes.convert h lim bs = some (ys,Normal.encode true true true items rs) := by
  obtain ⟨ws,p,r⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨xs,b,_⟩ := Layered.rootInfo r
  let f := StoredGraph.supply (selected flags) xs
  let edited := StoredGraph.put f 0 items
  let off := Normal.offset cache rs edited
  have eq : edited.length = items.length := (StoredGraph.shape _ _).1
  have weq : Normal.width rs edited = w := by rw [width]; simp only [Normal.width,eq]
  have agreed := StoredGraph.supplied (selected flags) xs
  obtain ⟨a,d,_,_,n,nr,_,refs,v⟩ := fit
  have good : ∀ x ∈ edited, Layered.valid w x :=
    fun x mem => (StoredGraph.preserve p b v f agreed x mem).1
  have volumeBound := volume good d
  have starts := (Normal.successful (hash:=h) (limit:=lim) (items:=items) (rs:=rs) (ys:=ys)
    (by simp only [Normal.read,p,Option.bind_eq_bind,Option.bind]; exact r)).1
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil rs starts.nonempty
  have pos : j < items.length := by simpa only [List.length_map] using starts.starts _ hj
  have mini := Layered.minSize w edited
  have maxItems := (Width.capacity _ 4).mp (Nat.le_trans ((Width.capacity _ w).mpr n) d)
  have bounds : 0 < Normal.lengthOf cache rs edited ∧ Normal.lengthOf cache rs edited < 256^8 := by
    unfold Normal.lengthOf Normal.scale
    rw [weq]
    split <;> omega
  have lo : 0 < off := Width.positive bounds.1
  have hi : off ≤ 8 := (Width.capacity _ _).mpr bounds.2
  have space : StoredGraph.limitOK cache w off edited := by
    have q := Width.fit (Normal.lengthOf cache rs edited)
    change Normal.lengthOf cache rs edited < 256^off at q
    unfold Normal.lengthOf at q
    rw [weq] at q
    exact q
  have body : (edited.flatMap (Layered.wire w)).length < 256^off := by
    unfold StoredGraph.limitOK Normal.scale at space
    split at space <;> omega
  have dst : Layered.fits w off rs edited := ⟨a,d,lo,hi,eq ▸ n,nr,body,refs,good⟩
  have loaded : ∀ direction, Layered.load h direction lim idx crc cache w off
      (Layered.frame idx crc cache w off rs edited) = some ys := by
    intro direction
    rw [StoredGraph.framed dst mode space p b r,agreed]
    rfl
  have parsed := Layered.roundtrip idx crc cache w off rs edited dst
  have conv := Prefixes.feed dst parsed (loaded false)
  rw [Normal.verified] at conv
  refine ⟨edited,?_,lo,hi,?_⟩
  · simp only [decorate,p,Option.bind_eq_bind,Option.bind,b]; rfl
  · simp only [Normal.emit,weq]
    refine ⟨parsed,loaded,?_⟩
    have keys : edited.map Normal.key = items.map Normal.key := (StoredGraph.shape f 0).2.1
    simpa only [Normal.encode,Normal.normalize,keys] using conv

def write (hash : Roots.Hash) (cap : Nat) (index check bits : Bool)
    (items : List Item) (rs : List Nat) := do
  let a := arrange items rs
  let edited ← decorate hash cap a.body a.flags
  return Normal.emit index check bits a.starts edited

theorem internal (fit : Layered.fits w z rs items)
    (ok : Normal.read h lim items rs = some ys)
    (mode : cache = true → idx = true) :
    let a := arrange items rs
    ∃ edited, decorate h lim a.body a.flags = some edited ∧
      let u := Normal.width a.starts a.body
      let off := Normal.offset cache a.starts edited
      let dst := Normal.emit idx crc cache a.starts edited
      write h lim idx crc cache items rs = some dst ∧
      0 < off ∧ off ≤ 8 ∧
      Layered.parse idx crc cache u off dst = some (a.starts,edited) ∧
      (∀ direction, Layered.load h direction lim idx crc cache u off dst = some ys) ∧
      Prefixes.convert h lim dst = some (ys,Normal.encode true true true items rs) := by
  have g := (Normal.successful ok).1
  have f := Normal.fits (Normal.available g) (Normal.outputLegal (cache:=cache) g fit)
  obtain ⟨edited,e,lo,hi,parsed,loaded,converted⟩ :=
    offsets (crc:=crc) f rfl (Normal.preserved ok) (arrange items rs).flags mode
  rw [Normal.repeatBytes _ _ _ ok] at converted
  dsimp only
  rw [← canonical] at e parsed loaded converted lo hi
  refine ⟨edited,e,?_,lo,hi,parsed,loaded,converted⟩
  simp only [write,e,Option.bind_eq_bind,Option.bind]
  rfl

theorem production (ok : Normal.read h lim items rs = some ys)
    (e : decorate h lim (arrange items rs).body (arrange items rs).flags = some edited)
    (hi : i < (Import.load (items.map Normal.key) rs).2.length) :
    let q := Import.load (items.map Normal.key) rs
    let slot := Reindex.slot (order q.2 q.1).zipIdx i
    (edited[slot]?.map fun a => a.2.2.isEmpty) = some false ↔
      Weight.caps q.2 (Weight.initial q.2) i <
      1 + Weight.total (Weight.final q.2 (Weight.caps q.2 (Weight.initial q.2))) (Visit.edges q.2 i) := by
  have g := (Normal.successful ok).1
  let q := Import.load (items.map Normal.key) rs
  let slot := Reindex.slot (order q.2 q.1).zipIdx i
  have atFlag := importedSlot g hi
  have bounded : slot < (arrange items rs).body.length := by
    obtain ⟨a,_⟩ := List.getElem?_eq_some_iff.mp atFlag
    rw [schedule,flags] at a
    rw [schedule]
    exact a
  have read := Normal.preserved ok
  rw [← canonical] at read
  obtain ⟨ws,p,r⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨xs,b,_⟩ := Layered.rootInfo r
  have enough : slot < xs.length := by
    rw [Layered.size b,(Normal.projectAt p).1]
    exact bounded
  obtain ⟨table,loaded,_,markedAt⟩ := marked p b
    (List.getElem?_eq_getElem bounded) (List.getElem?_eq_getElem enough) (arrange items rs).flags
  rw [e] at loaded
  cases loaded
  have imp := (imported g).1
  have yes : selected (arrange items rs).flags slot = Weight.labels q.2 i := by
    exact congrArg (fun x : Option Bool => x.getD false) atFlag
  rw [yes, Weight.zeroIff imp.valid hi] at markedAt
  exact markedAt

-- Root flags are initialized to false. C++ only assigns true inside a
-- branch guarded by that same flag. Rust clears bit 2 at construction.
def rootPass (starts : List Nat) :=
  starts.foldl (fun (flags : Nat → Bool) i =>
    if flags i then (fun j => if j = i then true else flags j) else flags) (fun _ => false)

theorem rootDisabled (starts : List Nat) : rootPass starts = fun _ => false := by
  induction starts with
  | nil => rfl
  | cons i tail ih => exact ih

def cppMark (starts : List Nat) (internalHash topHash : Bool) (weight j : Nat) :=
  (internalHash && weight == 0) || (topHash && rootPass starts j)

def rustMark (starts : List Nat) (mode : Nat) (weight j : Nat) :=
  let clean := mode &&& 27
  (clean.testBit 3 && weight == 0) || (clean.testBit 2 && starts.contains j)

theorem policies (starts : List Nat) (mode : Fin 32) (weight j : Nat) :
    cppMark starts (mode.val.testBit 3) (mode.val.testBit 2) weight j =
      (mode.val.testBit 3 && weight == 0) ∧
    rustMark starts mode.val weight j = (mode.val.testBit 3 && weight == 0) := by
  have bits : ∀ m : Fin 32, (m.val &&& 27).testBit 3 = m.val.testBit 3 ∧
      (m.val &&& 27).testBit 2 = false := by decide
  simp [cppMark,rootDisabled,rustMark,(bits mode).1,(bits mode).2]

theorem policySlot (ok : Normal.read h lim items rs = some ys)
    (e : decorate h lim (arrange items rs).body (arrange items rs).flags = some edited)
    (hi : i < (Import.load (items.map Normal.key) rs).2.length)
    (mode : Fin 32) (on : mode.val.testBit 3 = true) :
    let q := Import.load (items.map Normal.key) rs
    let slot := Reindex.slot (order q.2 q.1).zipIdx i
    let weight := (Weight.stages q.2).2.2 i
    let has := (edited[slot]?.map fun a => a.2.2.isEmpty) = some false
    (has ↔ cppMark q.1 true (mode.val.testBit 2) weight i = true) ∧
    (has ↔ rustMark q.1 mode.val weight i = true) := by
  let q := Import.load (items.map Normal.key) rs
  have imp := (imported (Normal.successful ok).1).1
  have rules := policies q.1 mode ((Weight.stages q.2).2.2 i) i
  rw [on] at rules
  have markedAt := production ok e hi
  dsimp only at markedAt
  rw [← Weight.zeroIff imp.valid hi] at markedAt
  dsimp only
  rw [rules.1,rules.2,Weight.stagesEq]
  exact ⟨markedAt,markedAt⟩
#print axioms rootDisabled
#print axioms policies
#print axioms policySlot
#print axioms schedule
#print axioms canonical
#print axioms flags
#print axioms imported
#print axioms tracked
#print axioms importedSlot
#print axioms volume
#print axioms marked
#print axioms offsets
#print axioms internal
#print axioms production
end Cells.Weighed

namespace Cells.Census
open Import Classes
open Cells.Union (Child)
open Layered (Item)
variable {cs : List Record} {d : Names} {i j n : Nat}
  {items : List Item} {rs : List Nat} {xs ys : List Child}
  {h : Roots.Hash} {lim w z : Nat} {idx crc cache : Bool}
  {observed : List (List Nat)}

-- The witnesses are opaque per-cell names. There is no ordering requirement.
def Inventory (n : Nat) (d : Names) (seen : List (List Nat)) :=
  seen.Nodup ∧ ∀ a, a ∈ seen ↔ ∃ i < n, d i = a

def unique (n : Nat) (d : Names) :=
  (List.range n).filter (fun i => rep d n i == i)

theorem member : i ∈ unique n d ↔ i < n ∧ rep d n i = i := by simp [unique]

theorem inventory (n : Nat) (d : Names) :
    Inventory n d ((unique n d).map d) := by
  constructor
  · have nodup : (unique n d).Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nodup
    intro i j a b ne same
    have e := sameName (n:=n) d same
    rw [(member.mp a).2,(member.mp b).2] at e
    exact ne e
  intro a
  rw [List.mem_map]
  constructor
  · rintro ⟨i,hi,t⟩
    exact ⟨i,(member.mp hi).1,t⟩
  rintro ⟨i,hi,rfl⟩
  obtain ⟨_,b,e⟩ := greatest d hi
  exact ⟨_,member.mpr ⟨b,sameName d e⟩,e⟩

theorem size (obs : Inventory n d observed) : observed.length = (unique n d).length := by
  have witness := inventory n d
  have f : observed ⊆ (unique n d).map d := fun a t => (witness.2 a).mpr ((obs.2 a).mp t)
  have b : (unique n d).map d ⊆ observed := fun a t => (obs.2 a).mpr ((witness.2 a).mp t)
  simpa using Nat.le_antisymm (obs.1.length_le_of_subset f) (witness.1.length_le_of_subset b)

theorem keptByName (valid : Depth.Valid cs) (stable : Stable cs d)
    (a : i ∈ unique cs.length d) : i ∈ kept cs := by
  obtain ⟨hi,e⟩ := member.mp a
  obtain ⟨le,hk,idp,_⟩ := representative valid hi
  have eq := stable _ hk _ hi (terms valid hk hi idp)
  have back := (greatest d hk).1
  rw [sameName d eq,e] at back
  exact retainedIff.mpr ⟨hi,Nat.le_antisymm back le⟩

theorem subset (valid : Depth.Valid cs) (stable : Stable cs d) :
    (unique cs.length d).Sublist (kept cs) := by
  let p := fun i => rep d cs.length i == i
  let q := fun i => keys cs i == i
  have le : ∀ i ∈ List.range cs.length, p i = true → q i = true := by
    intro i hi hp
    exact beq_iff_eq.mpr (retainedIff.mp (keptByName valid stable
      (member.mpr ⟨List.mem_range.mp hi,beq_iff_eq.mp hp⟩))).2
  have aux (l : List Nat) (h : ∀ i ∈ l, p i = true → q i = true) :
      (l.filter p).Sublist (l.filter q) := by
    induction l with
    | nil => exact List.Sublist.refl _
    | cons i l ih =>
      have next := ih (fun j a => h j (by simp [a]))
      by_cases hit : p i = true
      · simpa only [List.filter_cons,hit,h i (by simp) hit,ite_true] using next.cons_cons i
      · cases flag : q i
        · simpa only [List.filter_cons,hit,flag,Bool.false_eq_true,↓reduceIte] using next
        · simpa only [List.filter_cons,hit,flag,Bool.false_eq_true,↓reduceIte] using next.cons i
  exact aux _ le

theorem countIff (valid : Depth.Valid cs) (stable : Stable cs d)
    (obs : Inventory cs.length d observed) :
    observed.length = (compact cs).length ↔ guardRows cs (rep d cs.length) = true := by
  rw [size obs,compact,List.length_map]
  constructor
  · intro count
    have equal := (subset valid stable).eq_of_length count
    apply (checkIff valid stable).mpr
    intro i hi j hj same
    have fixed (k : Nat) (hk : k < cs.length) : rep d cs.length k = keys cs k := by
      have mem := retained valid hk
      rw [← equal] at mem
      obtain ⟨_,b,idp,_⟩ := representative valid hk
      have named := stable _ b _ hk (terms valid b hk idp)
      exact (sameName d named).symm.trans (member.mp mem).2
    exact terms valid hi hj ((fixed i hi).symm.trans ((sameName d same).trans (fixed j hj)))
  intro ok
  have equal : unique cs.length d = kept cs :=
    List.filter_congr fun i hi => by rw [exactRep valid stable ok (List.mem_range.mp hi)]
  rw [equal]

theorem agreesIff (valid : Depth.Valid cs) (stable : Stable cs d)
    (obs : Inventory cs.length d observed) :
    observed.length = (compact cs).length ↔
      ∀ i < cs.length, ∀ j < cs.length, d i = d j ↔ keys cs i = keys cs j := by
  rw [countIff valid stable obs,checkIff valid stable]
  constructor
  · intro exactNames i a j b
    exact ⟨fun e => converse valid a b (exactNames i a j b e),
           fun e => stable i a j b (terms valid a b e)⟩
  · intro same i a j b equal
    exact terms valid a b ((same i a j b).mp equal)

theorem slots (valid : Depth.Valid cs) (stable : Stable cs d)
    (obs : Inventory cs.length d observed) :
    observed.length = (compact cs).length ↔
      ∀ i < cs.length, ∀ j < cs.length,
        Reindex.slot (table cs) i = Reindex.slot (table cs) j ↔ d i = d j := by
  rw [agreesIff valid stable obs]
  have merge (i : Nat) (a : i < cs.length) (j : Nat) (b : j < cs.length) :=
    (mergedExactly valid a b).trans (exactKey valid a b).symm
  constructor
  · intro exactNames i a j b
    exact (merge i a j b).trans (exactNames i a j b).symm
  intro same i a j b
  exact (same i a j b).symm.trans (merge i a j b)

theorem tableIff (valid : Depth.Valid cs) (stable : Stable cs d)
    (obs : Inventory cs.length d observed) :
    observed.length = (compact cs).length ↔ Classes.pack cs (rep d cs.length) = prepare cs := by
  constructor
  · intro count
    have ok := (countIff valid stable obs).mp count
    exact Classes.agree (g:=keys cs) (fun i hi => exactRep valid stable ok hi)
  intro eq
  have e := congrArg (fun x => x.2.length) eq
  rw [size obs]
  simpa only [unique,Classes.pack,prepareEq,List.length_map] using e

-- Use the name table directly, without a structural fallback.
def directPlan (items : List Item) (rs : List Nat) (d : Names) :=
  let (starts,cs) := post (items.map Normal.key) rs
  let (t,ds) := Classes.pack cs (rep d cs.length)
  Weighed.plan ds (starts.map (Reindex.slot t))

def directWrite (hash : Roots.Hash) (limit : Nat) (index check bits : Bool)
    (items : List Item) (rs : List Nat) (d : Names) := do
  let a := directPlan items rs d
  let edited ← Weighed.decorate hash limit a.body a.flags
  return Normal.emit index check bits a.starts edited

def Ready (items : List Item) (rs : List Nat) (xs : List Child)
    (label : Child → List Nat) (observed : List (List Nat)) :=
  let cs := items.map Normal.key
  Inventory (post cs rs).2.length (names cs rs xs label) observed ∧
    observed.length = (Import.load cs rs).2.length

variable {label : Child → List Nat}

theorem exactPlan (g : Forest.Good (items.map Normal.key) rs)
    (q : Normal.Evaluated h lim (items.map Normal.key) xs)
    (ready : Ready items rs xs label observed) :
    directPlan items rs (names (items.map Normal.key) rs xs label) = Weighed.arrange items rs := by
  have e := (tableIff (Forest.initial g).dst (named g q label) ready.1).mp ready.2
  simp only [directPlan,Weighed.arrange,e]

theorem replay (fit : Layered.fits w z rs items) (ok : Normal.read h lim items rs = some ys)
    (q : Normal.Evaluated h lim (items.map Normal.key) xs)
    (ready : Ready items rs xs label observed)
    (mode : cache = true → idx = true) :
    let names' := names (items.map Normal.key) rs xs label
    ∃ dst, directWrite h lim idx crc cache items rs names' = some dst ∧
      Weighed.write h lim idx crc cache items rs = some dst ∧
      Prefixes.convert h lim dst = some (ys,Normal.encode true true true items rs) := by
  obtain ⟨_,_,wr,_,_,_,_,c⟩ := Weighed.internal (crc:=crc) fit ok mode
  refine ⟨_,?_,wr,c⟩
  unfold directWrite
  rw [exactPlan (Normal.successful ok).1 q ready]
  exact wr

-- A trace may stop at repeat hits. It need only provide distinct names
-- occurring somewhere in the reachable table, not a coverage certificate.
def witness (n : Nat) (d : Names) (seen : List (List Nat)) :=
  decide seen.Nodup && seen.all (fun x => (List.range n).any fun i => d i == x)

theorem witnessIff :
    witness n d observed = true ↔ observed.Nodup ∧
      observed ⊆ (unique n d).map d := by
  simp only [witness,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,
    List.mem_range,beq_iff_eq]
  exact and_congr_right fun _ =>
    ⟨fun h a m => ((inventory n d).2 a).mpr (h a m),
     fun h a m => ((inventory n d).2 a).mp (h m)⟩

theorem enough (valid : Depth.Valid cs) (stable : Stable cs d)
    (seen : witness cs.length d observed = true) :
    (compact cs).length ≤ observed.length ↔
      Inventory cs.length d observed ∧ Classes.pack cs (rep d cs.length) = prepare cs := by
  obtain ⟨nodup,inc⟩ := witnessIff.mp seen
  have bound := (subset valid stable).length_le
  have cnt : (compact cs).length = (kept cs).length := by simp only [compact,List.length_map]
  constructor
  · intro big
    have cover : Inventory cs.length d observed := by
      refine ⟨nodup,fun a => ⟨fun ha => ((inventory _ _).2 a).mp (inc ha),?_⟩⟩
      intro occ
      apply Classical.byContradiction
      intro missing
      have distinct : (a::observed).Nodup := List.nodup_cons.mpr ⟨missing,nodup⟩
      have sub : (a::observed) ⊆ (unique cs.length d).map d := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|t
        · exact ((inventory _ _).2 _).mpr occ
        · exact inc t
      have impossible := distinct.length_le_of_subset sub
      rw [List.length_cons,List.length_map] at impossible
      omega
    exact ⟨cover,(tableIff valid stable cover).mp (by have := size cover; omega)⟩
  rintro ⟨cover,e⟩
  exact Nat.le_of_eq ((tableIff valid stable cover).mpr e).symm

def certify (items : List Item) (rs : List Nat) (xs : List Child)
    (label : Child → List Nat) (seen : List (List Nat)) :=
  let cs := items.map Normal.key
  let postRows := (post cs rs).2
  witness postRows.length (names cs rs xs label) seen &&
    decide ((prepare postRows).2.length ≤ seen.length)

theorem checked (g : Forest.Good (items.map Normal.key) rs)
    (q : Normal.Evaluated h lim (items.map Normal.key) xs) :
    certify items rs xs label observed = true ↔ Ready items rs xs label observed := by
  have valid := (Forest.initial g).dst
  have stable := named g q label
  simp only [certify,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨seen,le⟩
    obtain ⟨full,eq⟩ := (enough valid stable seen).mp le
    exact ⟨full,(tableIff valid stable full).mpr eq⟩
  intro ok
  refine ⟨witnessIff.mpr ⟨ok.1.1,?_⟩,Nat.le_of_eq ok.2.symm⟩
  intro a ha
  exact ((inventory _ _).2 a).mpr ((ok.1.2 a).mp ha)

theorem positions (valid : Depth.Valid cs) (stable : Stable cs d)
    (seen : witness cs.length d observed = true)
    (le : (compact cs).length ≤ observed.length)
    (indices : List Nat) (bound : ∀ k ∈ indices, k < cs.length)
    (hi : i < cs.length) :
    (indices.map (Reindex.slot (table cs))).count (Reindex.slot (table cs) i) =
      (indices.map d).count (d i) := by
  obtain ⟨full,e⟩ := (enough valid stable seen).mp le
  have equal := (slots valid stable full).mp ((tableIff valid stable full).mpr e)
  induction indices with
  | nil => rfl
  | cons j js ih =>
    have tail := ih (fun k hk => bound k (by simp [hk]))
    have same := equal j (bound j (by simp)) i hi
    simp only [List.map_cons,List.count_cons,tail,beq_iff_eq,same]

theorem readback (fit : Layered.fits w z rs items) (ok : Normal.read h lim items rs = some ys)
    (p : items.mapM Layered.project = some ws) (b : Layered.build h false lim 0 ws = some xs)
    (accept : certify items rs xs label observed = true)
    (mode : cache = true → idx = true) :
    let pass := names (items.map Normal.key) rs xs label
    ∃ dst, directWrite h lim idx crc cache items rs pass = some dst ∧
      Weighed.write h lim idx crc cache items rs = some dst ∧
      Prefixes.convert h lim dst = some (ys,Normal.encode true true true items rs) := by
  have q := (Normal.keyed p b).2
  exact replay fit ok q ((checked (Normal.successful ok).1 q).mp accept) mode
#print axioms member
#print axioms inventory
#print axioms size
#print axioms keptByName
#print axioms subset
#print axioms countIff
#print axioms agreesIff
#print axioms slots
#print axioms tableIff
#print axioms exactPlan
#print axioms replay
#print axioms witnessIff
#print axioms enough
#print axioms checked
#print axioms positions
#print axioms readback
end Cells.Census

namespace Cells.Physical
open Classes Import
variable {cs : List Record} {d : Names} {i j : Nat} {seen : List (List Nat)}

-- Import appends at the right, while Lean numbers the postorder table backwards.
def slot (cs : List Record) (i : Nat) :=
  (compact cs).length - 1 - Reindex.slot (table cs) i

def check (cs : List Record) (d : Names) (seen : List (List Nat)) :=
  decide (seen = ((Census.unique cs.length d).map d).reverse) &&
  decide (seen.length = (prepare cs).2.length)

theorem reverseDistinct {l : List (List Nat)} (a : l.Nodup) : l.reverse.Nodup := by
  apply List.pairwise_reverse.mpr
  exact List.Pairwise.imp (fun e => Ne.symm e) a

theorem covered (ok : check cs d seen = true) :
    Census.Inventory cs.length d seen ∧ seen.length = (compact cs).length := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,prepareEq] at ok
  refine ⟨?_,of_decide_eq_true ok.2⟩
  rw [ok.1]
  have full := Census.inventory cs.length d
  exact ⟨reverseDistinct full.1,fun x => List.mem_reverse.trans (full.2 x)⟩

theorem ordered (v : Depth.Valid cs) (s : Stable cs d) :
    check cs d seen = true ↔ seen.Nodup ∧ seen = ((kept cs).map d).reverse := by
  constructor
  · intro ok
    obtain ⟨full,count⟩ := covered ok
    rw [Census.size full,compact,List.length_map] at count
    have same := (Census.subset v s).eq_of_length count
    refine ⟨full.1,?_⟩
    rw [← same]
    simp only [check,Bool.and_eq_true] at ok; exact of_decide_eq_true ok.1
  rintro ⟨nd,eq⟩
  have support : Census.witness cs.length d seen = true := by
    apply Census.witnessIff.mpr
    refine ⟨nd,?_⟩
    intro a ha
    rw [eq,List.mem_reverse] at ha
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
    exact ((Census.inventory _ _).2 _).mpr ⟨k,(retainedIff.mp hk).1,rfl⟩
  have count : seen.length = (compact cs).length := by
    simp only [eq,List.length_reverse,List.length_map,compact]
  have full := ((Census.enough v s support).mp (Nat.le_of_eq count.symm)).1
  rw [Census.size full,compact,List.length_map] at count
  have same := (Census.subset v s).eq_of_length count
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,same,prepareEq,eq,compact,List.length_reverse,List.length_map,and_self]

theorem position (v : Depth.Valid cs) (s : Stable cs d)
    (ok : check cs d seen = true) (hi : i < cs.length) :
    slot cs i < seen.length ∧ seen[slot cs i]? = some (d i) ∧
    seen.idxOf (d i) = slot cs i := by
  obtain ⟨nd,orderedNames⟩ := (ordered v s).mp ok
  have t := (entry hi).2
  have p := List.idxOf_lt_length_of_mem (retained v hi)
  obtain ⟨_,k,idp,_⟩ := representative v hi
  have same := s _ k _ hi (terms v k hi idp)
  have a : seen[slot cs i]? = some (d i) := by
    rw [orderedNames,slot,t,index,compact,List.length_map,List.getElem?_reverse]
    · rw [List.length_map,show (kept cs).length-1-((kept cs).length-1-(kept cs).idxOf (keys cs i))
        = (kept cs).idxOf (keys cs i) by omega]
      rw [List.getElem?_map,List.getElem?_eq_getElem p]
      simp only [List.getElem_idxOf,Option.map_some,same]
    · rw [List.length_map]; omega
  obtain ⟨b,e⟩ := List.getElem?_eq_some_iff.mp a
  exact ⟨b,a,by rw [← e]; exact nd.idxOf_getElem _ _⟩

theorem faithful (v : Depth.Valid cs) (s : Stable cs d)
    (ok : check cs d seen = true) (hi : i < cs.length) (hj : j < cs.length) :
    slot cs i = slot cs j ↔ d i = d j := by
  have a := position v s ok hi
  have b := position v s ok hj
  constructor
  · intro eq
    exact Option.some.inj (a.2.1.symm.trans ((congrArg (fun n => seen[n]?) eq).trans b.2.1))
  intro eq
  rw [← a.2.2,← b.2.2,eq]

theorem sequence (v : Depth.Valid cs) (s : Stable cs d)
    (ok : check cs d seen = true) (refs : List Nat) (bound : ∀ i ∈ refs, i < cs.length) :
    (refs.map d).map (fun name => seen.idxOf name) = refs.map (slot cs) ∧
    (refs.map (slot cs)).map (fun k => seen[k]?) = (refs.map d).map some := by
  simp only [List.map_map,Function.comp_def]
  exact ⟨List.map_congr_left fun _ a => (position v s ok (bound _ a)).2.2,
         List.map_congr_left fun _ a => (position v s ok (bound _ a)).2.1⟩

theorem outgoing (v : Depth.Valid cs) (s : Stable cs d)
    (ok : check cs d seen = true) (hi : i < cs.length) :
    (compact cs).reverse[slot cs i]? = some (Reindex.move (table cs) (Visit.cell cs i)) ∧
    ((Visit.edges cs i).map d).map (fun name => seen.idxOf name) = (Visit.edges cs i).map (slot cs) := by
  have e := stored v hi
  obtain ⟨b,_⟩ := List.getElem?_eq_some_iff.mp e
  refine ⟨?_,(sequence v s ok _ (fun _ a => (Visit.forward v hi a).2)).1⟩
  rw [List.getElem?_reverse,slot]
  · rw [show (compact cs).length-1-((compact cs).length-1-Reindex.slot (table cs) i)
      = Reindex.slot (table cs) i by omega]
    exact e
  · unfold slot; omega

theorem rootSlots (v : Depth.Valid cs) (s : Stable cs d)
    (ok : check cs d seen = true) (rs : List Nat) (starts : Visit.starts cs rs) :
    (rs.map d).map (fun name => seen.idxOf name) = rs.map (slot cs) ∧
    (rs.map (slot cs)).map (fun k => seen[k]?) = (rs.map d).map some :=
  sequence v s ok rs starts

theorem readback {items : List Layered.Item} {rs : List Nat} {w z lim : Nat}
    {h : Roots.Hash} {idx crc cache : Bool} {ys xs : List Union.Child} {label : Union.Child → List Nat}
    (fit : Layered.fits w z rs items) (ok : Normal.read h lim items rs = some ys)
    (p : items.mapM Layered.project = some ws) (b : Layered.build h false lim 0 ws = some xs)
    (e : check (post (items.map Normal.key) rs).2 (names (items.map Normal.key) rs xs label) seen = true)
    (mode : cache = true → idx = true) :
    ∃ dst, Census.directWrite h lim idx crc cache items rs (names (items.map Normal.key) rs xs label) = some dst ∧
      Weighed.write h lim idx crc cache items rs = some dst ∧
      Prefixes.convert h lim dst = some (ys,Normal.encode true true true items rs) := by
  refine Census.readback (observed:=seen) fit ok p b ?_ mode
  exact (Census.checked (Normal.successful ok).1 (Normal.keyed p b).2).mpr (covered e)
#print axioms reverseDistinct
#print axioms covered
#print axioms ordered
#print axioms position
#print axioms faithful
#print axioms sequence
#print axioms outgoing
#print axioms rootSlots
#print axioms readback
end Cells.Physical

namespace Cells.Replay
open Import Classes

structure Graph where
  names : List (List Nat)
  refs : Nat → List Nat
  seed : Nat → Nat

def graph (cs : List Record) (seen : List (List Nat)) : Graph :=
  let body := (prepare cs).2
  let rev := body.reverse
  let flip := fun k => body.length - 1 - k
  let weight := (Weight.stages body).1
  ⟨seen, fun k => (Visit.edges rev k).map flip, fun k => weight (flip k)⟩

variable {cs : List Record} {d : Names} {seen : List (List Nat)}
theorem link (v : Depth.Valid cs) (s : Stable cs d)
    (ok : Physical.check cs d seen = true) {i : Nat} (hi : i < cs.length) :
    (graph cs seen).refs (Physical.slot cs i) =
      ((Visit.edges cs i).map d).map (fun name => seen.idxOf name) := by
  obtain ⟨a,b⟩ := Physical.outgoing v s ok hi
  rw [b]
  simp only [graph,prepareEq,Visit.edges,Visit.cell,a,Option.getD_some,Reindex.move,
    List.map_map,Function.comp_def]
  rfl

inductive Event where
  | hit (k : Nat) (name : List Nat)
  | miss (name : List Nat)
  | insert (k : Nat) (name : List Nat) (weight : Nat) (refs : List Nat)
  | root (k : Nat)
  deriving DecidableEq

def name (g : Graph) (k : Nat) := g.names[k]?.getD []
def appendRow (g : Graph) (k : Nat) := Event.insert k (name g k) (g.seed k) (g.refs k)
def mark (top : Bool) (k : Nat) := if top then [Event.root k] else []

-- A hit is a successful lookup in the prefix already inserted. On a miss
-- all children must complete before the new row can occupy its slot.
inductive Walk (g : Graph) : Bool → List Nat → Nat → Nat → List Event → Prop where
  | empty : Walk g t [] a a []
  | hit : k < g.names.length → name g k ∈ g.names.take a → Walk g t ks a b ys →
      Walk g t (k::ks) a b (Event.hit k (name g k) :: (mark t k ++ ys))
  | miss : k < g.names.length → name g k ∉ g.names.take a →
      Walk g false (g.refs k) a k xs → Walk g t ks (k+1) b ys →
      Walk g t (k::ks) a b
        (Event.miss (name g k) :: (xs ++ [appendRow g k] ++ mark t k ++ ys))

variable {g : Graph} {a b k fuel : Nat} {t : Bool} {ks : List Nat} {es : List Event}

theorem lookup (nd : g.names.Nodup) (h : k < g.names.length) :
    name g k ∈ g.names.take a ↔ k < a := by
  rw [List.mem_iff_getElem?,name,List.getElem?_eq_getElem h,Option.getD_some]
  constructor
  · rintro ⟨i,e⟩
    rw [List.getElem?_take] at e
    split at e
    · obtain ⟨p,q⟩ := List.getElem?_eq_some_iff.mp e
      have eq := congrArg (fun x => g.names.idxOf x) q
      simp only [nd.idxOf_getElem] at eq
      omega
    · contradiction
  · intro lt
    exact ⟨k,by rw [List.getElem?_take,ite_eq_left lt,List.getElem?_eq_getElem h]⟩

def run (g : Graph) : Nat → Bool → List Nat → Nat → Option (Nat × List Event)
  | 0, _, _, _ => none
  | _+1, _, [], a => some (a,[])
  | f+1, t, k::ks, a => do
    if k ≥ g.names.length then none else
    if k < a then
      let (b,ys) ← run g f t ks a
      return (b,Event.hit k (name g k) :: (mark t k ++ ys))
    else
      let (j,xs) ← run g f false (g.refs k) a
      if j != k then none else
      let (b,ys) ← run g f t ks (k+1)
      return (b,Event.miss (name g k) :: (xs ++ [appendRow g k] ++ mark t k ++ ys))

theorem sound (nd : g.names.Nodup) (ok : run g fuel t ks a = some (b,es)) :
    Walk g t ks a b es := by
  induction fuel generalizing ks a b t es with
  | zero => simp [run] at ok
  | succ f ih =>
    cases ks with
    | nil =>
      simp only [run,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact .empty
    | cons k ks =>
      rw [run] at ok
      split at ok
      · contradiction
      next h =>
        have bound := Nat.lt_of_not_ge h
        split at ok
        next lt =>
          cases e : run g f t ks a with
          | none => simp [e] at ok
          | some pair =>
            obtain ⟨j,ys⟩ := pair
            simp [e] at ok
            obtain ⟨rfl,rfl⟩ := ok
            exact .hit bound ((lookup nd bound).mpr lt) (ih e)
        next ge =>
          cases e : run g f false (g.refs k) a with
          | none => simp [e] at ok
          | some pair =>
            obtain ⟨j,xs⟩ := pair
            by_cases eq : j = k
            · subst j
              cases p : run g f t ks (k+1) with
              | none => simp [e,p] at ok
              | some pair =>
                obtain ⟨l,ys⟩ := pair
                simp [e,p] at ok
                obtain ⟨rfl,rfl⟩ := ok
                simpa using Walk.miss bound (mt (lookup nd bound).mp ge) (ih e) (ih p)
            · simp [e,eq] at ok

theorem sufficient (nd : g.names.Nodup) (w : Walk g t ks a b es)
    (long : es.length < fuel) : run g fuel t ks a = some (b,es) := by
  induction w generalizing fuel with
  | empty =>
    cases fuel with
    | zero => omega
    | succ => rfl
  | hit bound mem _ ih =>
    simp only [List.length_cons,List.length_append] at long
    cases fuel with
    | zero => omega
    | succ j =>
      simp [run,Nat.not_le_of_lt bound,(lookup nd bound).mp mem,ih (fuel:=j) (by omega)]
  | miss bound absent _ _ l r =>
    simp only [List.length_cons,List.length_append] at long
    cases fuel with
    | zero => omega
    | succ j =>
      simp [run,Nat.not_le_of_lt bound,mt (lookup nd bound).mpr absent,
        l (fuel:=j) (by omega),r (fuel:=j) (by omega)]

theorem complete (nd : g.names.Nodup) (w : Walk g t ks a b es) :
    ∃ n, ∀ f ≥ n, run g f t ks a = some (b,es) := by
  exact ⟨es.length+1,fun _ h => sufficient nd w h⟩

theorem unique (nd : g.names.Nodup) (w : Walk g t ks a b es)
    {c : Nat} {ys : List Event} (other : Walk g t ks a c ys) : b = c ∧ es = ys := by
  obtain ⟨n,l⟩ := complete nd w
  obtain ⟨m,r⟩ := complete nd other
  exact Prod.mk.inj (Option.some.inj ((l (max n m) (by omega)).symm.trans (r _ (by omega))))

def added : Event → Option Nat
  | .insert j .. => some j
  | _ => none
def finished : Event → Option Nat
  | .root j => some j
  | _ => none

theorem inserted (w : Walk g t ks a b es) :
    a ≤ b ∧ es.filterMap added = List.range' a (b-a) := by
  induction w with
  | empty => simp
  | hit _ _ _ ih =>
    exact ⟨ih.1,by cases ‹Bool› <;> simp [List.filterMap_cons,mark,added,ih.2]⟩
  | @miss k a xs t ks b ys _ _ _ _ l r =>
    have p := l.1
    have q := r.1
    refine ⟨by omega,?_⟩
    have join : List.range' a (k-a) ++ [k] ++ List.range' (k+1) (b-(k+1)) =
        List.range' a (b-a) := by
      have h := List.range'_append_1 (s:=a) (m:=k-a+1) (n:=b-(k+1))
      rw [List.range'_1_concat,show a+(k-a+1) = k+1 by omega,
        show a+(k-a) = k by omega,show k-a+1+(b-(k+1)) = b-a by omega] at h
      exact h
    cases t <;> simpa [List.filterMap_cons,List.filterMap_append,mark,appendRow,added,l.2,r.2] using join

theorem roots (w : Walk g t ks a b es) :
    es.filterMap finished = if t then ks else [] := by
  induction w with
  | empty => simp
  | hit _ _ _ ih =>
    cases ‹Bool› <;> simp [List.filterMap_cons,finished,mark,ih]
  | miss _ _ _ _ l r =>
    cases ‹Bool› <;> simp [List.filterMap_cons,List.filterMap_append,finished,mark,appendRow,l,r]

def accept (g : Graph) (rs : List Nat) (xs : List Event) :=
  decide (run g (xs.length+1) true rs 0 = some (g.names.length,xs))

theorem exactTrace (nd : g.names.Nodup) :
    accept g ks es = true ↔ Walk g true ks 0 g.names.length es := by
  rw [accept,decide_eq_true_eq]
  exact ⟨sound nd,fun w => sufficient nd w (by omega)⟩

theorem certificate (v : Depth.Valid cs) (s : Stable cs d)
    (ok : Physical.check cs d seen = true) {rs : List Nat} (hr : Visit.starts cs rs)
    (trace : accept (graph cs seen) (rs.map (Physical.slot cs)) es = true) :
    Walk (graph cs seen) true (rs.map (Physical.slot cs)) 0 seen.length es ∧
    es.filterMap added = List.range' 0 seen.length ∧
    (es.filterMap finished).map (fun k => seen[k]?) = (rs.map d).map some ∧
    (∀ i, i < cs.length → (graph cs seen).refs (Physical.slot cs i) =
      ((Visit.edges cs i).map d).map (fun x => seen.idxOf x)) := by
  have nd : (graph cs seen).names.Nodup := ((Physical.ordered v s).mp ok).1
  have w := (exactTrace nd).mp trace
  have r : es.filterMap finished = rs.map (Physical.slot cs) := roots w
  exact ⟨w,(inserted w).2,by rw [r]; exact (Physical.rootSlots v s ok rs hr).2,
    fun _ hi => link v s ok hi⟩

#print axioms link
#print axioms lookup
#print axioms sound
#print axioms complete
#print axioms unique
#print axioms inserted
#print axioms roots
#print axioms sufficient
#print axioms exactTrace
#print axioms certificate
end Cells.Replay

namespace Cells.Stages
open Replay

def hit : Event → Option Nat
  | .hit k _ => some k
  | _ => none

variable {g : Graph} {a b i : Nat} {t : Bool} {ks : List Nat} {es : List Event}

theorem balance (w : Walk g t ks a b es) (k : Nat) :
    (es.filterMap hit).count k + (es.filterMap added).count k =
    ks.count k + ((es.filterMap added).flatMap g.refs).count k := by
  induction w with
  | empty => simp
  | hit _ _ _ ih =>
    cases ‹Bool› <;> simp [List.filterMap_cons,hit,added,mark,List.count_cons] <;> omega
  | miss _ _ _ _ l r =>
    cases ‹Bool› <;>
      simp [List.filterMap_cons,List.filterMap_append,hit,added,mark,appendRow,List.count_cons] <;> omega

def uses (g : Graph) (ks : List Nat) := ks ++ (List.range g.names.length).flatMap g.refs

theorem cached (w : Walk g true ks 0 g.names.length es) (h : i < g.names.length) :
    i ∈ es.filterMap hit ↔ (uses g ks).count i > 1 := by
  have e := balance w i
  have ins : es.filterMap added = List.range g.names.length := by
    rw [List.range_eq_range']; exact (inserted w).2
  rw [ins,Early.one h] at e
  rw [← List.count_pos_iff,uses,List.count_append,← e]
  omega

inductive Phase where
  | cap (slot weight : Nat) (cache : Bool)
  | start (slot : Nat)
  | assign (idx slot weight : Nat)
  deriving DecidableEq

def flip (n i : Nat) := n-1-i
def order (ds : List Record) (rs : List Nat) :=
  (Visit.run ds rs (Weight.labels ds)).order

def suffix (ds : List Record) (rs : List Nat) (es : List Event) :=
  let rev := flip ds.length
  let (_,cap,final) := Weight.stages ds
  let xs := (Visit.run ds rs (fun j => final j == 0)).order
  let hits := es.filterMap hit
  (List.range ds.length).map (fun k => Phase.cap k (cap (rev k)) (hits.contains k)) ++
    rs.map (fun j => Phase.start (rev j)) ++
    xs.reverse.zipIdx.map (fun (p : Nat × Nat) => Phase.assign p.2 (rev p.1) (final p.1))

def alloc : Phase → Option Nat
  | .assign _ k _ => some k
  | _ => none
def start : Phase → Option Nat
  | .start k => some k
  | _ => none

def decode (ds : List Record) (ts : List Phase) :=
  ((ts.filterMap alloc).map (flip ds.length)).reverse

variable {ds : List Record} {rs : List Nat} {ts : List Phase}

private theorem erase {α β : Type} (xs : List α) :
    xs.filterMap (fun _ => (none : Option β)) = [] := by simp
private theorem retain {α β : Type} (xs : List α) (f : α → β) :
    xs.filterMap (fun x => some (f x)) = xs.map f := by
  exact congrFun (List.filterMap_eq_map (f:=f)) xs

theorem assignments (eq : ts = suffix ds rs es) :
    ts.filterMap alloc = (order ds rs).reverse.map (flip ds.length) := by
  subst ts
  simp only [suffix,Weight.stagesEq,List.filterMap_append,
    List.filterMap_map,Function.comp_def,alloc,erase,List.nil_append]
  change List.filterMap (fun x : Nat × Nat => some (flip ds.length x.1))
    (order ds rs).reverse.zipIdx = _
  rw [retain _ (fun x : Nat × Nat => flip ds.length x.1)]
  simpa only [List.map_map,Function.comp_def] using
    congrArg (List.map (flip ds.length)) (List.zipIdx_map_fst 0 (order ds rs).reverse)

theorem begins (eq : ts = suffix ds rs es) :
    ts.filterMap start = rs.map (flip ds.length) := by
  subst ts
  simp only [suffix,List.filterMap_append,List.filterMap_map,Function.comp_def,
    start,erase,List.nil_append,List.append_nil]
  exact retain _ _

theorem recover (v : Depth.Valid ds) (r : Visit.starts ds rs) (eq : ts = suffix ds rs es) :
    decode ds ts = order ds rs := by
  rw [decode,assignments eq,List.map_map,List.map_reverse,List.reverse_reverse]
  have good := (Visit.rootPass v r (Weight.labels ds)).1
  conv => rhs; rw [← List.map_id (order ds rs)]
  apply List.map_congr_left
  intro j hj
  have lt := Visit.reachBound v r (good.live _ (good.finished _ hj))
  simp only [Function.comp_apply,id_eq,flip]
  omega

theorem verified (v : Depth.Valid ds) (p : Depth.Plain ds) (r : Visit.starts ds rs)
    (ne : rs ≠ []) (eq : ts = suffix ds rs es) :
    let xs := decode ds ts
    Reindex.verify ds (Visit.rewrite ds xs) rs (rs.map (Reindex.slot xs.zipIdx)) xs.zipIdx = true := by
  rw [recover v r eq]
  exact Visit.accepts v p r ne (Weight.labels ds)

def index : Phase → Option Nat
  | .assign j _ _ => some j
  | _ => none

theorem indices (eq : ts = suffix ds rs es) :
    ts.filterMap index = List.range (order ds rs).length := by
  subst ts
  simp only [suffix,Weight.stagesEq,List.filterMap_append,
    List.filterMap_map,Function.comp_def,index,erase,List.nil_append]
  change List.filterMap (fun x : Nat × Nat => some x.2)
    (order ds rs).reverse.zipIdx = _
  rw [retain _ Prod.snd,List.zipIdx_map_snd,List.length_reverse,List.range_eq_range']

theorem limits (w : Walk g true ks 0 g.names.length es) (n : g.names.length = ds.length)
    (eq : ts = suffix ds rs es) (bound : i < ds.length) :
    ts[i]? = some (.cap i (Weight.caps ds (Weight.initial ds) (flip ds.length i))
      (decide ((uses g ks).count i > 1))) := by
  have e : (es.filterMap hit).contains i = decide ((uses g ks).count i > 1) := by
    simp [cached w (show i < g.names.length by omega)]
  subst ts
  rw [suffix,Weight.stagesEq]
  simp only
  rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_left (by simp;omega),
    List.getElem?_map,List.getElem?_eq_getElem (by simp;omega),List.getElem_range,Option.map_some,e]

def accept (g : Graph) (ds : List Record) (rs : List Nat) (es : List Event) (ts : List Phase) :=
  Replay.accept g (rs.map (flip ds.length)) es && decide (ts = suffix ds rs es)

theorem combined (nd : g.names.Nodup) :
    accept g ds rs es ts = true ↔
    Walk g true (rs.map (flip ds.length)) 0 g.names.length es ∧ ts = suffix ds rs es := by
  rw [accept,Bool.and_eq_true,exactTrace nd,decide_eq_true_eq]

theorem joined (nd : g.names.Nodup) (n : g.names.length = ds.length)
    (v : Depth.Valid ds) (p : Depth.Plain ds) (r : Visit.starts ds rs) (ne : rs ≠ [])
    (ok : accept g ds rs es ts = true) :
    es.filterMap finished = ts.filterMap start ∧
    ts.filterMap index = List.range (decode ds ts).length ∧
    (∀ k, k < ds.length → ts[k]? = some (.cap k
      (Weight.caps ds (Weight.initial ds) (flip ds.length k))
      (decide ((uses g (rs.map (flip ds.length))).count k > 1)))) ∧
    Reindex.verify ds (Visit.rewrite ds (decode ds ts)) rs
      (rs.map (Reindex.slot (decode ds ts).zipIdx)) (decode ds ts).zipIdx = true := by
  obtain ⟨w,eq⟩ := (combined nd).mp ok
  exact ⟨by rw [begins eq]; exact roots w,by rw [recover v r eq]; exact indices eq,
    fun _ h => limits w n eq h,verified v p r ne eq⟩

theorem assignAt (eq : ts = suffix ds rs es) (h : i < (order ds rs).reverse.length) :
    let j := (order ds rs).reverse[i]
    ts[ds.length + rs.length + i]? =
      some (.assign i (flip ds.length j) (Weight.final ds (Weight.caps ds (Weight.initial ds)) j)) := by
  subst ts
  simp only [suffix,Weight.stagesEq]
  rw [List.getElem?_append_right (by simp),List.length_append,List.length_map,
      List.length_range,List.length_map,Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_zipIdx]
  change Option.map _ (Option.map _ ((order ds rs).reverse[i]?)) = _
  rw [List.getElem?_eq_getElem h,Option.map_some,Option.map_some,Nat.zero_add]

open Import
def check (cs : List Record) (seen : List (List Nat)) (rs : List Nat)
    (es : List Event) (ts : List Phase) :=
  let (slots,body) := prepare cs
  accept (graph cs seen) body (rs.map (Reindex.slot slots)) es ts

theorem pipeline {cs : List Record} {d : Classes.Names} {seen : List (List Nat)}
    (v : Depth.Valid cs) (p : Depth.Plain cs) (r : Visit.starts cs rs) (ne : rs ≠ [])
    (s : Classes.Stable cs d) (ok : Physical.check cs d seen = true)
    (trace : check cs seen rs es ts = true) :
    let ds := compact cs
    let old := rs.map (Reindex.slot (table cs))
    let xs := decode ds ts
    (ts.filterMap start).map (fun k => seen[k]?) = (rs.map d).map some ∧
    ts.filterMap index = List.range xs.length ∧
    Reindex.verify ds (Visit.rewrite ds xs) old (old.map (Reindex.slot xs.zipIdx)) xs.zipIdx = true := by
  have nd : (graph cs seen).names.Nodup := ((Physical.ordered v s).mp ok).1
  have q : Visit.starts (compact cs) (rs.map (Reindex.slot (table cs))) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact (List.getElem?_eq_some_iff.mp (stored v (r _ hj))).choose
  have tr : accept (graph cs seen) (compact cs) (rs.map (Reindex.slot (table cs))) es ts = true := trace
  have a := joined nd (Physical.covered ok).2 (valid v) (plain p) q (by simp [ne]) tr
  refine ⟨?_,a.2.1,a.2.2.2⟩
  rw [begins ((combined nd).mp tr).2]
  simpa only [List.map_map,Function.comp_def,flip,Physical.slot] using (Physical.rootSlots v s ok rs r).2
#print axioms balance
#print axioms cached
#print axioms assignments
#print axioms begins
#print axioms recover
#print axioms verified
#print axioms indices
#print axioms limits
#print axioms combined
#print axioms joined
#print axioms assignAt
#print axioms pipeline
end Cells.Stages

namespace Cells.Output
open Stages
open Layered (Item)
variable {cs : List Record} {rs : List Nat} {ts : List Phase} {es : List Replay.Event}
  {items : List Item} {ys : List Union.Child} {seen : List (List Nat)}
  {h : Roots.Hash} {lim w z : Nat} {idx crc cache : Bool}

-- Reconstruct the write plan from the recorded roots, assignments and weights.
def flagged : Phase → Option Bool
  | .assign _ _ weight => some (weight == 0)
  | _ => none

def fromTrace (ds : List Record) (log : List Phase) : Weighed.Plan :=
  let old := (log.filterMap start).map (flip ds.length)
  let ids := decode ds log
  ⟨old.map (Reindex.slot ids.zipIdx),(Visit.rewrite ds ids).map Normal.restore,
    (log.filterMap flagged).reverse⟩

private theorem erase {α β : Type} (xs : List α) :
    xs.filterMap (fun _ => (none : Option β)) = [] := by simp

theorem flags (eq : ts = suffix cs rs es) :
    (ts.filterMap flagged).reverse = (order cs rs).map (Weight.labels cs) := by
  subst ts
  simp only [suffix,Weight.stagesEq,List.filterMap_append,
    List.filterMap_map,Function.comp_def,flagged,erase,List.nil_append]
  change (List.filterMap (some ∘ (Weight.labels cs ∘ Prod.fst))
    (order cs rs).reverse.zipIdx).reverse = _
  rw [List.filterMap_eq_map,← List.map_map,List.zipIdx_map_fst,List.map_reverse,List.reverse_reverse]

theorem oldRoots (r : Visit.starts cs rs) (eq : ts = suffix cs rs es) :
    (ts.filterMap start).map (flip cs.length) = rs := by
  rw [begins eq,List.map_map]
  conv => rhs; rw [← List.map_id rs]
  apply List.map_congr_left
  intro j hj
  have b := r j hj
  simp only [Function.comp_apply,id_eq,Stages.flip]
  omega

theorem plan (g : Forest.Good cs rs) (eq : ts = suffix cs rs es) :
    fromTrace cs ts = Weighed.plan cs rs := by
  simp only [fromTrace,oldRoots g.starts eq,recover g.valid g.starts eq,flags eq,
    Weighed.plan,Weight.stagesEq]
  rfl

def captured (items : List Item) (rs : List Nat) (seen : List (List Nat))
    (es : List Replay.Event) (ts : List Phase) :=
  let q := Import.post (items.map Normal.key) rs
  Stages.check q.2 seen q.1 es ts

def restored (items : List Item) (rs : List Nat) (ts : List Phase) :=
  let q := Import.post (items.map Normal.key) rs
  fromTrace (Import.prepare q.2).2 ts

theorem suffixEq (tr : captured items rs seen es ts = true) :
    let q := Import.load (items.map Normal.key) rs
    ts = suffix q.2 q.1 es := by
  simp only [captured,Stages.check,Import.prepareEq,Stages.accept,
    Bool.and_eq_true] at tr
  exact of_decide_eq_true tr.2

theorem same (ok : Normal.read h lim items rs = some ys)
    (tr : captured items rs seen es ts = true) :
    restored items rs ts = Weighed.arrange items rs := by
  rw [Weighed.schedule]
  have good := (Weighed.imported (Normal.successful ok).1).1
  exact plan good (suffixEq tr)

def write (h : Roots.Hash) (lim : Nat) (idx crc cache : Bool) (items : List Item)
    (rs : List Nat) (ts : List Phase) := do
  let a := restored items rs ts
  let edited ← Weighed.decorate h lim a.body a.flags
  return Normal.emit idx crc cache a.starts edited

theorem equalBytes (ok : Normal.read h lim items rs = some ys)
    (tr : captured items rs seen es ts = true) :
    write h lim idx crc cache items rs ts = Weighed.write h lim idx crc cache items rs := by
  simp only [write,Weighed.write,same ok tr]

theorem row {j k : Nat} (atSlot : (ts.filterMap alloc)[j]? = some k) :
    let ids := decode cs ts
    let pos := ids.length - 1 - j
    let old := Stages.flip cs.length k
    (fromTrace cs ts).body[pos]? =
      some (Normal.restore (Reindex.move ids.zipIdx (Visit.cell cs old))) := by
  have b := (List.getElem?_eq_some_iff.mp atSlot).choose
  have e : (decode cs ts)[(decode cs ts).length - 1 - j]? = some (Stages.flip cs.length k) := by
    simp only [decode,List.length_reverse,List.length_map]
    rw [List.getElem?_reverse (by rw [List.length_map];omega),List.length_map,
      show (ts.filterMap alloc).length-1-((ts.filterMap alloc).length-1-j) = j by omega,
      List.getElem?_map,atSlot,Option.map_some]
  simp only [fromTrace,Visit.rewrite,List.getElem?_map,e,Option.map_some]

theorem flagAt {j : Nat} {bit : Bool} (eq : ts = suffix cs rs es)
    (atBit : (ts.filterMap flagged)[j]? = some bit) :
    (fromTrace cs ts).flags[(decode cs ts).length - 1 - j]? = some bit := by
  have lt := (List.getElem?_eq_some_iff.mp atBit).choose
  have sameLength : (ts.filterMap flagged).length = (decode cs ts).length := by
    have a := congrArg List.length (flags eq)
    simp only [List.length_reverse,List.length_map] at a
    simp only [decode,assignments eq,List.length_reverse,List.length_map,a]
  simp only [fromTrace]
  rw [List.getElem?_reverse (by omega),
    show (ts.filterMap flagged).length-1-((decode cs ts).length-1-j) = j by omega,atBit]

variable {edited : List Item} {bytes : List Nat}

theorem decorated {j k : Nat} {bit : Bool}
    (ok : Normal.read h lim items rs = some ys)
    (tr : captured items rs seen es ts = true)
    (e : Weighed.decorate h lim (restored items rs ts).body (restored items rs ts).flags = some edited)
    (atSlot : (ts.filterMap alloc)[j]? = some k)
    (atBit : (ts.filterMap flagged)[j]? = some bit) :
    let ds := (Import.load (items.map Normal.key) rs).2
    let ids := decode ds ts
    let pos := ids.length-1-j
    let entry := Normal.restore (Reindex.move ids.zipIdx (Visit.cell ds (Stages.flip ds.length k)))
    (edited[pos]?.map fun x => (x.1,x.2.1)) = some (entry.1,entry.2.1) ∧
    ((edited[pos]?.map fun x => x.2.2.isEmpty) = some false ↔ bit = true) := by
  let ds := (Import.load (items.map Normal.key) rs).2
  let pos := (decode ds ts).length-1-j
  let a := restored items rs ts
  have rd := Normal.preserved ok
  rw [← Weighed.canonical,← same ok tr] at rd
  obtain ⟨ws,p,r⟩ := Option.bind_eq_some_iff.mp rd
  obtain ⟨xs,b,_⟩ := Layered.rootInfo r
  have eq := row (cs:=ds) atSlot
  have lt : pos < xs.length := by
    rw [Layered.size b,(Normal.projectAt p).1]
    exact (List.getElem?_eq_some_iff.mp eq).choose
  obtain ⟨out,d,atPos,has⟩ := Weighed.marked p b eq (List.getElem?_eq_getElem lt) a.flags
  rw [e] at d
  cases d
  have sel : Weighed.selected a.flags pos = bit :=
    congrArg (fun x : Option Bool => x.getD false) (flagAt (suffixEq tr) atBit)
  rw [sel] at has
  refine ⟨?_,has⟩
  exact congrArg (Option.map (fun x : Item => (x.1,x.2.1))) atPos

def matchesBytes (hash : Roots.Hash) (limit : Nat) (index check bits : Bool)
    (source : List Item) (roots : List Nat) (log : List Phase) (raw : List Nat) :=
  decide (write hash limit index check bits source roots log = some raw)

theorem matchesIff (ok : Normal.read h lim items rs = some ys)
    (tr : captured items rs seen es ts = true) :
    matchesBytes h lim idx crc cache items rs ts bytes = true ↔
    Weighed.write h lim idx crc cache items rs = some bytes := by
  rw [matchesBytes,decide_eq_true_eq,equalBytes ok tr]

theorem readback (fit : Layered.fits w z rs items) (ok : Normal.read h lim items rs = some ys)
    (mode : cache = true → idx = true) (tr : captured items rs seen es ts = true)
    (m : matchesBytes h lim idx crc cache items rs ts bytes = true) :
    let a := restored items rs ts
    ∃ out, Weighed.decorate h lim a.body a.flags = some out ∧
      let u := Normal.width a.starts a.body
      let off := Normal.offset cache a.starts out
      bytes = Normal.emit idx crc cache a.starts out ∧
      Layered.parse idx crc cache u off bytes = some (a.starts,out) ∧
      (∀ direction, Layered.load h direction lim idx crc cache u off bytes = some ys) ∧
      Prefixes.convert h lim bytes = some (ys,Normal.encode true true true items rs) := by
  have actual := (matchesIff ok tr).mp m
  obtain ⟨out,e,written,_,_,parsed,both,converted⟩ :=
    Weighed.internal (crc:=crc) fit ok mode
  rw [actual] at written
  rw [same ok tr,Option.some.inj written]
  exact ⟨out,e,rfl,parsed,both,converted⟩
#print axioms flags
#print axioms oldRoots
#print axioms plan
#print axioms suffixEq
#print axioms same
#print axioms equalBytes
#print axioms row
#print axioms flagAt
#print axioms decorated
#print axioms matchesIff
#print axioms readback
end Cells.Output

namespace Cells.Generate
open Replay Reindex Early
variable {n k : Nat} {xs cs₀ : List Nat}

theorem slotAt (h : xs <:+ List.range n) (k : Nat) (b : k < n) :
    k ∈ xs ↔ Stages.flip n k < xs.length := by
  obtain ⟨ys,e⟩ := h
  have len := congrArg List.length e
  rw [List.length_append,List.length_range] at len
  have drop : xs = (List.range n).drop ys.length := by rw [← e,List.drop_left]
  unfold Stages.flip
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i,hi⟩
    rw [drop,List.getElem?_drop] at hi
    have lt := (List.getElem?_eq_some_iff.mp hi).choose
    rw [List.length_range] at lt
    rw [List.getElem?_range lt,Option.some.injEq] at hi
    omega
  · intro lt
    refine ⟨k-ys.length,?_⟩
    rw [drop,List.getElem?_drop,show ys.length + (k-ys.length) = k by omega,List.getElem?_range b]

theorem next (h : (k::xs) <:+ List.range n) :
    Stages.flip n k = xs.length := by
  obtain ⟨ys,e⟩ := h
  have len := congrArg List.length e
  rw [List.length_append,List.length_cons,List.length_range] at len
  have eq := List.getElem?_range (show ys.length < n by omega)
  rw [← e,List.getElem?_append_right (by omega),Nat.sub_self,List.getElem?_cons_zero,
    Option.some.injEq] at eq
  unfold Stages.flip
  omega

variable {cs : List Record} {rs : List Nat} {f : Nat → Nat}
  {s : Memo} {g : Replay.Graph} {t : Bool}

theorem grows (cs : List Record) (f : Nat → Nat) (n : Nat) (xs : List Nat) (s : Memo) :
    s.order <:+ (xs.foldl (Early.walk cs f n) s).order := by
  induction n generalizing xs s with
  | zero =>
    induction xs generalizing s with
    | nil => exact List.suffix_refl _
    | cons i ys ih => exact ih s
  | succ n step =>
    induction xs generalizing s with
    | nil => exact List.suffix_refl _
    | cons i ys ih =>
      rw [List.foldl_cons]
      refine List.IsSuffix.trans ?_ (ih _)
      rw [Early.walk]
      split
      · exact List.suffix_refl _
      · exact (step _ _).trans (List.suffix_cons _ _)

def physical (g : Replay.Graph) (f : Nat → Nat) (i : Nat) := Stages.flip g.names.length (f i)

structure Model (cs : List Record) (rs : List Nat) (f : Nat → Nat) (g : Replay.Graph) : Prop where
  good : Forest.Good cs rs
  nd : g.names.Nodup
  bound : ∀ i, Reach cs rs i → f i < g.names.length
  refs : ∀ i, Reach cs rs i → g.refs (physical g f i) = (Visit.edges cs i).map (physical g f)

theorem forest (m : Model cs rs f g) (n : Nat)
    (live : ∀ i ∈ xs, Reach cs rs i ∧ cs.length ≤ i+n)
    (last : (xs.foldl (Early.walk cs f n) s).order <:+ List.range g.names.length) :
    ∃ es, Walk g t (xs.map (physical g f)) s.order.length
      (xs.foldl (Early.walk cs f n) s).order.length es := by
  induction n generalizing xs s t with
  | zero =>
    cases xs with
    | nil => exact ⟨[],.empty⟩
    | cons i ys =>
      obtain ⟨r,b⟩ := live i (by simp)
      have hi := Visit.reachBound m.good.valid m.good.starts r
      omega
  | succ n step =>
    induction xs generalizing s with
    | nil => exact ⟨[],.empty⟩
    | cons i ys ih =>
      obtain ⟨r,b⟩ := live i (by simp)
      have hi := Visit.reachBound m.good.valid m.good.starts r
      have bi := m.bound i r
      have lt : physical g f i < g.names.length := by unfold physical Stages.flip; omega
      have pre := (grows _ _ _ _ _).trans last
      have mem := (slotAt pre _ bi).trans (Replay.lookup m.nd lt).symm
      rw [List.foldl_cons] at last ⊢
      rw [List.map_cons]
      obtain ⟨tail,ht⟩ := ih (fun j hj => live j (List.mem_cons_of_mem _ hj)) last
      have mid := (grows _ _ _ _ _).trans last
      rw [Early.walk] at ht mid ⊢
      split at ht
      next hit =>
        rw [ite_eq_left hit]
        exact ⟨_,.hit lt (mem.mp hit) ht⟩
      next miss =>
        rw [ite_eq_right miss] at mid ⊢
        let u := (Visit.edges cs i).foldl (Early.walk cs f n) s
        have pos : physical g f i = u.order.length := next mid
        have previous : u.order <:+ List.range g.names.length :=
          (List.suffix_cons _ _).trans mid
        obtain ⟨body,hb⟩ := step (t:=false) (xs:=Visit.edges cs i) (s:=s)
          (fun j hj => ⟨.edge r (Visit.listed hi) hj,by
            have ltj := (Visit.forward m.good.valid hi hj).1
            omega⟩) previous
        refine ⟨_,Walk.miss (xs:=body) (ys:=tail) lt (mt mem.mpr miss) ?_ ?_⟩
        · rw [m.refs i r,pos]; exact hb
        · rw [pos]; exact ht

variable {seen : List (List Nat)} {es : List Event} {a b : Nat}

theorem length (w : Walk g t xs a b es) :
    es.length = xs.length + (if t then xs.length else 0) +
      (es.filterMap added).length + ((es.filterMap added).flatMap g.refs).length := by
  induction w with
  | empty => simp
  | hit _ _ _ ih =>
    cases ‹Bool› <;> simp [List.filterMap_cons,mark,added] at ih ⊢ <;> omega
  | miss _ _ _ _ l r =>
    cases ‹Bool› <;>
      simp [List.filterMap_cons,List.filterMap_append,mark,appendRow,added] at l r ⊢ <;> omega

def budget (g : Replay.Graph) (roots : List Nat) :=
  2 * roots.length + g.names.length + ((List.range g.names.length).flatMap g.refs).length

def generate (g : Replay.Graph) (roots : List Nat) :=
  Replay.run g (budget g roots + 1) true roots 0

theorem total (nd : g.names.Nodup) (w : Walk g true xs 0 g.names.length es) :
    es.length = budget g xs ∧ generate g xs = some (g.names.length,es) := by
  have ins : es.filterMap added = List.range g.names.length := by
    rw [List.range_eq_range'];exact (inserted w).2
  have len := length w
  rw [ins,List.length_range] at len
  simp only [ite_true] at len
  have eq : es.length = budget g xs := by unfold budget;omega
  exact ⟨eq,sufficient nd w (by omega)⟩

def rows (cs : List Record) (rs : List Nat) := (Import.post cs rs).2

theorem faithful (good : Forest.Good cs rs) (nd : seen.Nodup)
    (size : seen.length = (Import.load cs rs).2.length) :
    Model cs rs (Early.code cs rs) (Replay.graph (rows cs rs) seen) := by
  have bound : ∀ i, Reach cs rs i → Early.code cs rs i < seen.length := by
    intro i hi
    rw [size]
    exact (List.getElem?_eq_some_iff.mp
      (Early.record good.valid good.plain good.starts good.nonempty hi)).choose
  refine ⟨good,nd,bound,?_⟩
  intro i hi
  let ds := (Import.load cs rs).2
  have lt : Early.code cs rs i < ds.length := by rw [← show seen.length = ds.length from size]; exact bound i hi
  have eq := (Early.plan good.valid good.plain good.starts good.nonempty).link i hi
  have back : Visit.edges ds.reverse (Stages.flip ds.length (Early.code cs rs i)) =
      Visit.edges ds (Early.code cs rs i) := by
    unfold Visit.edges Visit.cell Stages.flip
    rw [List.getElem?_reverse (by omega),
      show ds.length-1-(ds.length-1-Early.code cs rs i) = Early.code cs rs i by omega]
  change (Visit.edges ds.reverse (Stages.flip seen.length (Early.code cs rs i))).map
      (Stages.flip ds.length) =
    (Visit.edges cs i).map (fun j => Stages.flip seen.length (Early.code cs rs j))
  rw [size,back,eq,List.map_map]
  rfl

def roots (cs : List Record) (rs : List Nat) :=
  let q := Import.load cs rs
  q.1.map (Stages.flip q.2.length)

theorem existsWalk (good : Forest.Good cs rs) (nd : seen.Nodup)
    (size : seen.length = (Import.load cs rs).2.length) :
    ∃ es, Walk (Replay.graph (rows cs rs) seen) true (roots cs rs) 0 seen.length es := by
  let g := Replay.graph (rows cs rs) seen
  have last : (Early.run cs rs (Early.code cs rs)).order = List.range seen.length := by
    rw [Early.sameOrder good.valid good.plain good.starts good.nonempty,size]
  have pre : (rs.foldl (Early.walk cs (Early.code cs rs) cs.length) Early.empty).order <:+
      List.range g.names.length := by
    rw [show g.names.length = seen.length from rfl,← last]
    exact List.suffix_refl _
  obtain ⟨es,w⟩ := forest (t:=true) (faithful good nd size) cs.length
    (fun i hi => ⟨.root hi,by omega⟩) pre
  have eq : rs.map (physical g (Early.code cs rs)) = roots cs rs := by
    simp only [roots]
    rw [← Early.rootSlots,List.map_map,← size]
    rfl
  change Walk g true (rs.map (physical g (Early.code cs rs))) 0
    (Early.run cs rs (Early.code cs rs)).order.length es at w
  rw [last,List.length_range,eq] at w
  exact ⟨es,w⟩

def make (cs : List Record) (rs : List Nat) (seen : List (List Nat)) :=
  let q := Import.post cs rs
  let (slots,ds) := Import.prepare q.2
  let old := q.1.map (Reindex.slot slots)
  let g := Replay.graph q.2 seen
  generate g (old.map (Stages.flip ds.length))

theorem produced (good : Forest.Good cs rs) (nd : seen.Nodup)
    (size : seen.length = (Import.load cs rs).2.length) :
    ∃ es, make cs rs seen = some (seen.length,es) ∧
      Replay.accept (Replay.graph (rows cs rs) seen) (roots cs rs) es = true ∧
      es.filterMap added = List.range seen.length ∧ es.filterMap finished = roots cs rs := by
  obtain ⟨es,w⟩ := existsWalk good nd size
  refine ⟨es,(total nd w).2,(exactTrace nd).mpr w,?_,Replay.roots w⟩
  rw [List.range_eq_range']; exact (inserted w).2

def labels (ds : List Record) (d : Classes.Names) :=
  let key := Weight.right ds.length (Import.assignKey ds) (List.range ds.length) (Weight.cache ds.length id)
  (((List.range ds.length).filter fun i => Weight.read key i == i).map d).reverse

def build (cs : List Record) (rs : List Nat) (d : Classes.Names) := do
  let q := Import.post cs rs
  let names := labels q.2 d
  let (_,es) ← make cs rs names
  let (slots,ds) := Import.prepare q.2
  return (es,Stages.suffix ds (q.1.map (Reindex.slot slots)) es)

variable {d : Classes.Names}

theorem generated (good : Forest.Good cs rs)
    (nd : (labels (rows cs rs) d).Nodup) :
    ∃ es ts, build cs rs d = some (es,ts) ∧
      Stages.check (rows cs rs) (labels (rows cs rs) d) (Import.post cs rs).1 es ts = true ∧
      es.filterMap added = List.range (labels (rows cs rs) d).length ∧
      es.filterMap finished = roots cs rs := by
  have size : (labels (rows cs rs) d).length = (Import.load cs rs).2.length := by
    simp only [labels,List.length_reverse,List.length_map,rows,Import.load,Import.merge,
      Import.compact,Import.kept,Import.keys]
  obtain ⟨es,eq,yes,ins,fin⟩ := produced good nd size
  let q := Import.load cs rs
  let ts := Stages.suffix q.2 q.1 es
  refine ⟨es,ts,?_,?_,ins,fin⟩
  · simp only [build,← show rows cs rs = (Import.post cs rs).2 from rfl,eq,
      Option.bind_eq_bind,Option.bind]
    rfl
  · change Stages.accept (Replay.graph (rows cs rs) (labels (rows cs rs) d)) q.2 q.1 es ts = true
    rw [Stages.accept,Bool.and_eq_true]
    exact ⟨yes,decide_eq_true rfl⟩

theorem labelOrder (good : Forest.Good cs rs) (s : Classes.Stable (rows cs rs) d)
    (nd : (labels (rows cs rs) d).Nodup) :
    Physical.check (rows cs rs) d (labels (rows cs rs) d) = true :=
  (Physical.ordered (Forest.initial good).dst s).mpr ⟨nd,rfl⟩

variable {items : List Layered.Item} {h : Roots.Hash} {lim w z : Nat}
    {ys : List Union.Child} {idx crc cache : Bool}

theorem wire (fit : Layered.fits w z rs items) (ok : Normal.read h lim items rs = some ys)
    (mode : cache = true → idx = true)
    (nd : (labels (rows (items.map Normal.key) rs) d).Nodup) :
    ∃ es ts raw, build (items.map Normal.key) rs d = some (es,ts) ∧
      Output.write h lim idx crc cache items rs ts = some raw ∧
      Weighed.write h lim idx crc cache items rs = some raw ∧
      Prefixes.convert h lim raw = some (ys,Normal.encode true true true items rs) := by
  obtain ⟨es,ts,eq,tr,_,_⟩ := generated (Normal.successful ok).1 nd
  have cap : Output.captured items rs (labels (rows (items.map Normal.key) rs) d) es ts = true := tr
  obtain ⟨out,_,write,_,_,_,_,read⟩ := Weighed.internal (crc:=crc) fit ok mode
  exact ⟨es,ts,_,eq,(Output.equalBytes ok cap).trans write,write,read⟩

theorem comparison {ts : List Stages.Phase} (good : Forest.Good cs rs)
    (nd : (labels (rows cs rs) d).Nodup) :
    build cs rs d = some (es,ts) ↔
    Stages.check (rows cs rs) (labels (rows cs rs) d) (Import.post cs rs).1 es ts = true := by
  obtain ⟨xs,ys,eq,h,_,_⟩ := generated good nd
  rw [eq,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩;exact h
  · intro tr
    let g := Replay.graph (rows cs rs) (labels (rows cs rs) d)
    let q := Import.load cs rs
    change Stages.accept g q.2 q.1 xs ys = true at h
    change Stages.accept g q.2 q.1 es ts = true at tr
    obtain ⟨left,a⟩ := (Stages.combined nd).mp h
    obtain ⟨right,b⟩ := (Stages.combined nd).mp tr
    have same := (Replay.unique nd left right).2
    exact ⟨same,by rw [a,b,same]⟩
#print axioms slotAt
#print axioms next
#print axioms grows
#print axioms forest
#print axioms length
#print axioms total
#print axioms faithful
#print axioms existsWalk
#print axioms produced
#print axioms generated
#print axioms labelOrder
#print axioms wire
#print axioms comparison
end Cells.Generate

namespace Cells.Generate

-- The trace and its serialized bytes are a single observation.
def record (h : Roots.Hash) (lim : Nat) (idx crc cache : Bool)
    (items : List Layered.Item) (rs : List Nat) (d : Classes.Names) := do
  let (es,ts) ← build (items.map Normal.key) rs d
  let raw ← Output.write h lim idx crc cache items rs ts
  return (es,ts,raw)

variable {items : List Layered.Item} {h : Roots.Hash} {lim w z : Nat}
    {ys : List Union.Child} {idx crc cache : Bool} {rs raw : List Nat}
    {d : Classes.Names} {es : List Replay.Event} {ts : List Stages.Phase}

theorem recordIff (ok : Normal.read h lim items rs = some ys)
    (nd : (labels (rows (items.map Normal.key) rs) d).Nodup) :
    record h lim idx crc cache items rs d = some (es,ts,raw) ↔
      Output.captured items rs (labels (rows (items.map Normal.key) rs) d) es ts = true ∧
      Output.matchesBytes h lim idx crc cache items rs ts raw = true := by
  change _ ↔ Stages.check (rows (items.map Normal.key) rs) _ _ es ts = true ∧ _
  rw [← comparison (Normal.successful ok).1 nd,Output.matchesBytes,decide_eq_true_eq]
  unfold record
  simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨a,b⟩,eq,c,hc,he⟩
    cases he
    exact ⟨eq,hc⟩
  · rintro ⟨eq,hc⟩
    exact ⟨(es,ts),eq,raw,hc,rfl⟩

theorem roundtrip (fit : Layered.fits w z rs items) (ok : Normal.read h lim items rs = some ys)
    (mode : cache = true → idx = true)
    (nd : (labels (rows (items.map Normal.key) rs) d).Nodup) :
    ∃ events phases bytes u off,
      record h lim idx crc cache items rs d = some (events,phases,bytes) ∧
      (∀ direction, Layered.load h direction lim idx crc cache u off bytes = some ys) ∧
      Prefixes.convert h lim bytes = some (ys,Normal.encode true true true items rs) := by
  obtain ⟨events,phases,bytes,e,_,write,_⟩ := wire (crc:=crc) fit ok mode nd
  have t : Output.captured items rs (labels (rows (items.map Normal.key) rs) d) events phases = true :=
    (comparison (Normal.successful ok).1 nd).mp e
  have m := (Output.matchesIff ok t).mpr write
  obtain ⟨out,_,_,_,both,canonical⟩ := Output.readback fit ok mode t m
  exact ⟨events,phases,bytes,_,_,(recordIff ok nd).mpr ⟨t,m⟩,both,canonical⟩

#print axioms recordIff
#print axioms roundtrip
end Cells.Generate

namespace Cells.Entry
open Prefixes
open Layered (Item)
open Cells.Union (Child)

structure View where
  head : Fields
  roots : List Nat
  items : List Item
  table : List Child
  values : List Child
  plain : List Nat

def admitted (x : Fields) :=
  decide (x.n < 2^31 ∧ x.roots.length ≤ 16384 ∧ Minimum.required x.n x.w ≤ x.data)

def View.names (a : View) :=
  Classes.names (a.items.map Normal.key) a.roots a.table Classes.top

def View.labels (a : View) :=
  Generate.labels (Generate.rows (a.items.map Normal.key) a.roots) a.names

def inspect (h : Roots.Hash) (lim : Nat) (bs : List Nat) : Option View := do
  let (x,_) ← parseGeneric bs
  if !admitted x then none else
  let (ys,plain) ← convert h lim bs
  let (rs,items) ← Layered.parse x.idx x.crc x.cache x.w x.z bs
  let ws ← items.mapM Layered.project
  let xs ← Layered.build h false lim 0 ws
  return ⟨x,rs,items,xs,ys,plain⟩

def next (h : Roots.Hash) (lim : Nat) (bs : List Nat) : Option (View × List Nat) := do
  let (x,_) ← parseGeneric bs
  if x.total > bs.length then none else
  let a ← inspect h lim (bs.take x.total)
  return (a,bs.drop x.total)

structure Source (h : Roots.Hash) (lim : Nat) (bs : List Nat) (a : View) : Prop where
  front : parseGeneric bs = some (a.head,bs.drop a.head.cursor)
  extent : a.head.total = bs.length
  cpp : a.head.cpp
  rust : a.head.rust
  fit : Layered.fits a.head.w a.head.z a.roots a.items
  parsed : Layered.parse a.head.idx a.head.crc a.head.cache a.head.w a.head.z bs =
    some (a.roots,a.items)
  read : Normal.read h lim a.items a.roots = some a.values
  built : ∃ ws, a.items.mapM Layered.project = some ws ∧
    Layered.build h false lim 0 ws = some a.table
  plain : a.plain = Normal.encode true true true a.items a.roots

variable {h : Roots.Hash} {lim : Nat} {bs rest raw : List Nat} {a : View}
  {ys : List Child} {plain : List Nat} {x : Fields}

theorem criteria (data : Inverse.Bytes bs) (ok : convert h lim bs = some (ys,plain))
    (p : parseGeneric bs = some (x,rest)) :
    admitted x = true ↔ x.cpp ∧ x.rust := by
  obtain ⟨y,_,_,q,_,_,iff,_⟩ := certified data ok
  rw [p] at q
  cases q
  exact (decide_eq_true_eq (p:=_)).to_iff.trans iff.symm

theorem extracted (data : Inverse.Bytes bs) (ok : convert h lim bs = some (ys,plain))
    (p : parseGeneric bs = some (x,rest)) (limits : x.cpp ∧ x.rust) :
    ∃ a, inspect h lim bs = some a ∧ Source h lim bs a ∧
      a.values = ys ∧ a.plain = plain ∧ a.head = x := by
  obtain ⟨y,_,rs,items,q,t,loaded,bytes⟩ := Prefixes.unpack ok
  obtain ⟨_,_,r,fit,read⟩ := Normal.source data loaded
  rw [p] at q
  cases q
  rw [t] at r
  cases r
  have allow := (criteria data ok p).mpr limits
  obtain ⟨ws,proj,roots⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨table,built,_⟩ := Layered.rootInfo roots
  obtain ⟨_,_,_,hdr,size,_⟩ := certified data ok
  rw [p] at hdr
  cases hdr
  refine ⟨⟨x,rs,items,table,ys,plain⟩,?_,?_,rfl,rfl,rfl⟩
  · simp [inspect,p,allow,ok,t,proj,built]
  · rw [Normal.verified] at bytes
    exact ⟨p,size,limits.1,limits.2,fit,t,read,⟨ws,proj,built⟩,bytes⟩

theorem sound (data : Inverse.Bytes bs) (ok : inspect h lim bs = some a) :
    Source h lim bs a ∧ convert h lim bs = some (a.values,a.plain) := by
  obtain ⟨⟨x,r⟩,p,t⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at t
  split at t
  · contradiction
  next test =>
    obtain ⟨⟨ys,out⟩,conv,t⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨⟨_,_⟩,_,t⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨_,_,t⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp t
    cases e
    obtain ⟨v,eq,q,_,_,_⟩ := extracted data conv p ((criteria data conv p).mp (by simpa using test))
    rw [ok] at eq
    cases eq
    exact ⟨q,conv⟩

theorem boundary (data : Inverse.Bytes bs) (ok : next h lim bs = some (a,rest)) :
    ∃ front, bs = front ++ rest ∧ Source h lim front a ∧
      readOne h lim bs = some ((a.values,a.plain),rest) ∧
      parseGeneric bs = some (a.head,bs.drop a.head.cursor) := by
  obtain ⟨⟨x,r⟩,p,t⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at t
  split at t
  · contradiction
  next =>
    obtain ⟨v,eq,w⟩ := Option.bind_eq_some_iff.mp t
    cases w
    have bytes : Inverse.Bytes (bs.take x.total) := fun i hi => data _ (List.mem_of_mem_take hi)
    obtain ⟨q,conv⟩ := sound bytes eq
    have span := (List.take_append_drop x.total bs).symm
    have wire := Layered.exactFrame _ _ _ _ _ _ _ _ q.parsed
    obtain ⟨r',prs,eqr⟩ := generic (idx:=a.head.idx) (crc:=a.head.crc)
      (cache:=a.head.cache) (tail:=bs.drop x.total) q.fit
    obtain ⟨r'',first,_⟩ := generic (idx:=a.head.idx) (crc:=a.head.crc)
      (cache:=a.head.cache) (tail:=[]) q.fit
    rw [wire,List.append_nil,q.front] at first
    have same := (Prod.mk.inj (Option.some.inj first)).1
    rw [eqr,wire,← span,← same] at prs
    exact ⟨_,span,q,(splitFrame data).mpr ⟨_,span,conv⟩,prs⟩

theorem accessible (data : Inverse.Bytes bs) :
    (∃ v, next h lim bs = some (v,rest) ∧ v.values = ys ∧ v.plain = plain) ↔
      readOne h lim bs = some ((ys,plain),rest) ∧
      ∃ z r, parseGeneric bs = some (z,r) ∧ z.cpp ∧ z.rust := by
  constructor
  · rintro ⟨v,p,rfl,rfl⟩
    obtain ⟨_,_,q,read,hdr⟩ := boundary data p
    exact ⟨read,_,_,hdr,q.cpp,q.rust⟩
  rintro ⟨read,x,r,p,limits⟩
  obtain ⟨front,span,conv⟩ := (splitFrame data).mp read
  subst bs
  have bytes : Inverse.Bytes front := fun _ hi => data _ (List.mem_append_left _ hi)
  obtain ⟨y,rs,items,hdr,len,_,_,wire,fit,_⟩ := certified bytes conv
  obtain ⟨_,a,_⟩ := generic (idx:=y.idx) (crc:=y.crc) (cache:=y.cache) (tail:=[]) fit
  rw [wire,List.append_nil,hdr] at a
  obtain ⟨_,b,_⟩ := generic (idx:=y.idx) (crc:=y.crc) (cache:=y.cache) (tail:=rest) fit
  rw [wire,p,← (Prod.mk.inj (Option.some.inj a)).1] at b
  cases b
  obtain ⟨v,eq,_,ev,ep,_⟩ := extracted bytes conv hdr limits
  exact ⟨v,by simp [next,p,len,eq],ev,ep⟩

variable {idx crc cache : Bool} {es : List Replay.Event} {ts : List Stages.Phase}

def run (h : Roots.Hash) (lim : Nat) (idx crc cache : Bool) (bs : List Nat) := do
  let (a,tail) ← next h lim bs
  if cache && !idx || !decide a.labels.Nodup then none else
  let (events,phases,bytes) ← Generate.record h lim idx crc cache a.items a.roots a.names
  return (a,tail,events,phases,bytes)

theorem selected (ok : next h lim bs = some (a,rest))
    (mode : cache = true → idx = true) (nd : a.labels.Nodup) :
    run h lim idx crc cache bs = some (a,rest,es,ts,raw) ↔
      Generate.record h lim idx crc cache a.items a.roots a.names = some (es,ts,raw) := by
  have f : (cache && !idx) = false := by cases cache <;> simp_all
  simp only [run,ok,Option.bind_eq_bind,Option.bind_some,f,decide_eq_true nd,
    Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte,Option.pure_def,Option.bind_eq_some_iff]
  simp
  constructor
  · rintro ⟨_,_,_,e,rfl,rfl,rfl⟩;exact e
  · exact fun e => ⟨_,_,_,e,rfl,rfl,rfl⟩

theorem namesStable (src : Source h lim bs a) :
    Classes.Stable (Generate.rows (a.items.map Normal.key) a.roots) a.names := by
  obtain ⟨_,p,b⟩ := src.built
  exact Classes.named (Normal.successful src.read).1 (Normal.keyed p b).2 Classes.top

theorem order (src : Source h lim bs a) (nd : a.labels.Nodup) :
    Physical.check (Generate.rows (a.items.map Normal.key) a.roots) a.names a.labels = true :=
  Generate.labelOrder (Normal.successful src.read).1 (namesStable src) nd

theorem complete (data : Inverse.Bytes bs) (ok : next h lim bs = some (a,rest))
    (mode : cache = true → idx = true) (nd : a.labels.Nodup) :
    ∃ events phases bytes u off,
      run h lim idx crc cache bs = some (a,rest,events,phases,bytes) ∧
      (∀ direction, Layered.load h direction lim idx crc cache u off bytes = some a.values) ∧
      convert h lim bytes = some (a.values,a.plain) := by
  obtain ⟨_,_,q,_⟩ := boundary data ok
  obtain ⟨ev,ph,dst,u,z,e,both,canon⟩ :=
    Generate.roundtrip (crc:=crc) q.fit q.read mode (d:=a.names) nd
  rw [← q.plain] at canon
  exact ⟨ev,ph,dst,u,z,(selected ok mode nd).mpr e,both,canon⟩

theorem exact (data : Inverse.Bytes bs) (ok : next h lim bs = some (a,rest))
    (mode : cache = true → idx = true) (nd : a.labels.Nodup) :
    run h lim idx crc cache bs = some (a,rest,es,ts,raw) ↔
      Output.captured a.items a.roots a.labels es ts = true ∧
      Output.matchesBytes h lim idx crc cache a.items a.roots ts raw = true := by
  obtain ⟨_,_,q,_⟩ := boundary data ok
  exact (selected ok mode nd).trans (Generate.recordIff q.read nd)

theorem admission (ok : run h lim idx crc cache bs = some (a,rest,es,ts,raw)) :
    next h lim bs = some (a,rest) ∧ (cache = true → idx = true) ∧ a.labels.Nodup := by
  obtain ⟨⟨v,r⟩,p,t⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at t
  split at t
  · contradiction
  next good =>
    obtain ⟨⟨_,_,_⟩,_,e⟩ := Option.bind_eq_some_iff.mp t
    cases e
    exact ⟨p,by simpa using good⟩

theorem result (data : Inverse.Bytes bs) (ok : run h lim idx crc cache bs = some (a,rest,es,ts,raw)) :
    a.head.cpp ∧ a.head.rust ∧ a.head.total + rest.length = bs.length ∧
    readOne h lim bs = some ((a.values,a.plain),rest) ∧
    Physical.check (Generate.rows (a.items.map Normal.key) a.roots) a.names a.labels = true ∧
    Output.captured a.items a.roots a.labels es ts = true ∧
    Output.matchesBytes h lim idx crc cache a.items a.roots ts raw = true ∧
    (∃ u off, ∀ direction, Layered.load h direction lim idx crc cache u off raw = some a.values) ∧
    convert h lim raw = some (a.values,a.plain) := by
  obtain ⟨read,mode,nd⟩ := admission ok
  obtain ⟨front,span,q,one,_⟩ := boundary data read
  obtain ⟨ev,ph,dst,u,z,e,both,canon⟩ := complete (crc:=crc) data read mode nd
  have pair := (exact data read mode nd).mp ok
  rw [ok] at e
  cases e
  exact ⟨q.cpp,q.rust,by rw [q.extent,span,List.length_append],one,order q nd,
    pair.1,pair.2,⟨u,z,both⟩,canon⟩
#print axioms criteria
#print axioms extracted
#print axioms sound
#print axioms boundary
#print axioms accessible
#print axioms selected
#print axioms namesStable
#print axioms order
#print axioms complete
#print axioms exact
#print axioms admission
#print axioms result
end Cells.Entry

namespace Cells.Whole
open Boundary
open Prefixes (parseGeneric)
open Entry (View)

def observe (k : Reader) (h : Roots.Hash) (lim : Nat) (idx crc cache : Bool)
    (input : List Nat) := do
  let (x,_) ← parseGeneric input
  let first ← isolate k x.idx x.crc x.w x.z input
  let (a,_,es,ts,raw) ← Entry.run h lim idx crc cache first
  return (x.total,input.drop x.total,a,es,ts,raw)

variable {bs first rest raw tail : List Nat} {a : View} {h : Roots.Hash}
  {lim : Nat} {idx crc cache : Bool} {es : List Replay.Event} {ts : List Stages.Phase}

theorem front (data : Inverse.Bytes bs)
    (ok : Entry.next h lim bs = some (a,rest)) :
    ∃ f, bs = f ++ rest ∧ Entry.Source h lim f a ∧ Entry.inspect h lim f = some a := by
  obtain ⟨f,span,src,_,hdr⟩ := Entry.boundary data ok
  refine ⟨f,span,src,?_⟩
  rw [Entry.next,hdr] at ok
  subst bs
  simp [src.extent] at ok
  cases p : Entry.inspect h lim f <;> simp [p] at ok ⊢
  exact ok

theorem header (q : Entry.Source h lim first a) (tail : List Nat) :
    parseGeneric (first ++ tail) = some (a.head,(first ++ tail).drop a.head.cursor) := by
  have wire := Layered.exactFrame _ _ _ _ _ _ _ _ q.parsed
  obtain ⟨_,p,e⟩ := Prefixes.generic (idx:=a.head.idx) (crc:=a.head.crc)
    (cache:=a.head.cache) (tail:=tail) q.fit
  obtain ⟨_,alone,_⟩ := Prefixes.generic (idx:=a.head.idx) (crc:=a.head.crc)
    (cache:=a.head.cache) (tail:=[]) q.fit
  rw [wire,List.append_nil,q.front] at alone
  rw [e,wire,← (Prod.mk.inj (Option.some.inj alone)).1] at p
  exact p

theorem replaceTail (q : Entry.Source h lim first a) (e : Entry.inspect h lim first = some a)
    (tail : List Nat) : Entry.next h lim (first ++ tail) = some (a,tail) := by
  simp [Entry.next,header q tail,q.extent,e]

theorem split (data : Inverse.Bytes bs)
    (ok : Entry.run h lim idx crc cache bs = some (a,rest,es,ts,raw)) :
    ∃ f, bs = f ++ rest ∧ Entry.Source h lim f a ∧
      ∀ suffix, Entry.run h lim idx crc cache (f ++ suffix) = some (a,suffix,es,ts,raw) := by
  obtain ⟨p,mode,nd⟩ := Entry.admission ok
  obtain ⟨f,span,q,inspect⟩ := front data p
  exact ⟨f,span,q,fun suffix =>
    (Entry.selected (replaceTail q inspect suffix) mode nd).mpr ((Entry.selected p mode nd).mp ok)⟩

theorem stream (q : Entry.Source h lim first a)
    (ok : Entry.run h lim idx crc cache first = some (a,[],es,ts,raw)) (tail : List Nat) :
    observe .stream h lim idx crc cache (first ++ tail) =
      some (first.length,tail,a,es,ts,raw) := by
  have s := Boundary.stream (idx:=a.head.idx) (crc:=a.head.crc) (cache:=a.head.cache) q.fit tail
  rw [Layered.exactFrame _ _ _ _ _ _ _ _ q.parsed] at s
  simp [observe,header q tail,s,ok,q.extent]

theorem memory (q : Entry.Source h lim first a)
    (ok : Entry.run h lim idx crc cache first = some (a,[],es,ts,raw)) (tail : List Nat) :
    observe .memory h lim idx crc cache (first ++ tail) =
      if !a.head.crc || crcOk (first ++ tail) then some (first.length,tail,a,es,ts,raw)
      else none := by
  have s := Boundary.memory (idx:=a.head.idx) (crc:=a.head.crc) (cache:=a.head.cache) q.fit tail
  dsimp only at s
  rw [Layered.exactFrame _ _ _ _ _ _ _ _ q.parsed] at s
  split <;> rename_i b <;> simp [observe,header q tail,s,ok,q.extent,b]

theorem paired (data : Inverse.Bytes bs)
    (ok : Entry.run h lim idx crc cache bs = some (a,rest,es,ts,raw)) :
    observe .stream h lim idx crc cache bs = some (a.head.total,rest,a,es,ts,raw) ∧
    observe .memory h lim idx crc cache bs =
      if !a.head.crc || crcOk bs then some (a.head.total,rest,a,es,ts,raw) else none := by
  obtain ⟨f,rfl,q,all⟩ := split data ok
  have e := all []
  rw [List.append_nil] at e
  rw [q.extent]
  exact ⟨stream q e _,memory q e _⟩

theorem equalIff (data : Inverse.Bytes bs)
    (ok : Entry.run h lim idx crc cache bs = some (a,rest,es,ts,raw)) :
    observe .memory h lim idx crc cache bs = observe .stream h lim idx crc cache bs ↔
      (a.head.crc = false ∨ crcOk bs = true) := by
  obtain ⟨s,m⟩ := paired data ok
  rw [s,m]
  cases a.head.crc <;> cases crcOk bs <;> simp

theorem rejectedIff (data : Inverse.Bytes bs)
    (ok : Entry.run h lim idx crc cache bs = some (a,rest,es,ts,raw)) :
    observe .memory h lim idx crc cache bs = none ↔
      a.head.crc = true ∧ crcOk bs = false := by
  rw [(paired data ok).2]
  cases a.head.crc <;> cases crcOk bs <;> simp

theorem alone (q : Entry.Source h lim first a)
    (ok : Entry.run h lim idx crc cache first = some (a,[],es,ts,raw)) (k : Reader) :
    observe k h lim idx crc cache first = some (first.length,[],a,es,ts,raw) := by
  have s := Boundary.exactBuffer (idx:=a.head.idx) (crc:=a.head.crc) (cache:=a.head.cache) q.fit k
  dsimp only at s
  rw [Layered.exactFrame _ _ _ _ _ _ _ _ q.parsed] at s
  simp [observe,q.front,s,ok,q.extent]

theorem isolated (data : Inverse.Bytes bs)
    (ok : Entry.run h lim idx crc cache bs = some (a,rest,es,ts,raw)) :
    observe .memory h lim idx crc cache (bs.take a.head.total) =
      some (a.head.total,[],a,es,ts,raw) := by
  obtain ⟨f,rfl,q,all⟩ := split data ok
  have e := all []
  rw [List.append_nil] at e
  rw [q.extent,List.take_left]
  exact alone q e _

theorem suffixNeeded (data : Inverse.Bytes bs)
    (ok : Entry.run h lim idx crc cache bs = some (a,rest,es,ts,raw))
    (reject : observe .memory h lim idx crc cache bs = none) : rest ≠ [] := by
  intro r
  obtain ⟨f,span,q,all⟩ := split data ok
  rw [r,List.append_nil] at span
  subst bs
  have e := all []
  rw [List.append_nil] at e
  rw [alone q e] at reject
  contradiction

theorem result (data : Inverse.Bytes bs)
    (read : Entry.next h lim bs = some (a,rest)) (nd : a.labels.Nodup)
    (mode : cache = true → idx = true) :
    ∃ events phases bytes,
      observe .stream h lim idx crc cache bs = some (a.head.total,rest,a,events,phases,bytes) ∧
      observe .memory h lim idx crc cache (bs.take a.head.total) =
        some (a.head.total,[],a,events,phases,bytes) ∧
      (observe .memory h lim idx crc cache bs = none ↔
        a.head.crc = true ∧ crcOk bs = false) ∧
      (observe .memory h lim idx crc cache bs = observe .stream h lim idx crc cache bs ↔
        a.head.crc = false ∨ crcOk bs = true) ∧
      Prefixes.convert h lim bytes = some (a.values,a.plain) := by
  obtain ⟨e,p,b,_,_,ok,_,norm⟩ := Entry.complete (crc:=crc) data read mode nd
  exact ⟨e,p,b,(paired data ok).1,isolated data ok,rejectedIff data ok,equalIff data ok,norm⟩
#print axioms front
#print axioms header
#print axioms replaceTail
#print axioms split
#print axioms stream
#print axioms memory
#print axioms paired
#print axioms equalIff
#print axioms rejectedIff
#print axioms alone
#print axioms isolated
#print axioms suffixNeeded
#print axioms result
end Cells.Whole


namespace Cells.FramesRun

structure Frame where
  input : List Nat
  view : Entry.View
  events : List Replay.Event
  phases : List Stages.Phase
  output : List Nat

def bytes (fs : List Frame) := fs.flatMap Frame.input

def Valid (h : Roots.Hash) (lim : Nat) (idx crc cache : Bool) (f : Frame) :=
  Inverse.Bytes f.input ∧ Entry.Source h lim f.input f.view ∧
  Entry.run h lim idx crc cache f.input =
    some (f.view,[],f.events,f.phases,f.output)

abbrev Step := List Nat → Option (Frame × List Nat)

def scan (step : Step) : Nat → List Nat → Option (List Frame × List Nat)
  | 0, bs => some ([],bs)
  | n+1, bs => do
    let (f,rest) ← step bs
    let (fs,tail) ← scan step n rest
    return (f::fs,tail)

def decode (h : Roots.Hash) (lim : Nat) (idx crc cache : Bool) (bs : List Nat) := do
  let (a,rest,es,ts,out) ← Entry.run h lim idx crc cache bs
  return (Frame.mk (bs.take a.head.total) a es ts out,rest)

def read (k : Boundary.Reader) (h : Roots.Hash) (lim : Nat) (idx crc cache : Bool)
    (bs : List Nat) := do
  let (n,rest,a,es,ts,out) ← Whole.observe k h lim idx crc cache bs
  return (Frame.mk (bs.take n) a es ts out,rest)

def bounded (h : Roots.Hash) (lim : Nat) (idx crc cache : Bool) (bs : List Nat) := do
  let (hdr,_) ← Prefixes.parseGeneric bs
  let (f,_) ← read .memory h lim idx crc cache (bs.take hdr.total)
  return (f,bs.drop hdr.total)

variable {h : Roots.Hash} {lim n : Nat} {idx crc cache : Bool}
  {f : Frame} {fs : List Frame} {bs rest : List Nat} {step : Step}

theorem single (data : Inverse.Bytes bs)
    (ok : decode h lim idx crc cache bs = some (f,rest)) :
    bs = f.input ++ rest ∧ Valid h lim idx crc cache f := by
  unfold decode at ok
  obtain ⟨⟨a,t,es,ts,out⟩,p,e⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨x,rfl,q,all⟩ := Whole.split data p
  have one := all []
  rw [List.append_nil] at one
  simp [q.extent] at e
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨rfl,fun i hi => data i (List.mem_append_left _ hi),q,one⟩

theorem validRead (v : Valid h lim idx crc cache f) (tail : List Nat) :
    decode h lim idx crc cache (f.input ++ tail) = some (f,tail) ∧
    read .stream h lim idx crc cache (f.input ++ tail) = some (f,tail) ∧
    bounded h lim idx crc cache (f.input ++ tail) = some (f,tail) := by
  obtain ⟨data,q,ok⟩ := v
  obtain ⟨x,e,_,all⟩ := Whole.split data ok
  rw [List.append_nil] at e
  subst x
  simp [decode,all tail,read,Whole.stream q ok tail,bounded,Whole.header q tail,
    q.extent,Whole.alone q ok .memory]

theorem scanCons :
    scan step (n+1) bs = some (f::fs,rest) ↔
      ∃ t, step bs = some (f,t) ∧ scan step n t = some (fs,rest) := by
  simp [scan,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,t,p,r,rfl⟩
    exact ⟨t,p,r⟩
  · rintro ⟨t,p,r⟩
    exact ⟨_,t,p,r,rfl⟩

theorem replay (one : ∀ x ∈ fs, ∀ t, step (x.input ++ t) = some (x,t)) (tail : List Nat) :
    scan step fs.length (bytes fs ++ tail) = some (fs,tail) := by
  induction fs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,bytes,List.flatMap_cons,List.append_assoc]
    exact scanCons.mpr ⟨_,one x (by simp) _,ih (fun y hy => one y (by simp [hy]))⟩

theorem recover (data : Inverse.Bytes bs)
    (ok : scan (decode h lim idx crc cache) n bs = some (fs,rest)) :
    fs.length = n ∧ bs = bytes fs ++ rest ∧ ∀ x ∈ fs, Valid h lim idx crc cache x := by
  induction n generalizing bs fs with
  | zero =>
    simp [scan] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simp [bytes]
  | succ n ih =>
    cases fs with
    | nil => simp [scan,Option.bind_eq_some_iff] at ok
    | cons x xs =>
      obtain ⟨t,p,r⟩ := scanCons.mp ok
      obtain ⟨rfl,v⟩ := single data p
      obtain ⟨len,e,vs⟩ := ih (fun i hi => data i (List.mem_append_right _ hi)) r
      subst t
      simp [bytes,len,v]
      exact vs

theorem exact (data : Inverse.Bytes bs) :
    scan (decode h lim idx crc cache) n bs = some (fs,rest) ↔
    fs.length = n ∧ bs = bytes fs ++ rest ∧ ∀ x ∈ fs, Valid h lim idx crc cache x := by
  refine ⟨recover data,?_⟩
  rintro ⟨rfl,rfl,all⟩
  exact replay (fun x hx t => (validRead (all x hx) t).1) _

theorem readers (data : Inverse.Bytes bs)
    (ok : scan (decode h lim idx crc cache) n bs = some (fs,rest)) (tail : List Nat) :
    scan (decode h lim idx crc cache) n (bytes fs ++ tail) = some (fs,tail) ∧
    scan (read .stream h lim idx crc cache) n (bytes fs ++ tail) = some (fs,tail) ∧
    scan (bounded h lim idx crc cache) n (bytes fs ++ tail) = some (fs,tail) := by
  obtain ⟨rfl,_,vs⟩ := recover data ok
  exact ⟨replay (fun x hx t => (validRead (vs x hx) t).1) _,
    replay (fun x hx t => (validRead (vs x hx) t).2.1) _,
    replay (fun x hx t => (validRead (vs x hx) t).2.2) _⟩

theorem outputs (data : Inverse.Bytes bs)
    (ok : scan (decode h lim idx crc cache) n bs = some (fs,rest)) :
    ∀ x ∈ fs, x.view.head.cpp ∧ x.view.head.rust ∧
      Output.captured x.view.items x.view.roots x.view.labels x.events x.phases = true ∧
      Output.matchesBytes h lim idx crc cache x.view.items x.view.roots x.phases x.output = true ∧
      (∃ u off, ∀ direction, Layered.load h direction lim idx crc cache u off x.output =
        some x.view.values) ∧ Prefixes.convert h lim x.output = some (x.view.values,x.view.plain) := by
  intro x hx
  obtain ⟨d,_,p⟩ := (recover data ok).2.2 x hx
  obtain ⟨c,r,_,_,_,a,b,l,e⟩ := Entry.result d p
  exact ⟨c,r,a,b,l,e⟩

theorem append (left : scan step n bs = some (fs,rest)) (m : Nat) :
    scan step (n+m) bs = do
      let (more,t) ← scan step m rest
      return (fs ++ more,t) := by
  induction n generalizing bs fs with
  | zero =>
    simp [scan] at left
    obtain ⟨rfl,rfl⟩ := left
    simp
    cases scan step m bs <;> rfl
  | succ n ih =>
    cases fs with
    | nil => simp [scan,Option.bind_eq_some_iff] at left
    | cons x xs =>
      obtain ⟨t,p,r⟩ := scanCons.mp left
      rw [Nat.succ_add,scan,p]
      simp [ih r]
      cases scan step m rest <;> simp

theorem cut (xs ys : List Frame) (data : Inverse.Bytes bs)
    (ok : scan (decode h lim idx crc cache) n bs = some (xs ++ ys,rest)) :
    scan (decode h lim idx crc cache) xs.length bs = some (xs,bytes ys ++ rest) ∧
    scan (decode h lim idx crc cache) ys.length (bytes ys ++ rest) = some (ys,rest) := by
  obtain ⟨_,rfl,vs⟩ := recover data ok
  have e : bytes (xs ++ ys) ++ rest = bytes xs ++ (bytes ys ++ rest) := by simp [bytes]
  rw [e]
  exact ⟨replay (fun x hx t => (validRead (vs x (by simp [hx])) t).1) _,
    replay (fun x hx t => (validRead (vs x (by simp [hx])) t).1) _⟩

open Prefixes (convert ready pieces readMany)

def packets (out : Bool) (xs : List Frame) : List Prefixes.Packet :=
  xs.map fun x => (if out then x.output else x.input,x.view.values,x.view.plain)

theorem source (v : Valid h lim idx crc cache f) :
    convert h lim f.input = some (f.view.values,f.view.plain) := by
  obtain ⟨d,_,p⟩ := v
  obtain ⟨x,e,_,i⟩ := Whole.front d (Entry.admission p).1
  rw [List.append_nil] at e
  subst x
  exact (Entry.sound d i).2

theorem inputs (vs : ∀ x ∈ fs, Valid h lim idx crc cache x) :
    ready h lim (packets false fs) := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  exact ⟨(vs x hx).1,source (vs x hx)⟩

theorem destinations (vs : ∀ x ∈ fs, Valid h lim idx crc cache x)
    (data : ∀ x ∈ fs, Inverse.Bytes x.output) :
    ready h lim (packets true fs) := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  obtain ⟨d,_,ok⟩ := vs x hx
  obtain ⟨_,_,_,_,_,_,_,_,c⟩ := Entry.result d ok
  exact ⟨data x hx,c⟩

theorem roundtrip (data : Inverse.Bytes bs)
    (ok : scan (decode h lim idx crc cache) n bs = some (fs,rest))
    (dst : ∀ x ∈ fs, Inverse.Bytes x.output) (tail : List Nat) :
    readMany h lim n (fs.flatMap Frame.output ++ tail) =
      readMany h lim n (bytes fs ++ tail) := by
  obtain ⟨rfl,_,vs⟩ := recover data ok
  have a := Prefixes.batch (inputs vs) false tail
  have b := Prefixes.batch (destinations vs dst) false tail
  simp [packets,pieces,List.flatMap_map,Function.comp_def] at a b
  exact b.trans a.symm

theorem truncated {src : List UInt8} {k : Nat}
    (v : Valid h lim idx crc cache f) (e : f.input = src.map UInt8.toNat)
    (lt : k < src.length) (other : Roots.Hash) (cap : Nat) (i c b : Bool) :
    decode other cap i c b ((src.take k).map UInt8.toNat) = none := by
  have conv := source v
  rw [e] at conv
  have fail := Prefixes.firstCut conv lt other cap
  cases p : decode other cap i c b ((src.take k).map UInt8.toNat) with
  | none => rfl
  | some z =>
    obtain ⟨x,t⟩ := z
    unfold decode at p
    obtain ⟨⟨a,r,es,ts,out⟩,one,_⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨_,_,_,read,_⟩ := Entry.result (Prefixes.bytes _) one
    rw [read] at fail
    contradiction

theorem stop {src : List UInt8} {k : Nat}
    (vs : ∀ x ∈ fs, Valid h lim idx crc cache x)
    (v : Valid h lim idx crc cache f) (e : f.input = src.map UInt8.toNat)
    (lt : k < src.length) (extra : Nat) :
    scan (decode h lim idx crc cache) (fs.length + (extra+1))
      (bytes fs ++ (src.take k).map UInt8.toNat) = none := by
  rw [append (replay (fun x hx t => (validRead (vs x hx) t).1) _)]
  rw [scan,truncated v e lt]
  rfl
end Cells.FramesRun
#print axioms Cells.FramesRun.single
#print axioms Cells.FramesRun.validRead
#print axioms Cells.FramesRun.scanCons
#print axioms Cells.FramesRun.replay
#print axioms Cells.FramesRun.recover
#print axioms Cells.FramesRun.exact
#print axioms Cells.FramesRun.readers
#print axioms Cells.FramesRun.outputs
#print axioms Cells.FramesRun.append
#print axioms Cells.FramesRun.cut
#print axioms Cells.FramesRun.source
#print axioms Cells.FramesRun.inputs
#print axioms Cells.FramesRun.destinations
#print axioms Cells.FramesRun.roundtrip
#print axioms Cells.FramesRun.truncated
#print axioms Cells.FramesRun.stop


namespace Cells.Octets
open Layered (Item)
open Inverse (Bytes)
open FramesRun (Frame Valid decode bytes)

variable {h : Roots.Hash} {lim w z n : Nat} {idx crc cache : Bool}
    {rs raw bs rest : List Nat} {items edited : List Item} {ys : List Union.Child}
    {f : Frame} {fs : List Frame}

theorem row {x : Item} (v : Layered.valid w x) (fields : Bytes x.2.2) :
    Bytes (Layered.wire w x) := by
  obtain ⟨⟨⟨refs,_,len,p⟩,_⟩,tag,_⟩ := v
  intro b hb
  simp only [Layered.wire,List.mem_cons,List.mem_append] at hb
  rcases hb with t|t|t|t|t
  · cases he : x.1.special <;> simp [he] at t <;> split at t <;> omega
  · omega
  · exact fields _ t
  · exact p _ t
  · exact Wide.manyBytes _ _ _ t

theorem envelope (a : w ≤ 4) (b : z ≤ 8)
    (ok : ∀ x ∈ items, Layered.valid w x ∧ Bytes x.2.2) :
    Bytes (Layered.frame idx crc cache w z rs items) := by
  let body := items.flatMap (Layered.wire w)
  let index := if idx then Layered.tableBytes cache w z rs items else []
  let raw := [181,238,156,114,Cells.Frame.flag idx crc w + cache.toNat*32,z] ++
    (Wide.emit w items.length ++ (Wide.emit w rs.length ++
    (Wide.emit w 0 ++ (Wide.emit z body.length ++ (Wide.many w rs ++ (index ++ body))))))
  have core : Bytes raw := by
    intro i hi
    simp only [raw,List.mem_append] at hi
    rcases hi with t|t|t|t|t|t|t|t
    · cases idx <;> cases crc <;> cases cache <;> simp [Cells.Frame.flag] at t <;> omega
    · exact Wide.bytes _ _ _ t
    · exact Wide.bytes _ _ _ t
    · exact Wide.bytes _ _ _ t
    · exact Wide.bytes _ _ _ t
    · exact Wide.manyBytes _ _ _ t
    · unfold index at t
      split at t
      · exact Wide.manyBytes _ _ _ t
      · contradiction
    · obtain ⟨x,hx,e⟩ := List.mem_flatMap.mp t
      exact row (ok x hx).1 (ok x hx).2 i e
  change Bytes (if crc then raw ++ Cells.Frame.checksum raw else raw)
  split
  · intro i hi
    rcases List.mem_append.mp hi with t|t
    · exact core _ t
    · exact Wide.bytes _ _ _ (List.mem_reverse.mp t)
  · exact core

theorem decorated {flags : List Bool}
    (v : ∀ x ∈ items, Layered.valid w x)
    (ok : Weighed.decorate h lim items flags = some edited) :
    edited.length = items.length ∧ ∀ x ∈ edited, Layered.valid w x ∧ Bytes x.2.2 := by
  obtain ⟨cs,p,t⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨xs,b,e⟩ := Option.bind_eq_some_iff.mp t
  cases e
  exact ⟨(StoredGraph.shape _ _).1,
    StoredGraph.preserve p b v _ (StoredGraph.supplied _ _)⟩

theorem written (fit : Layered.fits w z rs items) (ok : Normal.read h lim items rs = some ys)
    (mode : cache = true → idx = true)
    (e : Weighed.write h lim idx crc cache items rs = some raw) : Bytes raw := by
  obtain ⟨out,p,q,_,hi,_⟩ := Weighed.internal (crc:=crc) fit ok mode
  rw [e] at q
  rw [Option.some.inj q]
  have g := (Normal.successful ok).1
  have fit' := Normal.fits (Normal.available g) (Normal.outputLegal (cache:=cache) g fit)
  rw [← Weighed.canonical] at fit'
  obtain ⟨_,a,_,_,_,_,_,_,v⟩ := fit'
  obtain ⟨len,valid⟩ := decorated v p
  unfold Normal.emit
  simp only [Normal.width,len]
  exact envelope a hi valid

theorem output (v : Valid h lim idx crc cache f) : Bytes f.output := by
  obtain ⟨d,q,ok⟩ := v
  obtain ⟨r,mode,nd⟩ := Entry.admission ok
  obtain ⟨a,b⟩ := (Entry.exact d r mode nd).mp ok
  exact written q.fit q.read mode ((Output.matchesIff q.read a).mp b)

theorem narrow (d : Bytes bs) : (bs.map UInt8.ofNat).map UInt8.toNat = bs := by
  rw [List.map_map]
  exact List.map_congr_left (g:=id) (fun x hx => by
    simp [Nat.mod_eq_of_lt (d x hx)]) |>.trans (List.map_id _)

def wire (fs : List Frame) := (fs.flatMap Frame.output).map UInt8.ofNat

theorem joined (vs : ∀ x ∈ fs, Valid h lim idx crc cache x) :
    Bytes (fs.flatMap Frame.output) := by
  intro i hi
  obtain ⟨x,hx,e⟩ := List.mem_flatMap.mp hi
  exact output (vs x hx) _ e

theorem exactWire (vs : ∀ x ∈ fs, Valid h lim idx crc cache x) :
    (wire fs).map UInt8.toNat = fs.flatMap Frame.output := narrow (joined vs)

theorem frameLimit (v : Valid h lim idx crc cache f) :
    f.output.length < 2^41 := by
  have e := narrow (output v)
  obtain ⟨d,_,p⟩ := v
  obtain ⟨_,_,_,_,_,_,_,⟨_,_,load⟩,_⟩ := Entry.result d p
  have t := load false
  rw [← e] at t
  simpa only [List.length_map] using Prefixes.budget t

theorem bound (vs : ∀ x ∈ fs, Valid h lim idx crc cache x) :
    (wire fs).length ≤ fs.length * (2^41-1) := by
  simp only [wire,List.length_map]
  induction fs with
  | nil => simp
  | cons x xs ih =>
    have a := frameLimit (vs x (by simp))
    have b := ih (fun y hy => vs y (by simp [hy]))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem semantic (data : Bytes bs) (ok : FramesRun.scan (decode h lim idx crc cache) n bs = some (fs,rest))
    (tail : List Nat) :
    Prefixes.readMany h lim n ((wire fs).map UInt8.toNat ++ tail) =
      Prefixes.readMany h lim n (bytes fs ++ tail) := by
  have vs := (FramesRun.recover data ok).2.2
  rw [exactWire vs]
  exact FramesRun.roundtrip data ok (fun x hx => output (vs x hx)) _

def values (fs : List Frame) := fs.map fun x => (x.view.values,x.view.plain)

theorem read (vs : ∀ x ∈ fs, Valid h lim idx crc cache x) (tail : List Nat) :
    Prefixes.readMany h lim fs.length ((wire fs).map UInt8.toNat ++ tail) =
      (values fs,tail) := by
  rw [exactWire vs]
  have a := Prefixes.batch (FramesRun.destinations vs (fun x hx => output (vs x hx))) false tail
  simpa [FramesRun.packets,Prefixes.pieces,List.flatMap_map,Function.comp_def,values] using a

theorem append (xs ys : List Frame) : wire (xs ++ ys) = wire xs ++ wire ys := by
  simp [wire]

theorem resume (xs ys : List Frame) (data : Bytes bs)
    (ok : FramesRun.scan (decode h lim idx crc cache) n bs = some (xs ++ ys,rest))
    (tail : List Nat) :
    Prefixes.readMany h lim xs.length ((wire (xs ++ ys)).map UInt8.toNat ++ tail) =
      (values xs,(wire ys).map UInt8.toNat ++ tail) ∧
    Prefixes.readMany h lim ys.length ((wire ys).map UInt8.toNat ++ tail) = (values ys,tail) := by
  have vs := (FramesRun.recover data ok).2.2
  rw [append,List.map_append,List.append_assoc]
  exact ⟨read (fun x hx => vs x (by simp [hx])) _,read (fun x hx => vs x (by simp [hx])) _⟩

theorem lastCut {k : Nat} (vs : ∀ x ∈ fs, Valid h lim idx crc cache x)
    (v : Valid h lim idx crc cache f) (lt : k < f.output.length) (extra : Nat) :
    let tail := ((f.output.map UInt8.ofNat).take k).map UInt8.toNat
    Prefixes.readMany h lim (fs.length+(extra+1)) ((wire fs).map UInt8.toNat ++ tail) =
      (values fs,tail) := by
  have e := narrow (output v)
  obtain ⟨d,_,p⟩ := v
  obtain ⟨_,_,_,_,_,_,_,_,c⟩ := Entry.result d p
  rw [← e] at c
  have a := Prefixes.lastCut (FramesRun.destinations vs (fun x hx => output (vs x hx)))
    false c (n:=k) (by simpa using lt) extra
  rw [exactWire vs]
  simpa [FramesRun.packets,Prefixes.pieces,List.flatMap_map,Function.comp_def,values] using a

theorem result {src : List UInt8}
    (ok : FramesRun.scan (decode h lim idx crc cache) n (src.map UInt8.toNat) = some (fs,rest)) :
    fs.length = n ∧ (wire fs).length ≤ n * (2^41-1) ∧
    (wire fs).map UInt8.toNat = fs.flatMap Frame.output ∧
    ∀ tail : List UInt8, Prefixes.readMany h lim n ((wire fs ++ tail).map UInt8.toNat) =
      (values fs,tail.map UInt8.toNat) := by
  obtain ⟨rfl,_,vs⟩ := FramesRun.recover (Prefixes.bytes _) ok
  refine ⟨rfl,bound vs,exactWire vs,?_⟩
  intro tail
  rw [List.map_append]
  exact read vs _
end Cells.Octets
#print axioms Cells.Octets.row
#print axioms Cells.Octets.envelope
#print axioms Cells.Octets.decorated
#print axioms Cells.Octets.written
#print axioms Cells.Octets.output
#print axioms Cells.Octets.narrow
#print axioms Cells.Octets.joined
#print axioms Cells.Octets.exactWire
#print axioms Cells.Octets.frameLimit
#print axioms Cells.Octets.bound
#print axioms Cells.Octets.semantic
#print axioms Cells.Octets.read
#print axioms Cells.Octets.append
#print axioms Cells.Octets.resume
#print axioms Cells.Octets.lastCut
#print axioms Cells.Octets.result


namespace Cells.Windows
open Inverse (Bytes)
open Boundary (Reader load)
open FramesRun (Frame Valid)

variable {h : Roots.Hash} {lim w z n : Nat} {idx crc cache : Bool}
    {bs : List Nat} {ys : List Union.Child} {f : Frame}

def slice (buf : List Nat) (start count : Nat) := (buf.drop start).take count

theorem short (before after : List Nat) (lt : n < bs.length) :
    slice (before ++ bs ++ after) before.length n = bs.take n := by
  simp [slice,List.append_assoc,List.take_append_of_le_length (Nat.le_of_lt lt)]

theorem long (before after : List Nat) (le : bs.length ≤ n) :
    slice (before ++ bs ++ after) before.length n = bs ++ after.take (n-bs.length) := by
  simp [slice,List.append_assoc,List.take_append,List.take_of_length_le le]

theorem reject (d : Bytes bs) (ok : Layered.load h false lim idx crc cache w z bs = some ys)
    (before after : List Nat) (lt : n < bs.length) (reader : Reader) :
    load h lim reader idx crc cache w z (slice (before ++ bs ++ after) before.length n) = none := by
  have u := Octets.narrow d
  have t := ok
  rw [← u] at t
  have p := Prefixes.truncated (n:=n) t (by simpa using lt) reader h lim cache
  rwa [List.map_take,u,← short before after lt] at p

theorem stream (d : Bytes bs) (ok : Layered.load h false lim idx crc cache w z bs = some ys)
    (before after : List Nat) (k : Nat) :
    load h lim .stream idx crc cache w z (slice (before ++ bs ++ after) before.length k) =
      if bs.length ≤ k then some ys else none := by
  split
  next a =>
    rw [long before after a]
    exact (Boundary.sequential d ok).1
  next a => exact reject d ok before after (by omega) _

theorem strict (d : Bytes bs) (ok : Layered.load h false lim idx crc cache w z bs = some ys)
    (before after : List Nat) (k : Nat) :
    load h lim .storage idx crc cache w z (slice (before ++ bs ++ after) before.length k) =
      if min k (bs.length+after.length) = bs.length then some ys else none := by
  by_cases a : bs.length ≤ k
  · rw [long before after a,Boundary.strict d ok]
    have eq : after.take (k-bs.length) = [] ↔ min k (bs.length+after.length) = bs.length := by
      rw [← List.length_eq_zero_iff,List.length_take]
      omega
    simp only [eq]
  · rw [reject d ok before after (by omega),ite_eq_right (by omega)]

theorem memory (d : Bytes bs) (ok : Layered.load h false lim idx crc cache w z bs = some ys)
    (before after : List Nat) (k : Nat) :
    let part := slice (before ++ bs ++ after) before.length k
    load h lim .memory idx crc cache w z part =
      if bs.length ≤ k ∧ (!crc || Boundary.crcOk part) = true then some ys else none := by
  dsimp only
  by_cases a : bs.length ≤ k
  · rw [long before after a,Boundary.whole d ok]
    simp [a]
  · rw [reject d ok before after (by omega),ite_eq_right (by simp [a])]

theorem unanimous (d : Bytes bs) (ok : Layered.load h false lim idx crc cache w z bs = some ys)
    (before after : List Nat) (k : Nat) :
    (∀ reader, load h lim reader idx crc cache w z
      (slice (before ++ bs ++ after) before.length k) = some ys) ↔
      min k (bs.length+after.length) = bs.length := by
  constructor
  · intro all
    specialize all .storage
    rw [strict d ok] at all
    split at all <;> simp_all
  intro e reader
  have le : bs.length ≤ k := by omega
  rw [long before after le]
  apply (Boundary.unanimous d ok).mpr _ reader
  rw [← List.length_eq_zero_iff,List.length_take]
  omega

theorem exactRequest (d : Bytes bs) (ok : Layered.load h false lim idx crc cache w z bs = some ys)
    (before after : List Nat) (nonempty : after ≠ []) (k : Nat) :
    (∀ reader, load h lim reader idx crc cache w z
      (slice (before ++ bs ++ after) before.length k) = some ys) ↔ k = bs.length := by
  rw [unanimous d ok]
  have := List.length_pos_iff.mpr nonempty
  omega

theorem generated (v : Valid h lim idx crc cache f) :
    ∃ u off, ∀ before after k,
      (∀ reader, load h lim reader idx crc cache u off
        (slice (before ++ f.output ++ after) before.length k) = some f.view.values) ↔
        min k (f.output.length+after.length) = f.output.length := by
  have bytes := Octets.output v
  obtain ⟨d,_,p⟩ := v
  obtain ⟨_,_,_,_,_,_,_,⟨u,off,both⟩,_⟩ := Entry.result d p
  exact ⟨u,off,unanimous bytes (both false)⟩

open Octets (wire)

theorem nonempty (v : Valid h lim idx crc cache f) : 0 < f.output.length := by
  have bytes := Octets.output v
  obtain ⟨d,_,p⟩ := v
  obtain ⟨_,_,_,_,_,_,_,⟨u,off,both⟩,_⟩ := Entry.result d p
  obtain ⟨rs,items,parse,_⟩ := Normal.source bytes (both false)
  rw [← Layered.exactFrame _ _ _ _ _ _ _ _ parse,Prefixes.size]
  omega

theorem remaining {xs : List Frame} (vs : ∀ x ∈ xs, Valid h lim idx crc cache x) :
    (wire xs).length = 0 ↔ xs = [] := by
  cases xs with
  | nil => simp [wire]
  | cons x xs =>
    have a := nonempty (vs x (by simp))
    simp only [wire,List.length_map,List.flatMap_cons,List.length_append]
    simp [Nat.ne_of_gt a]

theorem split (xs ys : List Frame) (v : Valid h lim idx crc cache f) :
    (wire (xs ++ f::ys)).map UInt8.toNat =
      (wire xs).map UInt8.toNat ++ f.output ++ (wire ys).map UInt8.toNat := by
  rw [Octets.append,List.map_append]
  simp only [wire,List.flatMap_cons,List.map_append,Octets.narrow (Octets.output v),
    List.append_assoc]

theorem extract (xs ys : List Frame) (v : Valid h lim idx crc cache f) :
    slice ((wire (xs ++ f::ys)).map UInt8.toNat) (wire xs).length f.output.length = f.output := by
  rw [split xs ys v]
  simp [slice,List.append_assoc]

theorem atFrame (xs ys : List Frame) (v : Valid h lim idx crc cache f)
    (vs : ∀ x ∈ ys, Valid h lim idx crc cache x) :
    ∃ u off, ∀ k,
      (∀ reader, load h lim reader idx crc cache u off
        (slice ((wire (xs ++ f::ys)).map UInt8.toNat) (wire xs).length k) = some f.view.values) ↔
      if ys = [] then f.output.length ≤ k else k = f.output.length := by
  obtain ⟨u,off,all⟩ := generated v
  refine ⟨u,off,fun k => ?_⟩
  rw [split xs ys v]
  have step := all ((wire xs).map UInt8.toNat) ((wire ys).map UInt8.toNat) k
  rw [List.length_map,List.length_map] at step
  rw [step]
  have e := remaining vs
  split
  next eq => rw [e.mpr eq]; omega
  next ne => have nz := mt e.mp ne; omega

theorem result {xs ys : List Frame} {rest : List Nat} {src : List UInt8}
    (ok : FramesRun.scan (FramesRun.decode h lim idx crc cache) n (src.map UInt8.toNat) =
      some (xs ++ f::ys,rest)) :
    slice ((wire (xs ++ f::ys)).map UInt8.toNat) (wire xs).length f.output.length = f.output ∧
    ∃ u off, ∀ k,
      (∀ reader, load h lim reader idx crc cache u off
        (slice ((wire (xs ++ f::ys)).map UInt8.toNat) (wire xs).length k) = some f.view.values) ↔
      if ys = [] then f.output.length ≤ k else k = f.output.length := by
  have vs := (FramesRun.recover (Prefixes.bytes _) ok).2.2
  have v := vs f (by simp)
  exact ⟨extract xs ys v,atFrame xs ys v (fun x hx => vs x (by simp [hx]))⟩
end Cells.Windows
#print axioms Cells.Windows.short
#print axioms Cells.Windows.long
#print axioms Cells.Windows.reject
#print axioms Cells.Windows.stream
#print axioms Cells.Windows.strict
#print axioms Cells.Windows.memory
#print axioms Cells.Windows.unanimous
#print axioms Cells.Windows.exactRequest
#print axioms Cells.Windows.generated
#print axioms Cells.Windows.nonempty
#print axioms Cells.Windows.remaining
#print axioms Cells.Windows.split
#print axioms Cells.Windows.extract
#print axioms Cells.Windows.atFrame
#print axioms Cells.Windows.result


namespace Cells.Charges

inductive Call where
  | step
  | workspace (bytes : Nat)
  deriving BEq, Repr

def steps : List Call → Nat
  | [] => 0
  | .step::xs => 1 + steps xs
  | .workspace _::xs => steps xs

def space : List Call → Nat
  | [] => 0
  | .step::xs => space xs
  | .workspace k::xs => k + space xs

def run (s b : Nat) : List Call → Option (Nat × Nat)
  | [] => some (s,b)
  | .step::xs => if 1 ≤ s then run (s-1) b xs else none
  | .workspace k::xs => if k ≤ b then run s (b-k) xs else none

variable {s b i j : Nat} {xs ys : List Call}

theorem execute (s b : Nat) (xs : List Call) :
    run s b xs = if steps xs ≤ s ∧ space xs ≤ b then some (s-steps xs,b-space xs) else none := by
  induction xs generalizing s b with
  | nil => simp [run,steps,space]
  | cons x xs ih =>
    cases x <;> rw [run] <;> split <;> simp [steps,space,ih] <;> grind

theorem admitted :
    run s b xs = some (i,j) ↔ s = steps xs + i ∧ b = space xs + j := by
  rw [execute]
  split <;> simp <;> omega

theorem refused :
    run s b xs = none ↔ s < steps xs ∨ b < space xs := by
  rw [execute]
  split <;> simp <;> omega

theorem tight (xs : List Call) : run (steps xs) (space xs) xs = some (0,0) :=
  admitted.mpr (by simp)

theorem append (s b : Nat) (xs ys : List Call) :
    run s b (xs ++ ys) = (run s b xs).bind (fun p => run p.1 p.2 ys) := by
  induction xs generalizing s b with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.cons_append,run] <;> split <;> simp [ih]

theorem stepCut (xs ys : List Call) (b : Nat) (ok : space xs ≤ b) :
    run (steps xs) b xs = some (0,b-space xs) ∧
    run (steps xs) b (xs ++ .step::ys) = none := by
  have e := (admitted (s:=steps xs) (b:=b) (xs:=xs) (i:=0) (j:=b-space xs)).mpr (by omega)
  exact ⟨e,by rw [append,e];rfl⟩

theorem workspaceCut (xs ys : List Call) (s k : Nat) (ok : steps xs ≤ s) (pos : 0 < k) :
    run s (space xs + k - 1) xs = some (s-steps xs,k-1) ∧
    run s (space xs + k - 1) (xs ++ .workspace k::ys) = none := by
  have e := (admitted (s:=s) (b:=space xs+k-1) (xs:=xs) (i:=s-steps xs) (j:=k-1)).mpr (by omega)
  refine ⟨e,?_⟩
  rw [append,e]
  simp [run,show ¬ k ≤ k-1 by omega]

def read (h : Roots.Hash) (lim n s b : Nat) (src : List UInt8) (xs : List Call) := do
  let balance ← run s b xs
  let decoded ← FramesRun.scan (FramesRun.decode h lim true true true) n (src.map UInt8.toNat)
  return (balance,decoded)

theorem accepted {h : Roots.Hash} {lim n : Nat} {src : List UInt8} {fs : List FramesRun.Frame}
    {tail : List Nat} :
    read h lim n s b src xs = some ((i,j),fs,tail) ↔
      s = steps xs + i ∧ b = space xs + j ∧ fs.length = n ∧
      src.map UInt8.toNat = FramesRun.bytes fs ++ tail ∧
      ∀ f ∈ fs, FramesRun.Valid h lim true true true f := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  rw [← FramesRun.exact (Prefixes.bytes _)]
  constructor
  · rintro ⟨⟨a,c⟩,p,⟨f,t⟩,q,⟨rfl,rfl⟩,rfl,rfl⟩
    exact ⟨(admitted.mp p).1,(admitted.mp p).2,q⟩
  · rintro ⟨u,v,q⟩
    exact ⟨_,admitted.mpr ⟨u,v⟩,_,q,rfl,rfl⟩
end Cells.Charges
#print axioms Cells.Charges.execute
#print axioms Cells.Charges.admitted
#print axioms Cells.Charges.refused
#print axioms Cells.Charges.tight
#print axioms Cells.Charges.append
#print axioms Cells.Charges.stepCut
#print axioms Cells.Charges.workspaceCut
#print axioms Cells.Charges.accepted


namespace Cells.Charges

open Call
open Layered (Item)

def ticks (n : Nat) := List.replicate n Call.step

def probes (i : Nat) : List Nat → Nat
  | [] => 0
  | r::rs => 1 + if i = r then 0 else probes i rs

def cellSteps (roots : List Nat) (p : Item × Nat) :=
  let x := p.1
  let r := x.1.refs.length
  let levels := Levels.count x.2.1
  let later := if x.1.special && r == 0 then 0 else levels
  let fields := x.2.2.length
  let size := x.1.payload.length
  let search := if fields == 0 then 0 else probes p.2 roots
  1 + search + r + (11 + size + 34*r + 63)/64 + later*((43 + 34*r + 63)/64) +
    (2 + fields + size + 63)/64

def rows (rs : List Nat) (ps : List (Item × Nat)) :=
  ps.flatMap fun p => ticks (cellSteps rs p) ++ [workspace 1024]

def schedule (crc cache : Bool) (len : Nat) (rs : List Nat) (items : List Item) :=
  let n := items.length
  let r := rs.length
  [step,workspace (4*r)] ++ ticks r ++ ticks (if crc then (len+63)/64 else 0) ++
  [workspace (8*n)] ++ ticks n ++ [workspace (8*n)] ++
  (if cache then [workspace n] ++ ticks (2*n) else []) ++
  rows rs items.zipIdx.reverse ++ [workspace (8*r)] ++ ticks r

def allocation (cache : Bool) (r n : Nat) := 12*r + 1040*n + if cache then n else 0

theorem probesBound (i : Nat) (xs : List Nat) : probes i xs ≤ xs.length := by
  induction xs with
  | nil => simp [probes]
  | cons x xs ih => rw [probes,List.length_cons]; split <;> omega

theorem probesMiss (i : Nat) (xs : List Nat) (h : i ∉ xs) : probes i xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at h
    simp [probes,h.1,ih h.2,Nat.add_comm]

theorem spaceAppend (xs ys : List Call) : space (xs ++ ys) = space xs + space ys := by
  induction xs with
  | nil => simp [space]
  | cons x xs ih => cases x <;> simp [space,ih,Nat.add_assoc]

theorem stepsAppend (xs ys : List Call) : steps (xs ++ ys) = steps xs + steps ys := by
  induction xs with
  | nil => simp [steps]
  | cons x xs ih => cases x <;> simp [steps,ih,Nat.add_assoc]

theorem tickCosts (n : Nat) : space (ticks n) = 0 ∧ steps (ticks n) = n := by
  induction n with
  | zero => simp [ticks,space,steps]
  | succ n ih =>
    unfold ticks at *
    simp [List.replicate_succ,space,steps,ih,Nat.add_comm]

theorem rowCosts (rs : List Nat) (ps : List (Item × Nat)) :
    space (rows rs ps) = 1024 * ps.length ∧ steps (rows rs ps) = (ps.map (cellSteps rs)).sum := by
  induction ps with
  | nil => simp [rows,space,steps]
  | cons p ps ih =>
    unfold rows at *
    simp only [List.flatMap_cons,spaceAppend,stepsAppend,List.map_cons,List.sum_cons,
      (tickCosts _).1,(tickCosts _).2,space,steps,ih.1,ih.2,List.length_cons,Nat.mul_succ]
    omega

theorem totalSpace (crc cache : Bool) (len : Nat) (rs : List Nat) (items : List Item) :
    space (schedule crc cache len rs items) = allocation cache rs.length items.length := by
  cases cache <;> simp only [schedule,allocation,spaceAppend,(tickCosts _).1,
    (rowCosts _ _).1,space,List.length_reverse,List.length_zipIdx,Bool.false_eq_true,
    ↓reduceIte] <;> omega

def work (crc cache : Bool) (len : Nat) (rs : List Nat) (items : List Item) :=
  1 + 2*rs.length + items.length + (if crc then (len+63)/64 else 0) +
    (if cache then 2*items.length else 0) +
    (items.zipIdx.reverse.map (cellSteps rs)).sum

theorem totalSteps (crc cache : Bool) (len : Nat) (rs : List Nat) (items : List Item) :
    steps (schedule crc cache len rs items) = work crc cache len rs items := by
  cases cache <;> simp only [schedule,work,stepsAppend,(tickCosts _).2,
    (rowCosts _ _).2,steps,Bool.false_eq_true,↓reduceIte] <;> omega

def costs (f : FramesRun.Frame) :=
  schedule f.view.head.crc f.view.head.cache f.input.length f.view.roots f.view.items

def billed (h : Roots.Hash) (lim n s b : Nat) (src : List UInt8) := do
  let (fs,rest) ← FramesRun.scan (FramesRun.decode h lim true true true) n (src.map UInt8.toNat)
  let balance ← run s b (fs.flatMap costs)
  return (balance,fs,rest)

theorem costList (fs : List FramesRun.Frame) :
    space (fs.flatMap costs) =
      (fs.map fun f => allocation f.view.head.cache f.view.roots.length f.view.items.length).sum ∧
    steps (fs.flatMap costs) =
      (fs.map fun f => work f.view.head.crc f.view.head.cache f.input.length f.view.roots f.view.items).sum := by
  induction fs with
  | nil => simp [space,steps]
  | cons f fs ih =>
    simp only [List.flatMap_cons,spaceAppend,stepsAppend,List.map_cons,List.sum_cons,ih.1,ih.2]
    simp [costs,totalSteps,totalSpace]

variable {h : Roots.Hash} {lim n s b i j : Nat} {src : List UInt8} {fs : List FramesRun.Frame}
    {tail : List Nat}

theorem selected :
    billed h lim n s b src = some ((i,j),fs,tail) ↔
    read h lim n s b src (fs.flatMap costs) = some ((i,j),fs,tail) := by
  simp only [billed,read,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨f,t⟩,p,⟨a,c⟩,q,⟨rfl,rfl⟩,rfl,rfl⟩
    exact ⟨_,q,_,p,rfl,rfl⟩
  · rintro ⟨⟨a,c⟩,q,⟨f,t⟩,p,⟨rfl,rfl⟩,rfl,rfl⟩
    exact ⟨_,p,_,q,rfl,rfl,rfl⟩

theorem precise :
    billed h lim n s b src = some ((i,j),fs,tail) ↔
    s = (fs.map fun f => work f.view.head.crc f.view.head.cache f.input.length f.view.roots f.view.items).sum + i ∧
    b = (fs.map fun f => allocation f.view.head.cache f.view.roots.length f.view.items.length).sum + j ∧
    fs.length = n ∧ src.map UInt8.toNat = FramesRun.bytes fs ++ tail ∧
      ∀ f ∈ fs, FramesRun.Valid h lim true true true f := by
  rw [selected,accepted,(costList fs).1,(costList fs).2]
end Cells.Charges
#print axioms Cells.Charges.probesBound
#print axioms Cells.Charges.probesMiss
#print axioms Cells.Charges.spaceAppend
#print axioms Cells.Charges.stepsAppend
#print axioms Cells.Charges.tickCosts
#print axioms Cells.Charges.rowCosts
#print axioms Cells.Charges.totalSpace
#print axioms Cells.Charges.totalSteps
#print axioms Cells.Charges.costList
#print axioms Cells.Charges.selected
#print axioms Cells.Charges.precise


namespace Cells.History

open Charges

inductive Event where
  | pay (x : Call)
  | check (cells bytes : Nat)

structure Balance where
  fuel : Nat
  bytes : Nat
  cells : Nat
  deriving DecidableEq, Repr

def advance (u : Balance) : Event → Option Balance
  | .pay .step => if 1 ≤ u.fuel then some {u with fuel := u.fuel-1} else none
  | .pay (.workspace k) => if k ≤ u.bytes then some {u with bytes := u.bytes-k} else none
  | .check n k => if n ≤ u.cells ∧ k ≤ u.bytes then some u else none

inductive Outcome where
  | ready (balance : Balance)
  | stopped (balance : Balance) (reason : Event)

def applyOne : Outcome → Event → Outcome
  | .stopped u reason, _ => .stopped u reason
  | .ready u, x => match advance u x with
    | none => .stopped u x
    | some v => .ready v

def process (u : Outcome) (xs : List Event) := xs.foldl applyOne u

variable {u v : Balance} {x : Event} {xs ys : List Event}

theorem join (a : Outcome) (p q : List Event) :
    process a (p ++ q) = process (process a p) q := List.foldl_append

theorem locked (u : Balance) (x : Event) (ys : List Event) :
    process (.stopped u x) ys = .stopped u x := by
  induction ys with
  | nil => rfl
  | cons y ys ih => exact ih

theorem first (ok : process (.ready u) xs = .ready v) (no : advance v x = none) :
    process (.ready u) (xs ++ x::ys) = .stopped v x := by
  rw [join,ok]
  simp only [process,List.foldl_cons,applyOne,no]
  exact locked _ _ _

theorem explain :
    process (.ready u) xs = .stopped v x ↔
    ∃ p q, xs = p ++ x::q ∧ process (.ready u) p = .ready v ∧ advance v x = none := by
  refine ⟨?_,by rintro ⟨p,q,rfl,h,k⟩; exact first h k⟩
  induction xs generalizing u with
  | nil => simp [process]
  | cons y ys ih =>
    intro h
    cases e : advance u y with
    | none =>
      have f : process (.ready u) (y::ys) = .stopped u y := first (xs:=[]) rfl e
      rw [f] at h
      cases h
      exact ⟨[],ys,rfl,rfl,e⟩
    | some w =>
      have eq : applyOne (.ready u) y = .ready w := by simp [applyOne,e]
      change process (applyOne (.ready u) y) ys = _ at h
      rw [eq] at h
      obtain ⟨p,q,rfl,a,b⟩ := ih h
      refine ⟨y::p,q,rfl,?_,b⟩
      change process (applyOne (.ready u) y) p = _
      rw [eq,a]

def payments (xs : List Call) := xs.map Event.pay

theorem debit (u v : Balance) (cs : List Call) :
    process (.ready u) (payments cs) = .ready v ↔
    u.fuel = steps cs + v.fuel ∧ u.bytes = space cs + v.bytes ∧ u.cells = v.cells := by
  induction cs generalizing u with
  | nil => cases u; cases v; simp [payments,process,steps,space]
  | cons c cs ih =>
    change process (applyOne (.ready u) (.pay c)) (payments cs) = _ ↔ _
    cases c with
    | step =>
      by_cases h : 1 ≤ u.fuel <;> simp [applyOne,advance,h,locked,ih,steps,space] <;> omega
    | workspace k =>
      by_cases h : k ≤ u.bytes <;> simp [applyOne,advance,h,locked,ih,steps,space] <;> omega

theorem consCheck (n k : Nat) :
    process (.ready u) (.check n k::xs) = .ready v ↔
    n ≤ u.cells ∧ k ≤ u.bytes ∧ process (.ready u) xs = .ready v := by
  change process (applyOne (.ready u) (.check n k)) xs = _ ↔ _
  by_cases h : n ≤ u.cells ∧ k ≤ u.bytes
  · simp [applyOne,advance,h]
  · simp [applyOne,advance,h,locked]; omega

theorem sequence :
    process (.ready u) (xs ++ ys) = .ready v ↔
    ∃ w, process (.ready u) xs = .ready w ∧ process (.ready w) ys = .ready v := by
  rw [join]
  cases process (.ready u) xs <;> simp [locked]

def header (r : Nat) := [Call.step,Call.workspace (4*r)] ++ ticks r

def request (n k r : Nat) (cs : List Call) :=
  payments (header r) ++ .check n k :: payments (cs ++ [.workspace 32,.step])

theorem headCost (r : Nat) : steps (header r) = 1+r ∧ space (header r) = 4*r := by
  simp [header,steps,space,(tickCosts r).1,(tickCosts r).2]

theorem frontier (n k r : Nat) (cs : List Call) :
    process (.ready u) (request n k r cs) = .ready v ↔
    u.fuel = 1+r+steps cs+1+v.fuel ∧ u.bytes = 4*r+space cs+32+v.bytes ∧
    n ≤ u.cells ∧ u.cells = v.cells ∧ 4*r+k ≤ u.bytes := by
  simp only [request,sequence,debit,consCheck,(headCost r).1,(headCost r).2,
    stepsAppend,spaceAppend,steps,space]
  constructor
  · rintro ⟨w,⟨a,b,c⟩,d,e,f,g,h⟩
    omega
  · intro h
    refine ⟨⟨steps cs+1+v.fuel,space cs+32+v.bytes,v.cells⟩,?_⟩
    simp only
    simp <;> omega

theorem reused (n k probes : Nat) (cs : List Call) :
    process (.ready u) (request n k 1 cs ++ payments (ticks probes)) = .ready v ↔
    u.fuel = steps cs+3+probes+v.fuel ∧ u.bytes = space cs+36+v.bytes ∧
    n ≤ u.cells ∧ u.cells = v.cells ∧ 4+k ≤ u.bytes := by
  simp only [sequence,frontier,debit,(tickCosts probes).1,(tickCosts probes).2]
  constructor
  · rintro ⟨w,⟨a,b,c,d,e⟩,f,g,h⟩
    omega
  · intro h
    refine ⟨⟨probes+v.fuel,v.bytes,v.cells⟩,?_⟩
    simp <;> omega

theorem reuseBounds {n k probes distinct : Nat} {cs : List Call}
    (lo : 1 ≤ probes) (hi : probes ≤ distinct)
    (ok : process (.ready u) (request n k 1 cs ++ payments (ticks probes)) = .ready v) :
    steps cs + 4 ≤ u.fuel-v.fuel ∧ u.fuel-v.fuel ≤ steps cs+3+distinct ∧
    u.bytes-v.bytes = space cs+36 ∧ u.cells = v.cells := by
  rw [reused] at ok
  omega

def beginGraph (f : FramesRun.Frame) :=
  request f.view.head.n f.view.head.data f.view.head.roots.length (costs f)

theorem frame (f : FramesRun.Frame) :
    process (.ready u) (beginGraph f) = .ready v ↔
    u.fuel = 1+f.view.head.roots.length+
      work f.view.head.crc f.view.head.cache f.input.length f.view.roots f.view.items+1+v.fuel ∧
    u.bytes = 4*f.view.head.roots.length+
      allocation f.view.head.cache f.view.roots.length f.view.items.length+32+v.bytes ∧
    f.view.head.n ≤ u.cells ∧ u.cells = v.cells ∧
    4*f.view.head.roots.length+f.view.head.data ≤ u.bytes := by
  rw [beginGraph,frontier,costs,totalSteps,totalSpace]

theorem rejected (f : FramesRun.Frame) :
    (∃ w x, process (.ready u) (beginGraph f) = .stopped w x) ↔
    u.fuel < 1+f.view.head.roots.length+steps (costs f)+1 ∨
    u.bytes < 4*f.view.head.roots.length+space (costs f)+32 ∨
    u.cells < f.view.head.n ∨ u.bytes < 4*f.view.head.roots.length+f.view.head.data := by
  have either : (∃ w x, process (.ready u) (beginGraph f) = .stopped w x) ↔
      ¬ ∃ w, process (.ready u) (beginGraph f) = .ready w := by
    cases process (.ready u) (beginGraph f) <;> simp
  rw [either]
  simp only [beginGraph,frontier]
  constructor
  · intro h
    apply Classical.byContradiction
    intro ne
    exact h ⟨⟨u.fuel-(1+f.view.head.roots.length+steps (costs f)+1),
      u.bytes-(4*f.view.head.roots.length+space (costs f)+32),u.cells⟩,by simp <;> omega⟩
  · rintro h ⟨w,a,b,c,d,e⟩
    omega
end Cells.History
#print axioms Cells.History.join
#print axioms Cells.History.locked
#print axioms Cells.History.first
#print axioms Cells.History.explain
#print axioms Cells.History.debit
#print axioms Cells.History.consCheck
#print axioms Cells.History.sequence
#print axioms Cells.History.headCost
#print axioms Cells.History.frontier
#print axioms Cells.History.reused
#print axioms Cells.History.reuseBounds
#print axioms Cells.History.frame
#print axioms Cells.History.rejected


namespace Cells.Traversal

structure Node where
  tag : List Nat
  bytes : Nat
  refs : List Nat

structure Visit where
  index : Nat
  fresh : Bool
  slots : Nat
  waiting : Nat
  deriving Repr

abbrev Seen := List (List Nat)

def walk (nodes : List Node) : Nat → List Nat → Seen → Option (List Visit × Seen)
  | _, [], seen => some ([],seen)
  | 0, _::_, _ => none
  | fuel+1, i::rest, seen => do
    let x ← nodes[i]?
    let fresh := !seen.contains x.tag
    let next := if fresh then x.refs.reverse ++ rest else rest
    let keys := if fresh then x.tag::seen else seen
    let (tr,final) ← walk nodes fuel next keys
    return (⟨i,fresh,seen.length,rest.length⟩::tr,final)

def wellFormed (nodes : List Node) :=
  ∀ x ∈ nodes, x.refs.length ≤ 4 ∧ ∀ j ∈ x.refs, j < nodes.length

variable {nodes : List Node} {todo : List Nat} {seen : Seen} {fuel : Nat}

theorem smaller (k : List Nat) (keys : Seen) (rest : Seen)
    (mem : k ∈ keys) (absent : ¬ rest.contains k = true) :
    (keys.filter (fun a => !((k::rest).contains a))).length <
    (keys.filter (fun a => !(rest.contains a))).length := by
  induction keys with
  | nil => simp at mem
  | cons a keys ih =>
    by_cases e : a = k
    · subst a
      have le : (keys.filter (fun a => !((k::rest).contains a))).length ≤
          (keys.filter (fun a => !(rest.contains a))).length := by
        have eq : keys.filter (fun a => !((k::rest).contains a)) =
            (keys.filter (fun a => !(rest.contains a))).filter (fun a => !decide (a = k)) := by
          rw [List.filter_filter]
          congr 1
          funext b
          simp
        rw [eq]
        exact List.length_filter_le _ _
      simp at absent le
      simp [absent]
      omega
    · have hm : k ∈ keys := by simp [Ne.symm e] at mem; exact mem
      have h := ih hm
      simp at h
      simp [List.filter_cons,e]
      split <;> simp_all

theorem terminates (ok : wellFormed nodes)
    (valid : ∀ i ∈ todo, i < nodes.length)
    (enough : todo.length + 4*(nodes.map Node.tag |>.filter (fun k => !(seen.contains k))).length ≤ fuel) :
    ∃ tr final, walk nodes fuel todo seen = some (tr,final) := by
  induction fuel generalizing todo seen with
  | zero =>
    cases todo with
    | nil => exact ⟨[],seen,rfl⟩
    | cons => simp at enough
  | succ fuel ih =>
    cases todo with
    | nil => exact ⟨[],seen,rfl⟩
    | cons i rest =>
      have lt := valid i (by simp)
      let x := nodes[i]
      have mem : x ∈ nodes := List.getElem_mem lt
      have tail : ∀ j ∈ rest, j < nodes.length := fun j hj => valid j (by simp [hj])
      rw [walk,List.getElem?_eq_getElem lt]
      by_cases prior : seen.contains x.tag = true
      · simp only [List.length_cons] at enough
        obtain ⟨tr,final,e⟩ := ih (todo:=rest) (seen:=seen) tail (by omega)
        exact ⟨⟨i,false,seen.length,rest.length⟩::tr,final,by simp [x] at prior; simp [prior,e]⟩
      · have refs := ok x mem
        have all : ∀ j ∈ x.refs.reverse ++ rest, j < nodes.length := by
          intro j hj
          simp only [List.mem_append,List.mem_reverse] at hj
          exact hj.elim (refs.2 j) (tail j)
        have decrease : ((nodes.map Node.tag).filter (fun k => !((x.tag::seen).contains k))).length <
            ((nodes.map Node.tag).filter (fun k => !(seen.contains k))).length := by
          exact smaller x.tag _ _ (List.mem_map_of_mem mem) prior
        obtain ⟨tr,final,e⟩ := ih (todo:=x.refs.reverse ++ rest) (seen:=x.tag::seen) all (by
          simp only [List.length_cons,List.length_append,List.length_reverse] at enough ⊢
          omega)
        refine ⟨⟨i,true,seen.length,rest.length⟩::tr,final,?_⟩
        simp [x] at prior e
        simp [prior,e]

theorem bound (ok : wellFormed nodes)
    (valid : ∀ i ∈ todo, i < nodes.length) :
    ∃ tr final, walk nodes (todo.length+4*nodes.length) todo seen = some (tr,final) := by
  apply terminates ok valid
  have h := List.length_filter_le (fun a => !(seen.contains a)) (nodes.map Node.tag)
  rw [List.length_map] at h
  omega

def freshCount (tr : List Visit) := (tr.filter Visit.fresh).length

theorem accounts {tr : List Visit} {final : Seen} (nd : seen.Nodup)
    (done : walk nodes fuel todo seen = some (tr,final)) :
    final.Nodup ∧ final.length = seen.length + freshCount tr ∧ tr.length ≤ fuel ∧
    (∀ k ∈ seen, k ∈ final) := by
  induction fuel generalizing todo seen tr with
  | zero =>
    cases todo with
    | nil => simp [walk] at done; obtain ⟨rfl,rfl⟩ := done; simp [freshCount,nd]
    | cons => simp [walk] at done
  | succ fuel ih =>
    cases todo with
    | nil => simp [walk] at done; obtain ⟨rfl,rfl⟩ := done; simp [freshCount,nd]
    | cons i rest =>
      simp only [walk,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at done
      obtain ⟨x,hx,⟨ts,ks⟩,e,rfl,rfl⟩ := done
      by_cases h : x.tag ∈ seen
      · simp [h] at e
        obtain ⟨a,b,c,d⟩ := ih nd e
        simp [freshCount] at b
        simp [h,freshCount,a,b,c]
        exact d
      · simp [h] at e
        obtain ⟨a,b,c,d⟩ := ih (by simp [h,nd]) e
        simp [freshCount] at b
        simp [h,freshCount,a,b,c]
        exact ⟨by omega,fun k hk => d k (List.mem_cons_of_mem _ hk)⟩

def pendingBound (n : Nat) (tr : List Visit) :=
  ∀ v ∈ tr, v.waiting < n

theorem pending {tr : List Visit} {final : Seen} (ok : wellFormed nodes)
    (done : walk nodes fuel todo seen = some (tr,final)) :
    pendingBound (todo.length+4*(final.length-seen.length)) tr ∧ seen.length ≤ final.length := by
  induction fuel generalizing todo seen tr with
  | zero =>
    cases todo with
    | nil => simp [walk] at done; obtain ⟨rfl,rfl⟩ := done; simp [pendingBound]
    | cons => simp [walk] at done
  | succ fuel ih =>
    cases todo with
    | nil => simp [walk] at done; obtain ⟨rfl,rfl⟩ := done; simp [pendingBound]
    | cons i rest =>
      simp only [walk,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at done
      obtain ⟨x,hx,⟨ts,ks⟩,e,rfl,rfl⟩ := done
      have size := (ok x (List.mem_of_getElem? hx)).1
      obtain ⟨a,b⟩ := ih e
      simp only [pendingBound,List.mem_cons,List.length_cons] at a ⊢
      constructor
      · intro v hv
        rcases hv with rfl|tail
        · simp only; omega
        · have q := a v tail
          by_cases h : x.tag ∈ seen <;> simp [h] at q b <;> omega
      · by_cases h : x.tag ∈ seen <;> simp [h] at b <;> omega

def covered (nodes : List Node) (keys : Seen) (idx : Nat) :=
  ∃ x, nodes[idx]? = some x ∧ x.tag ∈ keys

theorem visits {tr : List Visit} {final : Seen} (nd : seen.Nodup)
    (done : walk nodes fuel todo seen = some (tr,final)) :
    (∀ i ∈ todo, covered nodes final i) ∧
    (∀ k ∈ final, k ∉ seen → ∃ x ∈ nodes, x.tag = k ∧ ∀ j ∈ x.refs, covered nodes final j) := by
  induction fuel generalizing todo seen tr with
  | zero =>
    cases todo with
    | nil => simp [walk] at done; obtain ⟨rfl,rfl⟩ := done; simp; grind
    | cons => simp [walk] at done
  | succ fuel ih =>
    cases todo with
    | nil => simp [walk] at done; obtain ⟨rfl,rfl⟩ := done; simp; grind
    | cons i rest =>
      simp only [walk,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at done
      obtain ⟨x,hx,⟨ts,ks⟩,e,rfl,rfl⟩ := done
      by_cases h : x.tag ∈ seen
      · simp [h] at e
        obtain ⟨a,b⟩ := ih nd e
        refine ⟨?_,b⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl|t
        · exact ⟨x,hx,(accounts nd e).2.2.2 _ h⟩
        exact a _ t
      · simp [h] at e
        have fresh : (x.tag::seen).Nodup := by simp [h,nd]
        obtain ⟨a,b⟩ := ih fresh e
        constructor
        · intro j hj
          rcases List.mem_cons.mp hj with rfl|t
          · exact ⟨x,hx,(accounts fresh e).2.2.2 _ (by simp)⟩
          exact a _ (List.mem_append_right _ t)
        · intro k hk absent
          by_cases eq : k = x.tag
          · exact ⟨x,List.mem_of_getElem? hx,eq.symm,fun j hj => a j (by simp [hj])⟩
          exact b k hk (by simp [eq,absent])

def closed (nodes : List Node) (keys : Seen) :=
  ∀ x ∈ nodes, x.tag ∈ keys → ∀ j ∈ x.refs, covered nodes keys j

def consistent (nodes : List Node) :=
  ∀ x ∈ nodes, ∀ y ∈ nodes, x.tag = y.tag → x.refs = y.refs

theorem closure {tr : List Visit} {final : Seen} (nd : seen.Nodup)
    (valid : closed nodes seen) (labels : consistent nodes)
    (done : walk nodes fuel todo seen = some (tr,final)) : closed nodes final := by
  intro x hx hk j hj
  by_cases h : x.tag ∈ seen
  · obtain ⟨y,hy,mem⟩ := valid x hx h j hj
    exact ⟨y,hy,(accounts nd done).2.2.2 _ mem⟩
  · obtain ⟨y,hy,e,refs⟩ := (visits nd done).2 x.tag hk h
    exact refs j (by rw [labels y hy x hx e]; exact hj)

theorem least {tr : List Visit} {final target : Seen}
    (valid : closed nodes target) (old : ∀ k ∈ seen, k ∈ target)
    (start : ∀ i ∈ todo, covered nodes target i)
    (done : walk nodes fuel todo seen = some (tr,final)) : ∀ k ∈ final, k ∈ target := by
  induction fuel generalizing todo seen tr with
  | zero =>
    cases todo with
    | nil => simp [walk] at done; obtain ⟨rfl,rfl⟩ := done; exact old
    | cons => simp [walk] at done
  | succ fuel ih =>
    cases todo with
    | nil => simp [walk] at done; obtain ⟨rfl,rfl⟩ := done; exact old
    | cons i rest =>
      simp only [walk,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at done
      obtain ⟨x,hx,⟨ts,ks⟩,e,rfl,rfl⟩ := done
      obtain ⟨y,hy,m⟩ := start i (by simp)
      rw [hx] at hy
      cases hy
      have refs := valid x (List.mem_of_getElem? hx) m
      apply ih _ _ e
      · intro k hk
        split at hk
        · rcases List.mem_cons.mp hk with rfl | hm
          · exact m
          exact old k hm
        exact old k hk
      · intro j hj
        split at hj
        · simp only [List.mem_append,List.mem_reverse] at hj
          exact hj.elim (refs j) (fun t => start j (by simp [t]))
        exact start j (by simp [hj])

theorem exactSet {tr : List Visit} {final : Seen} (nd : seen.Nodup)
    (valid : closed nodes seen) (labels : consistent nodes)
    (done : walk nodes fuel todo seen = some (tr,final)) (k : List Nat) :
    k ∈ final ↔ ∀ target, closed nodes target → (∀ a ∈ seen, a ∈ target) →
        (∀ i ∈ todo, covered nodes target i) → k ∈ target := by
  constructor
  · exact fun hk _ h a b => least h a b done k hk
  · exact fun h => h final (closure nd valid labels done)
      (accounts nd done).2.2.2 (visits nd done).1

theorem reorder {other : List Nat} {tr tr' : List Visit} {final final' : Seen} {fuel' : Nat}
    (nd : seen.Nodup) (valid : closed nodes seen) (labels : consistent nodes)
    (roots : ∀ i, i ∈ todo ↔ i ∈ other)
    (a : walk nodes fuel todo seen = some (tr,final))
    (b : walk nodes fuel' other seen = some (tr',final')) :
    ∀ k, k ∈ final ↔ k ∈ final' := by
  intro k
  rw [exactSet nd valid labels a,exactSet nd valid labels b]
  simp only [roots]

end Cells.Traversal
#print axioms Cells.Traversal.smaller
#print axioms Cells.Traversal.terminates
#print axioms Cells.Traversal.bound
#print axioms Cells.Traversal.accounts
#print axioms Cells.Traversal.pending
#print axioms Cells.Traversal.visits
#print axioms Cells.Traversal.closure
#print axioms Cells.Traversal.least
#print axioms Cells.Traversal.exactSet
#print axioms Cells.Traversal.reorder

namespace Cells.Counters

def capacity := 2^64

def charge (used amount limit : Nat) : Option Nat :=
  if used+amount < capacity then
    if used+amount > limit then none else some (used+amount)
  else none

theorem chargeExact {u a m w : Nat} (width : m < capacity) :
    charge u a m = some w ↔ u+a ≤ m ∧ u+a = w := by
  unfold charge
  split <;> simp <;> omega

theorem chargeRefused {u a m : Nat} (width : m < capacity) :
    charge u a m = none ↔ m < u+a := by
  unfold charge
  split <;> simp <;> omega

def addWord (used amount limit : UInt64) : Option UInt64 :=
  let sum := used + amount
  if sum < used then none else if sum > limit then none else some sum

theorem wordSpec (u a m : UInt64) :
    (addWord u a m).map UInt64.toNat = charge u.toNat a.toNat m.toNat := by
  simp only [addWord,charge,capacity]
  have hu := u.toNat_lt
  have ha := a.toNat_lt
  have hm := m.toNat_lt
  have wrap : (u + a).toNat = (u.toNat + a.toNat) % (2^64) := UInt64.toNat_add _ _
  simp only [gt_iff_lt,UInt64.lt_iff_toNat_lt,wrap]
  split <;> (try split) <;> (try split) <;> (try split) <;> simp [wrap] <;> omega

theorem reserved {u a m r w : Nat} (width : m < capacity) (held : u+r ≤ m) :
    charge u a (m-r) = some w ↔ a ≤ m-r-u ∧ w = u+a := by
  rw [chargeExact (by omega)]
  omega

open Charges

def spend (m n s b : Nat) : List Call → Option (Nat × Nat)
  | [] => some (s,b)
  | .step::xs => do
    let s' ← charge s 1 m
    spend m n s' b xs
  | .workspace k::xs => do
    let b' ← charge b k n
    spend m n s b' xs

theorem spent {m n s b p q : Nat} (mw : m < capacity) (nw : n < capacity)
    (hs : s ≤ m) (hb : b ≤ n) (xs : List Call) :
    spend m n s b xs = some (p,q) ↔
    p = s+steps xs ∧ q = b+space xs ∧ p ≤ m ∧ q ≤ n := by
  induction xs generalizing s b with
  | nil => simp [spend,steps,space]; omega
  | cons c cs ih =>
    cases c with
    | step =>
      simp only [spend,Option.bind_eq_bind,Option.bind_eq_some_iff,chargeExact mw,steps,space]
      constructor
      · rintro ⟨w,⟨e,rfl⟩,h⟩
        rw [ih e hb] at h
        omega
      · intro h
        have e : s+1 ≤ m := by omega
        exact ⟨_,⟨e,rfl⟩,(ih e hb).mpr (by omega)⟩
    | workspace k =>
      simp only [spend,Option.bind_eq_bind,Option.bind_eq_some_iff,chargeExact nw,steps,space]
      constructor
      · rintro ⟨w,⟨e,rfl⟩,h⟩
        rw [ih hs e] at h
        omega
      · intro h
        have e : b+k ≤ n := by omega
        exact ⟨_,⟨e,rfl⟩,(ih hs e).mpr (by omega)⟩

theorem equivalent {m n s b i j : Nat} (mw : m < capacity) (nw : n < capacity)
    (hs : s ≤ m) (hb : b ≤ n) (xs : List Call) :
    run (m-s) (n-b) xs = some (i,j) ↔
    ∃ p q, spend m n s b xs = some (p,q) ∧ m = p+i ∧ n = q+j := by
  simp only [admitted,spent mw nw hs hb]
  constructor
  · intro h
    exact ⟨s+steps xs,b+space xs,by omega⟩
  · rintro ⟨p,q,h⟩
    omega

theorem rejected {m n s b : Nat} (mw : m < capacity) (nw : n < capacity)
    (hs : s ≤ m) (hb : b ≤ n) (xs : List Call) :
    spend m n s b xs = none ↔ run (m-s) (n-b) xs = none := by
  rw [refused]
  cases e : spend m n s b xs with
  | none =>
    have h : ¬ (s+steps xs ≤ m ∧ b+space xs ≤ n) := by
      intro h
      have t := (spent (p:=s+steps xs) (q:=b+space xs) mw nw hs hb xs).mpr (by omega)
      rw [e] at t
      contradiction
    simp; omega
  | some pq =>
    obtain ⟨p,q⟩ := pq
    rw [spent mw nw hs hb] at e
    simp; omega

theorem frame {m n s b p q : Nat} (mw : m < capacity) (nw : n < capacity)
    (hs : s ≤ m) (hb : b ≤ n) (f : FramesRun.Frame) :
    spend m n s b (costs f) = some (p,q) ↔
    p = s + work f.view.head.crc f.view.head.cache f.input.length f.view.roots f.view.items ∧
    q = b + allocation f.view.head.cache f.view.roots.length f.view.items.length ∧
    p ≤ m ∧ q ≤ n := by
  rw [spent mw nw hs hb,costs,totalSteps,totalSpace]

def machine (m n s b : UInt64) : List Call → Option (Nat × Nat)
  | [] => some (s.toNat,b.toNat)
  | .step::xs => do
    let s' ← addWord s 1 m
    machine m n s' b xs
  | .workspace k::xs => do
    let b' ← addWord b k.toUInt64 n
    machine m n s b' xs

def fits : List Call → Prop
  | [] => True
  | .step::xs => fits xs
  | .workspace k::xs => k < capacity ∧ fits xs

theorem wordTrace (m n s b : UInt64) {xs : List Call} (small : fits xs) :
    machine m n s b xs = spend m.toNat n.toNat s.toNat b.toNat xs := by
  induction xs generalizing s b with
  | nil => rfl
  | cons c xs ih =>
    cases c with
    | step =>
      have h := wordSpec s 1 m
      simp only [UInt64.toNat_one] at h
      rw [machine,spend,← h]
      cases addWord s 1 m <;> simp [ih _ _ small]
    | workspace k =>
      rw [fits] at small
      have h := wordSpec b k.toUInt64 n
      have t : k.toUInt64.toNat = k := Nat.mod_eq_of_lt small.1
      rw [t] at h
      rw [machine,spend,← h]
      cases addWord b k.toUInt64 n <;> simp [ih _ _ small.2]

theorem machineEquivalent (m n s b : UInt64) {xs : List Call} (small : fits xs)
    (hs : s.toNat ≤ m.toNat) (hb : b.toNat ≤ n.toNat) (i j : Nat) :
    run (m.toNat-s.toNat) (n.toNat-b.toNat) xs = some (i,j) ↔
    ∃ p q, machine m n s b xs = some (p,q) ∧ m.toNat = p+i ∧ n.toNat = q+j := by
  rw [wordTrace m n s b small]
  exact equivalent m.toNat_lt n.toNat_lt hs hb xs
end Cells.Counters
#print axioms Cells.Counters.chargeExact
#print axioms Cells.Counters.chargeRefused
#print axioms Cells.Counters.wordSpec
#print axioms Cells.Counters.reserved
#print axioms Cells.Counters.spent
#print axioms Cells.Counters.equivalent
#print axioms Cells.Counters.rejected
#print axioms Cells.Counters.frame
#print axioms Cells.Counters.wordTrace
#print axioms Cells.Counters.machineEquivalent
