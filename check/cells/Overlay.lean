import Cells

namespace Cells.Overlay
open Roots (Hash)
open Cells.Union (Child)
open Layered (Wire Item project build step children)

abbrev Fields := Nat → List Nat

def change (f : Fields) : Nat → List Wire → List Wire
  | _, [] => []
  | i, c::cs => {c with stored := f i} :: change f (i+1) cs

def mark (f : Fields) : Nat → List Item → List Item
  | _, [] => []
  | i, x::xs => (x.1,x.2.1,f i) :: mark f (i+1) xs

def check (bs : List Nat) (x : Child) : Bool :=
  bs.isEmpty || bs == Special.fields x.2

def test (f : Fields) : Nat → List Child → Bool
  | _, [] => true
  | i, x::xs => check (f i) x && test f (i+1) xs

variable {h : Hash} {back : Bool} {n i j : Nat} {cs : List Wire} {xs ys : List Child}
  {c : Wire} {x : Child} {items : List Item} {rs : List Nat}

theorem stepChange (ok : step h back n c xs = some x) (bs : List Nat) :
    step h back n {c with stored := bs} xs = if check bs x then some x else none := by
  have eqL : Layered.layout {c with stored := bs} xs = Layered.layout c xs := rfl
  have eqM : Layered.make h back {c with stored := bs} xs = Layered.make h back c xs := rfl
  unfold step at ok ⊢
  split at ok
  · rename_i outer
    dsimp only at ok
    split at ok
    · rename_i good
      cases ok
      simp only [Bool.and_eq_true] at good
      simp only [eqL,eqM,outer,ite_true]
      simp only [good.1.1,good.2,Bool.true_and,Bool.and_true]
      rfl
    contradiction
  contradiction

theorem buildChange (ok : build h back n i cs = some xs) (f : Fields) :
    build h back n i (change f i cs) = if test f i xs then some xs else none := by
  induction cs generalizing i xs with
  | nil => simp [build] at ok; subst xs; rfl
  | cons c tail ih =>
    rw [build] at ok
    obtain ⟨rest,r,m⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨links,l,m⟩ := Option.bind_eq_some_iff.mp m
    obtain ⟨v,s,e⟩ := Option.bind_eq_some_iff.mp m
    cases e
    simp only [change,build,ih r,test]
    by_cases a : test f (i+1) rest = true
    · simp [a,l,stepChange s]
      split <;> rfl
    · simp [a]

theorem testIff (f : Fields) (i : Nat) (xs : List Child) :
    test f i xs = true ↔
      ∀ j x, xs[j]? = some x → f (i+j) = [] ∨ f (i+j) = Special.fields x.2 := by
  induction xs generalizing i with
  | nil => simp [test]
  | cons x tail ih =>
    rw [test,Bool.and_eq_true,ih]
    simp only [check,Bool.or_eq_true,List.isEmpty_iff,beq_iff_eq]
    constructor
    · rintro ⟨a,b⟩ (_|j) y hy
      · simp at hy; subst y; exact a
      · rw [show i+j.succ=i+1+j by omega];exact b j y hy
    · intro a
      refine ⟨a 0 x rfl,?_⟩
      intro j y hy
      rw [show i+1+j=i+j.succ by omega]
      exact a j.succ y hy

theorem projectChange (p : items.mapM project = some cs) (f : Fields) (i : Nat) :
    (mark f i items).mapM project = some (change f i cs) := by
  induction items generalizing cs i with
  | nil => simp at p;subst cs;rfl
  | cons a tail ih =>
    rw [List.mapM_cons] at p
    obtain ⟨w,hw,hb⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨rest,e,b⟩ := Option.bind_eq_some_iff.mp hb
    cases b
    have z := (Normal.remap a hw a.1.refs (f i)).1
    have r := (Normal.remap a hw [] []).2
    have q : project (a.1,a.2.1,f i) = some {w with stored := f i} := by
      change project (a.1,a.2.1,f i) = some {w with refs := a.1.refs,stored := f i} at z
      rw [← r] at z
      exact z
    simp only [mark,change,List.mapM_cons,ih e, q]
    rfl

theorem canonical (items : List Item) (rs : List Nat) (f : Fields) (idx crc cache : Bool) :
    Normal.encode idx crc cache (mark f 0 items) rs = Normal.encode idx crc cache items rs := by
  have e (i : Nat) : (mark f i items).map Normal.key = items.map Normal.key := by
    induction items generalizing i with
    | nil => rfl
    | cons x xs ih => simp [mark,ih,Normal.key]
  simp only [Normal.encode,Normal.normalize,e]

end Cells.Overlay
namespace Cells.Overlay
open Roots (Hash)
open Cells.Union (Child)
open Layered (Wire Item project build step children)
variable {h : Hash} {back : Bool} {n i w z : Nat} {cs : List Wire} {xs ys : List Child}
  {c : Wire} {x : Child} {items : List Item} {rs : List Nat} {f : Fields}

theorem tag {a : Item} (p : project a = some c) : c.tag = a.2.1 := by
  rcases a with ⟨r,m,s⟩
  simp only [project] at p
  repeat' split at p
  all_goals cases p <;> rfl

theorem sizeChecked (ok : build h back n i cs = some xs) (p : items.mapM project = some cs)
    (valid : ∀ a ∈ items, Layered.valid w a) (yes : test f i xs = true) :
    ∀ a ∈ mark f i items, Layered.valid w a := by
  induction items generalizing cs i xs with
  | nil => simp [mark]
  | cons a tail ih =>
    rw [List.mapM_cons] at p
    obtain ⟨w0,hw,hb⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨rest,e,b⟩ := Option.bind_eq_some_iff.mp hb
    cases b
    rw [build] at ok
    obtain ⟨vs,g,m⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨links,_,m⟩ := Option.bind_eq_some_iff.mp m
    obtain ⟨v,s,eq⟩ := Option.bind_eq_some_iff.mp m
    cases eq
    rw [test,Bool.and_eq_true] at yes
    rw [mark,List.forall_mem_cons]
    rw [List.forall_mem_cons] at valid
    refine ⟨⟨valid.1.1,valid.1.2.1,?_⟩,ih g e valid.2 yes.2⟩
    have use := yes.1
    simp only [check,Bool.or_eq_true,List.isEmpty_iff,beq_iff_eq] at use
    rcases use with empty|full
    · exact Or.inl empty
    right
    obtain ⟨_,_,_,_,len,good,_⟩ := Layered.rowInfo s
    change (f i).length = Layered.width a.2.1
    rw [full,Levels.extent good,len,tag hw]; rfl

theorem length (f : Fields) (i : Nat) (items : List Item) :
    (mark f i items).length = items.length := by
  induction items generalizing i with
  | nil => rfl
  | cons x xs ih => simp [mark,ih]

theorem bound (hw : w ≤ 4) (ok : ∀ a ∈ items, Layered.valid w a) :
    (items.flatMap (Layered.wire w)).length ≤ items.length * 282 := by
  induction items with
  | nil => simp
  | cons a tail ih =>
    rw [List.forall_mem_cons] at ok
    specialize ih ok.2
    obtain ⟨⟨⟨r,_,d,_⟩,_⟩,_,m⟩ := ok.1
    have bits : a.1.odd.toNat ≤ 1 := by cases a.1.odd <;> decide
    have refs := Nat.mul_le_mul r hw
    have count : Levels.count a.2.1 ≤ 3 := by
      unfold Levels.count Levels.slot
      exact List.length_filter_le _ _
    have bytes : a.2.2.length ≤ 136 := by
      rcases m with e|e
      · rw [e];decide
      · unfold Layered.width at e;omega
    have sz : (Layered.wire w a).length = a.2.2.length + a.1.payload.length + a.1.refs.length*w + 2 := by
      simp [Layered.wire,Frames.manyLength,Nat.add_assoc]
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem slots (src : Layered.fits w z rs items)
    (valid : ∀ a ∈ mark f 0 items, Layered.valid w a) (cache : Bool) :
    Layered.fits w 8 rs (mark f 0 items) ∧
    ∀ v ∈ Layered.entries cache w (rs ++ (mark f 0 items).flatMap (fun x => x.1.refs))
        0 0 (mark f 0 items), v < 256^8 := by
  obtain ⟨p,b,_,_,cells,roots,_,refs,_⟩ := src
  have small := Width.capacity items.length w |>.mpr cells
  have hi := (Width.capacity items.length 4).mp (by omega)
  have area := bound b valid
  rw [length] at area
  refine ⟨⟨p,b,by decide,by decide,by rwa [length],roots,by omega,refs,valid⟩,?_⟩
  apply Normal.capacity _ _ _ _ _ _ _ (by decide)
  unfold Normal.scale
  split <;> omega

end Cells.Overlay

namespace Cells.Overlay
open Roots (Hash)
open Cells.Union (Child)
open Layered (Wire Item project build step children)
variable {h : Hash} {back : Bool} {n i w z : Nat} {cs : List Wire} {xs ys : List Child}
  {items : List Item} {rs : List Nat} {f : Fields} {idx crc cache : Bool}

def choose (policy : Nat → Bool) (xs : List Child) : Fields := fun j =>
  if policy j then Special.fields (xs[j]?.getD (0,[])).2 else []

theorem chooseOK (policy : Nat → Bool) (xs : List Child) :
    test (choose policy xs) 0 xs = true := by
  rw [testIff]
  intro j x hx
  cases p : policy j <;> simp [choose,p,hx]

theorem roots (b : build h false n 0 cs = some xs)
    (r : Layered.roots h false n cs rs = some ys) (f : Fields) :
    Layered.roots h true n (change f 0 cs) rs =
      if test f 0 xs then some ys else none := by
  rw [←Layered.rootAgreement]
  unfold Layered.roots at r ⊢
  rw [b] at r
  rw [buildChange b]
  split
  · exact r
  · rfl

theorem verdict (b : build h false n 0 cs = some xs) (p : items.mapM project = some cs)
    (r : Layered.roots h false n cs rs = some ys) (src : Layered.fits w z rs items)
    (valid : ∀ a ∈ mark f 0 items, Layered.valid w a) (mode : cache = true → idx = true) :
    Layered.load h true n idx crc cache w 8 (Layered.frame idx crc cache w 8 rs (mark f 0 items)) =
      if test f 0 xs then some ys else none := by
  obtain ⟨fit,room⟩ := slots src valid cache
  exact (Layered.accepted fit mode (fun _ => room) (projectChange p f 0)).trans (roots b r f)

theorem reject (b : build h false n 0 cs = some xs) (p : items.mapM project = some cs)
    (r : Layered.roots h false n cs rs = some ys) (src : Layered.fits w z rs items)
    (valid : ∀ a ∈ mark f 0 items, Layered.valid w a) (mode : cache = true → idx = true) :
    Layered.load h true n idx crc cache w 8 (Layered.frame idx crc cache w 8 rs (mark f 0 items)) = none ↔
    ∃ j x, xs[j]? = some x ∧ f j ≠ [] ∧ f j ≠ Special.fields x.2 := by
  rw [verdict b p r src valid mode]
  simp [testIff]

theorem replay {bs : List Nat} {idx0 crc0 cache0 : Bool} (data : Inverse.Bytes bs)
    (ok : Layered.load h back n idx0 crc0 cache0 w z bs = some ys)
    (mode : cache = true → idx = true) :
    ∃ rs items cs xs, Layered.parse idx0 crc0 cache0 w z bs = some (rs,items) ∧
      items.mapM project = some cs ∧ build h false n 0 cs = some xs ∧
      ∀ policy : Nat → Bool,
        let next := mark (choose policy xs) 0 items
        let raw := Layered.frame idx crc cache w 8 rs next
        Layered.fits w 8 rs next ∧
        Layered.parse idx crc cache w 8 raw = some (rs,next) ∧
        Layered.load h true n idx crc cache w 8 raw = some ys ∧
        Normal.fastBytes idx crc cache next rs = Normal.fastBytes idx crc cache items rs := by
  obtain ⟨rs,items,parsed,src,read⟩ := Normal.source data ok
  obtain ⟨cs,p,r⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨xs,b,_⟩ := Layered.rootInfo r
  refine ⟨rs,items,cs,xs,parsed,p,b,?_⟩
  intro policy
  have valid := sizeChecked b p src.2.2.2.2.2.2.2.2 (chooseOK policy xs)
  have fit := (slots src valid cache).1
  refine ⟨fit,Layered.roundtrip _ _ _ _ _ _ _ fit,?_,?_⟩
  · rw [verdict b p r src valid mode,chooseOK]
    rfl
  · rw [Normal.verified,Normal.verified,canonical]

end Cells.Overlay
#print axioms Cells.Overlay.stepChange
#print axioms Cells.Overlay.buildChange
#print axioms Cells.Overlay.testIff
#print axioms Cells.Overlay.projectChange
#print axioms Cells.Overlay.canonical
#print axioms Cells.Overlay.tag
#print axioms Cells.Overlay.sizeChecked
#print axioms Cells.Overlay.length
#print axioms Cells.Overlay.bound
#print axioms Cells.Overlay.slots
#print axioms Cells.Overlay.chooseOK
#print axioms Cells.Overlay.roots
#print axioms Cells.Overlay.verdict
#print axioms Cells.Overlay.reject
#print axioms Cells.Overlay.replay

namespace Cells.Overlay
open Roots (Hash)
open Cells.Union (Child)
open Layered (Wire Item project build)
open Inverse (Bytes)

variable {h : Hash} {back : Bool} {n w z : Nat} {cs : List Wire} {xs ys : List Child}
  {c : Wire} {items : List Item} {rs : List Nat} {idx crc cache : Bool}

theorem metadata {a : Item} (p : project a = some c) : c.stored = a.2.2 := by
  rcases a with ⟨r,m,s⟩
  simp only [project] at p
  repeat' split at p
  all_goals cases p <;> rfl

theorem storedBytes (p : items.mapM project = some cs)
    (b : build h back n 0 cs = some xs) (a : Item) (ha : a ∈ items) :
    Bytes a.2.2 := by
  obtain ⟨j,t,rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨k,e,pr⟩ := (Normal.projectAt p).2 j _ (List.getElem?_eq_getElem t)
  obtain ⟨v,_,_,_,s⟩ := Layered.atRow b e
  obtain ⟨_,_,_,_,_,good,table,_⟩ := Layered.rowInfo s
  rw [←metadata pr]
  rcases table with empty|exactTable
  · simp [empty,Inverse.Bytes]
  rw [exactTable]
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · obtain ⟨x,hx,hb⟩ := List.mem_flatMap.mp h
    exact (good x hx).2.2 _ hb
  · obtain ⟨x,hx,hb⟩ := List.mem_flatMap.mp h
    exact Special.depth (good x hx) _ hb

theorem boundedFrame {idx crc cache : Bool} (fit : Layered.fits w z rs items)
    (good : ∀ x ∈ items, Bytes x.2.2) :
    Bytes (Layered.frame idx crc cache w z rs items) := by
  have hw := fit.2.1
  have hz := fit.2.2.2.1
  have flags : Frame.flag idx crc w + cache.toNat*32 < 256 := by
    cases idx <;> cases crc <;> cases cache <;> simp [Frame.flag] <;> omega
  have indexOk : Bytes (if idx then Layered.tableBytes cache w z rs items else []) := by
    split
    · exact Wide.manyBytes _ _
    · simp [Inverse.Bytes]
  let body := items.flatMap (Layered.wire w)
  let index := if idx then Layered.tableBytes cache w z rs items else []
  let raw := [181,238,156,114,Frame.flag idx crc w + cache.toNat*32,z] ++ (Wide.emit w items.length ++
    (Wide.emit w rs.length ++ (Wide.emit w 0 ++ (Wide.emit z body.length ++
      (Wide.many w rs ++ (index ++ body))))))
  have core : Inverse.Bytes raw := by
    intro v hv
    simp only [raw,List.mem_append] at hv
    rcases hv with a|a|a|a|a|a|a|a
    · simp at a;omega
    · exact Wide.bytes _ _ _ a
    · exact Wide.bytes _ _ _ a
    · exact Wide.bytes _ _ _ a
    · exact Wide.bytes _ _ _ a
    · exact Wide.manyBytes _ _ _ a
    · exact indexOk _ a
    · obtain ⟨x,hx,hin⟩ := List.mem_flatMap.mp a
      obtain ⟨⟨⟨len,_,bits,payload⟩,_⟩,mask,_⟩ := fit.2.2.2.2.2.2.2.2 x hx
      simp only [Layered.wire,List.mem_cons,List.mem_append] at hin
      rcases hin with d|d|d|d|d
      · have small : x.1.special.toNat ≤ 1 := by cases x.1.special <;> decide
        split at d <;> omega
      · omega
      · exact good x hx _ d
      · exact payload _ d
      · exact Wide.manyBytes _ _ _ d

  intro v hv
  change v ∈ (if crc then raw ++ Frame.checksum raw else raw) at hv
  split at hv
  · rcases List.mem_append.mp hv with q|q
    · exact core v q
    · exact Wide.bytes _ _ _ (List.mem_reverse.mp q)
  · exact core v hv

theorem frameBytes (fit : Layered.fits w z rs items)
    (ok : Layered.load h back n idx crc cache w z (Layered.frame idx crc cache w z rs items) = some ys) :
    Bytes (Layered.frame idx crc cache w z rs items) := by
  obtain ⟨⟨_,_⟩,e,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [Layered.roundtrip idx crc cache w z rs items fit] at e
  cases e
  dsimp only at ok
  split at ok
  · contradiction
  obtain ⟨cs,p,r⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨xs,b,_⟩ := Layered.rootInfo r
  exact boundedFrame fit (storedBytes p b)

theorem exactBytes {bs : List Nat} (h : Inverse.Bytes bs) :
    (bs.map UInt8.ofNat).map UInt8.toNat = bs := by
  rw [List.map_map]
  have e : bs.map (UInt8.toNat ∘ UInt8.ofNat) = bs.map id := by
    apply List.map_congr_left
    intro b hb
    simp [Nat.mod_eq_of_lt (h b hb)]
  rw [e,List.map_id]

theorem byteReplay {src : List UInt8} {idx0 crc0 cache0 : Bool}
    (ok : Layered.load h back n idx0 crc0 cache0 w z (src.map UInt8.toNat) = some ys)
    (mode : cache = true → idx = true) :
    ∃ rs items cs xs, Layered.parse idx0 crc0 cache0 w z (src.map UInt8.toNat) = some (rs,items) ∧
      items.mapM project = some cs ∧ build h false n 0 cs = some xs ∧
      ∀ policy : Nat → Bool,
        let next := mark (choose policy xs) 0 items
        let out := (Layered.frame idx crc cache w 8 rs next).map UInt8.ofNat
        Layered.parse idx crc cache w 8 (out.map UInt8.toNat) = some (rs,next) ∧
        Layered.load h true n idx crc cache w 8 (out.map UInt8.toNat) = some ys ∧
        Normal.fastBytes idx crc cache next rs = Normal.fastBytes idx crc cache items rs := by
  have data : Inverse.Bytes (src.map UInt8.toNat) := by
    intro b hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    exact v.toNat_lt
  obtain ⟨rs,items,cs,xs,pars,p,b,all⟩ := replay (crc:=crc) data ok mode
  refine ⟨rs,items,cs,xs,pars,p,b,?_⟩
  intro policy
  obtain ⟨fit,structural,yes,eq⟩ := all policy
  dsimp only
  rw [exactBytes (frameBytes fit yes)]
  exact ⟨structural,yes,eq⟩

def bytesAt (g : Nat → List UInt8) : Fields := fun j => (g j).map UInt8.toNat

theorem byteMark (g : Nat → List UInt8) (i : Nat) (items : List Item) :
    ∀ x ∈ mark (bytesAt g) i items, Bytes x.2.2 := by
  induction items generalizing i with
  | nil => simp [mark]
  | cons a tail ih =>
    rw [mark,List.forall_mem_cons]
    refine ⟨?_,ih _⟩
    intro b hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    exact v.toNat_lt

theorem byteReject (g : Nat → List UInt8)
    (b : build h false n 0 cs = some xs) (p : items.mapM project = some cs)
    (r : Layered.roots h false n cs rs = some ys) (src : Layered.fits w z rs items)
    (valid : ∀ a ∈ mark (bytesAt g) 0 items, Layered.valid w a)
    (mode : cache = true → idx = true) :
    let next := mark (bytesAt g) 0 items
    let out := (Layered.frame idx crc cache w 8 rs next).map UInt8.ofNat
    Layered.parse idx crc cache w 8 (out.map UInt8.toNat) = some (rs,next) ∧
    (Layered.load h true n idx crc cache w 8 (out.map UInt8.toNat) = none ↔
      ∃ j x, xs[j]? = some x ∧ g j ≠ [] ∧ bytesAt g j ≠ Special.fields x.2) := by
  have fit := (slots src valid cache).1
  dsimp only
  rw [exactBytes (boundedFrame fit (byteMark g _ _))]
  refine ⟨Layered.roundtrip _ _ _ _ _ _ _ fit,?_⟩
  rw [reject b p r src valid mode]
  simp [bytesAt]

end Cells.Overlay
#print axioms Cells.Overlay.boundedFrame
#print axioms Cells.Overlay.byteMark
#print axioms Cells.Overlay.byteReject
#print axioms Cells.Overlay.metadata
#print axioms Cells.Overlay.storedBytes
#print axioms Cells.Overlay.frameBytes
#print axioms Cells.Overlay.exactBytes
#print axioms Cells.Overlay.byteReplay
namespace Cells.Classes
open Import Visit
open Forest (term)
variable {cs : List Record} {i j n : Nat} {f : Keys}
abbrev Names := Nat → List Nat

def latest (d : Names) : Nat → List Nat → Nat
  | 0, _ => 0
  | k+1, x => if d k = x then k else latest d k x

def rep (d : Names) (n : Nat) (i : Nat) := latest d n (d i)

theorem greatest (d : Names) (a : i < n) :
    i ≤ rep d n i ∧ rep d n i < n ∧ d (rep d n i) = d i := by
  unfold rep
  induction n with
  | zero => omega
  | succ k ih =>
    rw [latest]
    split
    · exact ⟨by omega,by omega,by assumption⟩
    have ne : i ≠ k := by rintro rfl;contradiction
    obtain ⟨x,y,z⟩ := ih (by omega)
    exact ⟨x,by omega,z⟩

theorem sameName (d : Names) (e : d i = d j) : rep d n i = rep d n j := by
  simp [rep,e]

def guardRows (cs : List Record) (f : Keys) :=
  (List.range cs.length).all fun i => decide (row cs f i = row cs f (f i))

theorem localEq (ok : guardRows cs f = true) (a : i < cs.length) :
    row cs f i = row cs f (f i) := by
  exact of_decide_eq_true (List.all_eq_true.mp ok _ (List.mem_range.mpr a))

theorem mapAligned {α β : Type} {g : Nat → α} {k : Nat → β} {xs ys : List Nat} (t : xs.map g = ys.map g)
    (p : ∀ x ∈ xs, ∀ y ∈ ys, g x = g y → k x = k y) :
    xs.map k = ys.map k := by
  induction xs generalizing ys with
  | nil => simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at t
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at t ⊢
      exact ⟨p x (by simp) y (by simp) t.1,ih t.2 (fun u hu v hv =>
        p u (by simp [hu]) v (by simp [hv]))⟩

theorem refineKey {i j : Nat} (v : Depth.Valid cs) (ok : guardRows cs f = true)
    (a : i < cs.length) (b : j < cs.length) (e : f i = f j) :
    keys cs i = keys cs j := by
  have h : row cs f i = row cs f j := by rw [localEq ok a,localEq ok b,e]
  simp only [row,changeRefs,Record.mk.injEq] at h
  have eq : (edges cs i).map (keys cs) = (edges cs j).map (keys cs) := by
    apply mapAligned h.2.2.2
    intro x hx y hy same
    obtain ⟨lt,bx⟩ := Visit.forward v a hx
    exact refineKey v ok bx (Visit.forward v b hy).2 same
  exact (exactKey v a b).mpr (by
    simp only [row,changeRefs,Record.mk.injEq]
    exact ⟨h.1,h.2.1,h.2.2.1,eq⟩)
termination_by cs.length - i
decreasing_by omega

theorem terms {i j : Nat} (v : Depth.Valid cs) (a : i < cs.length) (b : j < cs.length)
    (e : keys cs i = keys cs j) : term cs i = term cs j := by
  have h := (exactKey v a b).mp e
  simp only [row,changeRefs,Record.mk.injEq] at h
  have eq : (edges cs i).map (term cs) = (edges cs j).map (term cs) := by
    apply mapAligned h.2.2.2
    intro x hx y hy same
    obtain ⟨lt,bx⟩ := Visit.forward v a hx
    exact terms v bx (Visit.forward v b hy).2 same
  rw [Forest.expand v a,Forest.expand v b,h.1,h.2.1,h.2.2.1,eq]
termination_by cs.length - i
decreasing_by omega

def Stable (cs : List Record) (d : Names) :=
  ∀ i < cs.length, ∀ j < cs.length, term cs i = term cs j → d i = d j

theorem exactRep {d : Names} (v : Depth.Valid cs) (s : Stable cs d)
    (ok : guardRows cs (rep d cs.length) = true) (a : i < cs.length) :
    rep d cs.length i = keys cs i := by
  obtain ⟨_,l,idp,_,_⟩ := representative v a
  obtain ⟨_,m,e⟩ := greatest d a
  have h := refineKey v ok m a (sameName d e)
  have left := (representative v m).1
  rw [h] at left
  have right := (greatest d l).1
  rw [sameName d (s _ l _ a (terms v l a idp))] at right
  exact Nat.le_antisymm left right

theorem rowEq {g : Keys} (v : Depth.Valid cs)
    (h : ∀ i < cs.length, f i = g i) (a : i < cs.length) :
    row cs f i = row cs g i := by
  have eq : (edges cs i).map f = (edges cs i).map g :=
    List.map_congr_left fun j hj => h j (Visit.forward v a hj).2
  simp only [row,changeRefs,Record.mk.injEq]
  exact ⟨trivial,trivial,trivial,eq⟩

theorem converse (v : Depth.Valid cs) {i j : Nat} (hi : i < cs.length) (hj : j < cs.length)
    (t : term cs i = term cs j) : keys cs i = keys cs j := by
  obtain ⟨sp,o,p,r⟩ := Forest.parts v v hi hj t
  have links : (edges cs i).map (keys cs) = (edges cs j).map (keys cs) := by
    apply Mixed.lift r
    intro x hx y hy q
    obtain ⟨lt,bx⟩ := Visit.forward v hi hx
    exact converse v bx (Visit.forward v hj hy).2 q
  apply (exactKey v hi hj).mpr
  simp only [row,changeRefs,Record.mk.injEq]
  exact ⟨sp,o,p,links⟩
termination_by cs.length - i
decreasing_by omega

theorem checkIff {d : Names} (v : Depth.Valid cs) (s : Stable cs d) :
    guardRows cs (rep d cs.length) = true ↔
    ∀ i < cs.length, ∀ j < cs.length, d i = d j → term cs i = term cs j := by
  constructor
  · intro ok i a j b e
    exact terms v a b (refineKey v ok a b (sameName d e))
  intro sound
  have correct (i : Nat) (a : i < cs.length) : rep d cs.length i = keys cs i := by
    obtain ⟨_,l,idp,_,_⟩ := representative v a
    obtain ⟨_,m,e⟩ := greatest d a
    have right := (greatest d l).1
    rw [sameName d (s _ l _ a (terms v l a idp))] at right
    have h := sound _ m _ a e
    have left := (representative v m).1
    rw [converse v m a h] at left
    exact Nat.le_antisymm left right
  apply List.all_eq_true.mpr
  intro i hi
  have a := List.mem_range.mp hi
  obtain ⟨_,l,_,q,_⟩ := representative v a
  exact decide_eq_true (by rw [correct i a,rowEq v correct a,rowEq v correct l,q])

open Cells.Union (Child)
open Normal (view Evaluated)
variable {xs : List Child} {rs : List Nat} {hash : Roots.Hash} {limit : Nat}

def names (cs : List Record) (rs : List Nat) (xs : List Child) (label : Child → List Nat) : Names :=
  fun i => label (view xs (((Import.walk cs rs).order[i]?).getD 0))

theorem aligned (a : Forest.Good cs rs) (hi : i < (post cs rs).2.length)
    (xs : List Child) (label : Child → List Nat) :
    ∃ j, j < cs.length ∧ term cs j = term (post cs rs).2 i ∧
      names cs rs xs label i = label (view xs j) := by
  have bound : i < (Import.walk cs rs).order.length := by
    simpa [post,Visit.rewrite] using hi
  have m := List.getElem_mem bound
  have hit := (Import.domain a.valid a.starts).mp m
  have e := Forest.mapped (Forest.initial a) hit
  rw [Visit.position m,(Import.roots a.valid a.starts).1.once.idxOf_getElem _ _] at e
  exact ⟨_,Visit.reachBound a.valid a.starts hit,e,by simp [names,bound]⟩

theorem named (a : Forest.Good cs rs) (q : Evaluated hash limit cs xs)
    (label : Child → List Nat) : Stable (post cs rs).2 (names cs rs xs label) := by
  intro i hi j hj t
  obtain ⟨x,b,e,f⟩ := aligned a hi xs label
  obtain ⟨y,c,g,h⟩ := aligned a hj xs label
  rw [f,h,Normal.single a.valid a.valid q q b c (e.trans (t.trans g.symm))]

end Cells.Classes
#print axioms Cells.Classes.greatest
#print axioms Cells.Classes.sameName
#print axioms Cells.Classes.localEq
#print axioms Cells.Classes.mapAligned
#print axioms Cells.Classes.refineKey
#print axioms Cells.Classes.terms
#print axioms Cells.Classes.exactRep
#print axioms Cells.Classes.rowEq
#print axioms Cells.Classes.converse
#print axioms Cells.Classes.checkIff
#print axioms Cells.Classes.aligned
#print axioms Cells.Classes.named
namespace Cells.Classes
open Import Visit
open Cells.Union (Child)
open Layered (Item)
variable {cs : List Record} {rs : List Nat} {f g : Keys} {xs ys : List Child}
  {items : List Item} {hash : Roots.Hash} {limit : Nat}

def pack (cs : List Record) (f : Keys) :=
  let keep := (List.range cs.length).filter (fun i => f i == i)
  let t := (List.range cs.length).map (fun i => (i,keep.idxOf (f i)))
  (t,keep.map (fun i => Reindex.move t (cell cs i)))

theorem agree (e : ∀ i < cs.length, f i = g i) : pack cs f = pack cs g := by
  have h : (List.range cs.length).filter (fun i => f i == i) =
      (List.range cs.length).filter (fun i => g i == i) :=
    List.filter_congr fun i hi => by rw [e i (List.mem_range.mp hi)]
  unfold pack
  rw [h]
  have m (keep : List Nat) : (List.range cs.length).map (fun i => (i,keep.idxOf (f i))) =
      (List.range cs.length).map (fun i => (i,keep.idxOf (g i))) :=
    List.map_congr_left fun i hi => by rw [e i (List.mem_range.mp hi)]
  simp only [m]

def guarded (cs : List Record) (d : Names) :=
  let f := rep d cs.length
  if guardRows cs f then pack cs f else prepare cs

theorem safe {d : Names} (v : Depth.Valid cs) (s : Stable cs d) :
    guarded cs d = prepare cs := by
  unfold guarded
  dsimp only
  split
  · rename_i ok
    exact agree (g:=keys cs) fun _ hi => exactRep v s ok hi
  · rfl

def order (items : List Item) (rs : List Nat) (xs : List Child) (label : Child → List Nat) :=
  let cs := items.map Normal.key
  let (roots,postRows) := post cs rs
  let (t,ds) := guarded postRows (names cs rs xs label)
  let (_,_,weights) := Weight.stages ds
  let (ss,table) := Visit.reorder ds (roots.map (Reindex.slot t)) (fun i => weights i == 0)
  (ss,table.map Normal.restore)

theorem sorted (a : Forest.Good (items.map Normal.key) rs)
    (q : Normal.Evaluated hash limit (items.map Normal.key) xs) (label : Child → List Nat) :
    order items rs xs label = Normal.normalize items rs := by
  rw [←Normal.fastEq]
  simp only [order,Normal.fast,safe (Forest.initial a).dst (named a q label)]

def top (x : Child) : List Nat := (Levels.get x.1 x.2 3).2

def output (idx crc cache : Bool) (items : List Item) (rs : List Nat)
    (xs : List Child) (label : Child → List Nat) :=
  let q := order items rs xs label
  Normal.emit idx crc cache q.1 q.2

theorem replay {src : List UInt8} {idx crc cache idx0 crc0 cache0 back : Bool} {w z : Nat}
    (ok : Layered.load hash back limit idx0 crc0 cache0 w z (src.map UInt8.toNat) = some ys)
    (mode : cache = true → idx = true) :
    ∃ rs items ws xs, Layered.parse idx0 crc0 cache0 w z (src.map UInt8.toNat) = some (rs,items) ∧
      items.mapM Layered.project = some ws ∧ Layered.build hash false limit 0 ws = some xs ∧
      ∀ label : Child → List Nat,
        let q := order items rs xs label
        let raw := output idx crc cache items rs xs label
        let bytes := (raw.map UInt8.ofNat).map UInt8.toNat
        bytes = Normal.fastBytes idx crc cache items rs ∧
        Layered.parse idx crc cache (Normal.width q.1 q.2) (Normal.offset cache q.1 q.2) bytes = some q ∧
        Layered.load hash true limit idx crc cache (Normal.width q.1 q.2)
          (Normal.offset cache q.1 q.2) bytes = some ys := by
  have data : Inverse.Bytes (src.map UInt8.toNat) := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    exact x.toNat_lt
  obtain ⟨rs,items,ps,fit,r⟩ := Normal.source data ok
  have a := (Normal.successful r).1
  have target := Normal.fits (Normal.available a) (Normal.outputLegal (cache:=cache) a fit)
  have yes := Normal.encoded (crc:=crc) fit r mode
  have data' := Overlay.frameBytes target yes
  obtain ⟨ws,p,e⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨xs,b,_⟩ := Layered.rootInfo e
  refine ⟨rs,items,ws,xs,ps,p,b,?_⟩
  intro label
  simp only [output,sorted a (Normal.keyed p b).2 label,Normal.verified]
  unfold Normal.emit
  rw [Overlay.exactBytes data']
  exact ⟨rfl,Normal.exact fit r,yes⟩

theorem topWidth (a : Forest.Good cs rs) (q : Normal.Evaluated hash limit cs xs)
    (i : Nat) (hi : i < (post cs rs).2.length) :
    (names cs rs xs top i).length = 32 ∧ Inverse.Bytes (names cs rs xs top i) := by
  obtain ⟨j,b,_,e⟩ := aligned a hi xs top
  obtain ⟨_,_,s⟩ := Option.bind_eq_some_iff.mp (Normal.atSlot q b)
  obtain ⟨_,_,tag,_,len,good,_⟩ := Layered.rowInfo s
  rw [e]
  let x := Normal.view xs j
  have h : Levels.slot x.1 3 < x.2.length := by
    change Levels.count (Normal.view xs j).1 < (Normal.view xs j).2.length
    rw [len,tag]
    omega
  unfold top Levels.get Levels.atSlot
  rw [List.getElem?_eq_getElem h]
  exact (good _ (List.getElem_mem h)).2

theorem direct (a : Forest.Good cs rs) (q : Normal.Evaluated hash limit cs xs)
    (ok : guardRows (post cs rs).2 (rep (names cs rs xs top) (post cs rs).2.length) = true) :
    pack (post cs rs).2 (rep (names cs rs xs top) (post cs rs).2.length) = prepare (post cs rs).2 :=
  agree (g:=keys (post cs rs).2) fun _ hi =>
    exactRep (Forest.initial a).dst (named a q top) ok hi

def tiny : List Record :=
  [⟨false,false,[3],[1,2,1]⟩,⟨false,false,[4],[]⟩,⟨false,false,[4],[]⟩]

theorem shared :
    let d := fun i : Nat => if i = 0 then [3] else [4]
    guardRows tiny (rep d 3) = true ∧
    (pack tiny (rep d 3)).2 = [⟨false,false,[3],[1,1,1]⟩,⟨false,false,[4],[]⟩] := by decide

theorem coarse :
    let d := fun _ : Nat => [0]
    guardRows tiny (rep d 3) = false ∧ (pack tiny (rep d 3)).2.length = 1 := by decide

end Cells.Classes
#print axioms Cells.Classes.agree
#print axioms Cells.Classes.safe
#print axioms Cells.Classes.sorted
#print axioms Cells.Classes.replay
#print axioms Cells.Classes.topWidth
#print axioms Cells.Classes.direct
#print axioms Cells.Classes.shared
#print axioms Cells.Classes.coarse
