import Cells

/-!
An ordinary chain ending in a pruned branch. Each parent has one reference
to the next row. The leaf carries a nonzero level mask and one stored
observation per set bit. Labels are opaque byte strings.

The buildChain theorem is independent of the reference width. The decodeFrame theorem
uses a one-byte cell count, two-byte body length, no index or checksum, and
no extra observation table. It includes the zero-parent case. The strict
root reader additionally requires a zero mask, so it rejects this family
even when the lower-level reader returns the full observation table.
-/

namespace Cells.PrunedChain
-- The leaf groups all labels first, followed by big-endian depths.
namespace Leaf
open Roots (Observation Hash)
open Layered (Item)
variable {xs : List Observation} {m i : Nat}

theorem chunk (f : Observation → List Nat) (n : Nat) (width : ∀ x ∈ xs, (f x).length = n)
    (trail : List Nat) (hi : i < xs.length) :
    ∃ tail, (xs.flatMap f ++ trail).drop (n*i) = f xs[i] ++ tail := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨xs.flatMap f ++ trail,by simp⟩
    | succ i =>
      obtain ⟨tail,h⟩ := ih (fun y hy => width y (by simp [hy])) (by simpa using hi)
      refine ⟨tail,?_⟩
      rw [List.flatMap_cons,List.append_assoc,Nat.mul_succ,Nat.add_comm,
        ←List.drop_drop,←width x (by simp),List.drop_left,width x (by simp)]
      exact h

theorem labels (v : Special.valid xs) : (xs.flatMap Prod.snd).length = 32*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,(v x (by simp)).2.1,ih (Special.tail v),
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem payload (v : Special.valid xs) (hi : i < xs.length) :
    ((Special.fields xs).drop (32*i)).take 32 = xs[i].2 := by
  obtain ⟨tail,h⟩ := chunk Prod.snd 32 (fun x hx => (v x hx).2.1) (xs.flatMap Special.depthBytes) hi
  rw [Special.fields,h]
  exact (Special.chunk (v _ (List.getElem_mem hi)).2.1 tail).1

theorem depth (v : Special.valid xs) (hi : i < xs.length) :
    let bs := Special.fields xs
    let pos := 32*xs.length+2*i
    bs[pos]?.getD 0 * 256 + bs[pos+1]?.getD 0 = xs[i].1 := by
  obtain ⟨tail,h⟩ := chunk Special.depthBytes 2 (fun _ _ => rfl) [] hi
  rw [List.append_nil] at h
  have a : (Special.fields xs).drop (32*xs.length+2*i) = Special.depthBytes xs[i] ++ tail := by
    rw [Special.fields,← List.drop_drop,←labels v,List.drop_left,h]
  dsimp only
  have left := congrArg (fun s => s[0]?) a
  have right := congrArg (fun s => s[1]?) a
  simp only [List.getElem?_drop,Nat.add_zero] at left right
  rw [left,right]
  exact Special.value _

theorem restore (v : Special.valid xs) (len : xs.length = Levels.count m) :
    Layered.values m (Special.fields xs) = xs := by
  simp only [Layered.values,←len]
  refine List.ext_getElem (by simp) ?_
  intro j _ hj
  rw [List.getElem_map,List.getElem_range]
  exact Prod.ext (depth v hj) (payload v hj)

def cut (m : Nat) (xs : List Observation) (stored : List Nat) : Item :=
  (⟨true,false,Levels.fields m xs,[]⟩,m,stored)

def read (hash : Hash) (back : Bool) (lim : Nat) (a : Item) :=
  (Layered.project a).bind fun w => Layered.step hash back lim w []

theorem projected (v : Special.valid xs) (len : xs.length = Levels.count m) (stored : List Nat) :
    Layered.project (cut m xs stored) =
      some ⟨.branch xs,m,2*(Levels.fields m xs).length,Levels.fields m xs,[],stored⟩ := by
  change some (⟨.branch (Layered.values m (Special.fields xs)),m,2*(Levels.fields m xs).length,
    Levels.fields m xs,[],stored⟩ : Layered.Wire) = _
  rw [restore v len]

theorem checkStep (w : Layered.Wire) (hash : Hash) (back : Bool) (lim : Nat) :
    let result := Layered.make hash back w []
    Layered.step hash back lim w [] = some (w.tag,result) ↔
    w.tag < 8 ∧ Layered.layout w [] = true ∧ result.length = Levels.count w.tag + 1 ∧
    result.all Admit.good = true ∧ (w.stored = [] ∨ w.stored = Special.fields result) ∧
    Levels.within w.tag result lim = true := by
  dsimp only
  unfold Layered.step
  split
  · rename_i h
    simp at h
    dsimp only
    split
    · rename_i p
      simp [and_assoc] at p
      exact iff_of_true rfl ⟨h.1,h.2,by simpa using p⟩
    · rename_i p
      simp [and_assoc] at p
      simp
      exact fun _ _ => p
  · rename_i h
    simp at h
    simp
    intro t g
    rw [h t] at g
    contradiction
theorem pruned (v : Special.valid xs) (len : xs.length = Levels.count m)
    (valid : 0 < m ∧ m < 8) (hash : Hash) (back : Bool) (lim : Nat) (stored : List Nat) :
    let result := Levels.anchor hash m xs
    read hash back lim (cut m xs stored) = some (m,result) ↔
      Special.good (0,hash (Levels.data m xs)) ∧
      (stored = [] ∨ stored = Special.fields result) ∧ Levels.within m result lim = true := by
  have ok : xs.all Admit.good = true := List.all_eq_true.mpr fun x hx => (Admit.goodIff x).mpr (v x hx)
  have size : (Levels.anchor hash m xs).length = Levels.count m + 1 := by simp [Levels.anchor,len]
  have accepted : (Levels.anchor hash m xs).all Admit.good =
      Admit.good (0,hash (Levels.data m xs)) := by simp [Levels.anchor,ok]
  rw [read,projected v len,Option.bind_some]
  exact (checkStep _ hash back lim).trans (by
    simp [Layered.layout,Layered.make,valid.1,valid.2,len,ok,size,accepted,Admit.goodIff])

theorem validItem (ok : Special.valid xs) (n : xs.length = Levels.count m)
    (hm : m < 8) : Layered.valid 1 (cut m xs []) := by
  have size := Levels.width ok n
  have bound := (Levels.lengths hm).2.2
  have data : Inverse.Bytes (Levels.fields m xs) := by
    simp only [Inverse.Bytes, Levels.fields, Special.fields, List.mem_append,
      List.mem_flatMap,List.mem_cons,List.not_mem_nil]
    rintro b ((rfl|rfl|bad)|⟨x,hx,bb⟩|⟨x,hx,bb⟩)
    · decide
    · omega
    · contradiction
    · exact (ok x hx).2.2 b bb
    · exact Special.depth (ok x hx) b bb

  simp [Layered.valid,Wide.valid,Record.valid,cut,hm,size]
  exact ⟨by omega,data⟩
end Leaf

-- A parent adds one to the maximum child depth at each level.
namespace Parent
open Roots (Observation Hash)
open Cells.Union (Child)
open Levels (get within)
variable {xs : List Child} {hash : Hash} {lim : Nat}

def row (xs : List Child) (plain refs : List Nat) : Layered.Wire :=
  ⟨.ordinary,Union.mask xs,2*plain.length,plain,refs,[]⟩

def limit (xs : List Child) (lim : Nat) :=
  ∀ i ≤ 3, ∀ x ∈ xs, (get x.1 x.2 i).1 < lim

def labels (hash : Hash) := ∀ bs, (hash bs).length = 32 ∧ Inverse.Bytes (hash bs)

theorem perLevel (ok : Union.fits xs) (plain : List Nat) (d i : Nat) (hi : i ≤ 3) :
    (get (Union.mask xs) (Union.observe hash false xs plain d) i).1 =
    Admit.height (Union.lookup xs i) := by
  simpa [Union.output,Union.next,Nat.min_eq_right hi] using
    (Union.height (hash:=hash) (u:=false) (plain:=plain) (d2:=d) ok hi)

theorem boundary (ok : Union.fits xs) (plain : List Nat) (d : Nat) :
    within (Union.mask xs) (Union.observe hash false xs plain d) lim = true ↔ limit xs lim := by
  simp only [within,List.all_eq_true,List.mem_range,decide_eq_true_eq,limit]
  have rule (i : Nat) (hi : i ≤ 3) :
      (get (Union.mask xs) (Union.observe hash false xs plain d) i).1 ≤ lim ↔
        ∀ x ∈ xs, (get x.1 x.2 i).1 < lim := by
    simpa [Union.output,Union.next,Nat.min_eq_right hi] using
      (Union.limit (hash:=hash) (u:=false) (plain:=plain) (d2:=d) ok hi lim)
  exact ⟨fun h i hi => (rule i hi).mp (h i (by omega)),
    fun h i hi => (rule i (by omega)).mpr (h i (by omega))⟩

theorem good (ok : Union.fits xs) (h : limit xs lim) (small : lim < 65536)
    (v : labels hash) (plain : List Nat) (d : Nat) (js : List Nat)
    (indices : ∀ i ∈ js, i ≤ 3) (prev : Option (List Nat)) :
    (Levels.sweep (Union.step hash false xs plain d) js prev).all Admit.good = true := by
  induction js generalizing prev with
  | nil => rfl
  | cons j js ih =>
    have hj := indices j (by simp)
    have b := (Union.limit (hash:=hash) (u:=false) (plain:=plain) (d2:=d) ok hj lim).mpr
      (by simpa [Union.next,Nat.min_eq_right hj] using h j hj)
    rw [Union.height ok hj] at b
    rw [Levels.sweep,List.all_cons,Bool.and_eq_true,Admit.goodIff]
    exact ⟨⟨Nat.lt_of_le_of_lt b small,v _⟩,ih (fun k hk => indices k (by simp [hk])) _⟩

theorem accepted (ok : Union.fits xs) (few : xs.length ≤ 4) (plain refs : List Nat)
    (small : lim < 65536) (v : labels hash) (back : Bool) :
    Layered.step hash back lim (row xs plain refs) xs =
      some (Union.mask xs,Union.observe hash false xs plain (2*plain.length)) ↔ limit xs lim := by
  have l : Layered.layout (row xs plain refs) xs = true := by simp [Layered.layout,row,few]
  have m : Layered.make hash back (row xs plain refs) xs =
      Union.observe hash false xs plain (2*plain.length) := by
    cases back
    · rfl
    · rw [←Layered.sameRow ok l];rfl
  have all : xs.all (fun x => decide (x.1 < 8)) = true := List.all_eq_true.mpr fun x hx => decide_eq_true (ok _ hx)
  have len := Union.size (hash:=hash) (plain:=plain) (d2:=2*plain.length) (u:=false) ok
  change _ = Levels.count (Union.mask xs)+1 at len
  have hm : (row xs plain refs).tag < 8 := Union.bounded ok
  unfold Layered.step
  simp only [all,l,decide_eq_true hm,Bool.and_true,ite_true,m]
  constructor
  · intro h
    split at h
    · rename_i yes
      simp only [Bool.and_eq_true] at yes
      exact (boundary (hash:=hash) ok plain (2*plain.length)).mp yes.2
    · contradiction
  · intro h
    have g := good ok h small v plain (2*plain.length) (Levels.lower (Union.mask xs))
      (fun i hi => Nat.le_of_lt_succ (List.mem_range.mp (List.mem_filter.mp hi).1)) none
    change (Union.observe hash false xs plain (2*plain.length)).all Admit.good = true at g
    simp [row,g,len,(boundary (hash:=hash) ok plain (2*plain.length)).mpr h]

end Parent

open Roots (Observation Hash)
open Cells.Union (Child)
open Layered (Wire Item)
variable {m lim : Nat} {xs : List Observation} {h : Hash} {ps : List (List Nat)}

-- Lower-level table decoding precedes the zero-mask root check.
def decode (h : Hash) (back : Bool) (lim : Nat) (raw : List Nat) := do
  let (_,items) ← Layered.parse false false false 1 2 raw
  let cells ← items.mapM Layered.project
  Layered.build h back lim 0 cells

theorem stepFailure (back : Bool) (r : Layered.Wire) (ys : List Union.Child)
    (bad : Layered.step h back lim r ys ≠ some (r.tag,Layered.make h back r ys)) :
    Layered.step h back lim r ys = none := by
  simp only [Layered.step] at bad ⊢
  split at bad
  · split at bad <;> simp_all
  · rename_i no; simp only [no, Bool.false_eq_true, ite_false]

abbrev Payloads := List (List Nat)

def rows (m : Nat) (xs : List Observation) : Nat → Payloads → List Item
  | _,[] => [Leaf.cut m xs []]
  | b,p::rest => (⟨false,false,p,[b+1]⟩,m,[]) :: rows m xs (b+1) rest

def wires (m : Nat) (xs : List Observation) : Nat → Payloads → List Wire
  | _,[] => [⟨.branch xs,m,2*(Levels.fields m xs).length,Levels.fields m xs,[],[]⟩]
  | b,p::rest => ⟨.ordinary,m,2*p.length,p,[b+1],[]⟩ :: wires m xs (b+1) rest

def rootValues (h : Hash) (m : Nat) (xs : List Observation) : Payloads → List Observation
  | [] => Levels.anchor h m xs
  | p::rest => Union.observe h false [(m,rootValues h m xs rest)] p (2*p.length)

def suffixTable (h : Hash) (m : Nat) (xs : List Observation) : Payloads → List Child
  | [] => []
  | _::rest => (m,rootValues h m xs rest) :: suffixTable h m xs rest

def withinBudget (h : Hash) (m : Nat) (xs : List Observation) (n lim : Nat) :=
  ∀ i ≤ 3, (Levels.get m (Levels.anchor h m xs) i).1 + n ≤ lim

theorem projectRows (v : Special.valid xs) (n : xs.length = Levels.count m) (b : Nat) (ps : Payloads) :
    (rows m xs b ps).mapM Layered.project = some (wires m xs b ps) := by
  induction ps generalizing b with
  | nil => simp [rows,wires,Leaf.projected v n]
  | cons p ps ih =>
    have t : Layered.project (⟨false,false,p,[b+1]⟩,m,[]) =
        some ⟨.ordinary,m,2*p.length,p,[b+1],[]⟩ := rfl
    simp [rows,wires,t,ih]

theorem chainDepth (hm : m < 8) (h : Hash) (xs : List Observation) (ps : Payloads)
    (i : Nat) (hi : i ≤ 3) :
    (Levels.get m (rootValues h m xs ps) i).1 =
      (Levels.get m (Levels.anchor h m xs) i).1 + ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have fit : Union.fits [(m,rootValues h m xs ps)] := by simp [Union.fits,hm]
    have eq := Parent.perLevel (hash:=h) fit p (2*p.length) i hi
    simpa [rootValues,Union.mask,Union.lookup,Admit.height,ih,Nat.add_assoc] using eq

theorem parentBudget (hm : m < 8) (h : Hash) (xs : List Observation) (ps : Payloads) (lim : Nat) :
    Parent.limit [(m,rootValues h m xs ps)] lim ↔ withinBudget h m xs (ps.length+1) lim := by
  simp [Parent.limit,withinBudget]
  constructor
  · intro f i hi
    specialize f i hi
    rw [chainDepth hm h xs ps i hi] at f
    omega
  · intro f i hi
    rw [chainDepth hm h xs ps i hi]
    specialize f i hi
    omega
open Classical in
theorem parentStep (hm : m < 8) (v : Parent.labels h) (small : lim < 65536)
    (xs : List Observation) (p : List Nat) (ps : Payloads) (j : Nat) (back : Bool) :
    Layered.step h back lim ⟨.ordinary,m,2*p.length,p,[j],[]⟩ [(m,rootValues h m xs ps)] =
    if withinBudget h m xs (ps.length+1) lim then some (m,rootValues h m xs (p::ps)) else none := by
  let a := (m,rootValues h m xs ps)
  have fit : Union.fits [a] := by simp [Union.fits,a,hm]
  have mask : Union.mask [a] = m := by simp [Union.mask,a]
  let r := Parent.row [a] p [j]
  have t : r = ⟨.ordinary,m,2*p.length,p,[j],[]⟩ := by simp [r,Parent.row,mask]
  rw [←t]
  have eq := (Parent.accepted fit (by simp) p [j] small v back).trans (parentBudget hm h xs ps lim)
  split
  · rename_i ok
    rw [eq.mpr ok,mask]
    rfl
  · rename_i bad
    have layout : Layered.layout r [a] = true := by simp [r,Parent.row,Layered.layout]
    have mat : Layered.make h back r [a] = Union.observe h false [a] p (2*p.length) := by
      cases back
      · rfl
      rw [← Layered.sameRow fit layout]
      rfl
    exact stepFailure back r [a] (by rw [mat];exact mt eq.mp bad)

open Classical in
theorem buildChain (ok : Special.valid xs) (n : xs.length = Levels.count m)
    (hm : 0 < m ∧ m < 8) (v : Parent.labels h) (small : lim < 65536)
    (b : Nat) (ps : Payloads) (back : Bool) :
    Layered.build h back lim b (wires m xs b ps) =
    if withinBudget h m xs ps.length lim then some ((m,rootValues h m xs ps)::suffixTable h m xs ps) else none := by
  induction ps generalizing b with
  | nil =>
    have leaf := Leaf.pruned ok n hm h back lim []
    have g : Special.good (0,h (Levels.data m xs)) := ⟨by exact Nat.zero_lt_succ _,v _⟩
    simp only [g,true_or,true_and,Leaf.read,Leaf.projected ok n,Option.bind_some] at leaf
    have ib : Levels.within m (Levels.anchor h m xs) lim = true ↔ withinBudget h m xs 0 lim := by
      simp [Levels.within,withinBudget,List.all_eq_true,Nat.lt_succ_iff]
    simp only [wires,Layered.build,Option.bind_eq_bind,Option.pure_def,Option.bind_some,
      List.length_nil]
    split
    · rename_i yes
      simp [Layered.children,leaf.mpr (ib.mpr yes),rootValues,suffixTable]
    · rename_i no
      have e := stepFailure back ⟨.branch xs,m,2*(Levels.fields m xs).length,Levels.fields m xs,[],[]⟩ []
        (h:=h) (lim:=lim) (mt (leaf.trans ib).mp no)
      simp [Layered.children,e]
  | cons p ps ih =>
    rw [wires,Layered.build,ih,List.length_cons]
    split
    · simp [Layered.children,parentStep hm.2 v small,suffixTable]
      split <;> rfl
    · rename_i no
      have bad : ¬withinBudget h m xs (ps.length+1) lim := by
        intro yes;apply no;intro i hi;specialize yes i hi;omega
      simp [bad]

def validPayloads (ps : Payloads) := ∀ p ∈ ps, Inverse.Bytes p ∧ p.length ≤ 127

theorem wireBounds (ok : Special.valid xs) (n : xs.length = Levels.count m)
    (hm : m < 8) (b : Nat) (v : validPayloads ps) (bound : b + ps.length ≤ 254) :
    (rows m xs b ps).length = ps.length+1 ∧
    ((rows m xs b ps).flatMap (Layered.wire 1)).length ≤ 130*ps.length + 106 ∧
    ∀ c ∈ rows m xs b ps, Layered.valid 1 c := by
  induction ps generalizing b with
  | nil =>
    have good := Leaf.validItem ok n hm
    have := (Levels.lengths hm).2.2
    simp [rows,Layered.wire,Leaf.cut,Wide.many,Levels.width ok n] at good ⊢
    exact ⟨by omega,good⟩
  | cons p ps ih =>
    have len := v p (by simp)
    obtain ⟨l,k,u⟩ := ih (b+1) (fun y hy => v y (by simp [hy])) (by simp at bound;omega)
    simp only [rows,List.length_cons,l,List.flatMap_cons,List.length_append,List.forall_mem_cons]
    refine ⟨trivial,?_,?_,u⟩
    · have e : (Wide.emit 1 (b+1)).length = 1 := by rfl
      simp [Layered.wire,Wide.many,e,-List.length_flatMap]
      omega
    · simp [Layered.valid,Wide.valid,Record.valid,hm]
      simp at bound
      exact ⟨⟨by omega,len.1⟩,by omega⟩

theorem frameFits (ok : Special.valid xs) (n : xs.length = Levels.count m)
    (hm : m < 8) (bytes : validPayloads ps) (bound : ps.length ≤ 254) :
    Layered.fits 1 2 [0] (rows m xs 0 ps) := by
  obtain ⟨l,k,u⟩ := wireBounds ok n hm 0 bytes (by simpa)
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide,?_,by simp,u⟩ <;>
    simp [-List.length_flatMap] <;> omega

open Classical in
theorem decodeFrame (ok : Special.valid xs) (n : xs.length = Levels.count m)
    (hm : 0 < m ∧ m < 8) (v : Parent.labels h) (small : lim < 65536)
    (bytes : validPayloads ps) (bound : ps.length ≤ 254) (back : Bool) :
    decode h back lim (Layered.frame false false false 1 2 [0] (rows m xs 0 ps)) =
    if withinBudget h m xs ps.length lim then some ((m,rootValues h m xs ps)::suffixTable h m xs ps) else none := by
  unfold decode
  rw [Layered.roundtrip _ _ _ _ _ _ _ (frameFits ok n hm.2 bytes bound)]
  simp only [Option.bind_eq_bind,Option.bind_some,projectRows ok n]
  exact buildChain ok n hm v small 0 ps back

theorem strictRejects (ok : Special.valid xs) (n : xs.length = Levels.count m)
    (hm : 0 < m ∧ m < 8) (v : Parent.labels h) (small : lim < 65536)
    (bytes : validPayloads ps) (bound : ps.length ≤ 254) (back : Bool) :
    Layered.load h back lim false false false 1 2
      (Layered.frame false false false 1 2 [0] (rows m xs 0 ps)) = none := by
  have nz : m ≠ 0 := Nat.ne_of_gt hm.1
  unfold Layered.load
  rw [Layered.roundtrip _ _ _ _ _ _ _ (frameFits ok n hm.2 bytes bound)]
  simp [projectRows ok n,Layered.roots,buildChain ok n hm v small,Layered.children,nz]

end Cells.PrunedChain

#print axioms Cells.PrunedChain.Leaf.chunk
#print axioms Cells.PrunedChain.Leaf.labels
#print axioms Cells.PrunedChain.Leaf.payload
#print axioms Cells.PrunedChain.Leaf.depth
#print axioms Cells.PrunedChain.Leaf.restore
#print axioms Cells.PrunedChain.Leaf.projected
#print axioms Cells.PrunedChain.Leaf.checkStep
#print axioms Cells.PrunedChain.Leaf.pruned
#print axioms Cells.PrunedChain.Leaf.validItem
#print axioms Cells.PrunedChain.Parent.perLevel
#print axioms Cells.PrunedChain.Parent.boundary
#print axioms Cells.PrunedChain.Parent.good
#print axioms Cells.PrunedChain.Parent.accepted
#print axioms Cells.PrunedChain.stepFailure
#print axioms Cells.PrunedChain.projectRows
#print axioms Cells.PrunedChain.chainDepth
#print axioms Cells.PrunedChain.parentBudget
#print axioms Cells.PrunedChain.parentStep
#print axioms Cells.PrunedChain.buildChain
#print axioms Cells.PrunedChain.wireBounds
#print axioms Cells.PrunedChain.frameFits
#print axioms Cells.PrunedChain.decodeFrame
#print axioms Cells.PrunedChain.strictRejects

-- The leaf follows both parents and stores depth 258 in big-endian order.
open Cells.PrunedChain in
#guard (rows 1 [(258,List.replicate 32 7)] 0 [[4],[5]]).map (fun c => c.1.refs) == [[1],[2],[]]
open Cells.PrunedChain in
#guard ((Leaf.cut 1 [(258,List.replicate 32 7)] []).1.payload.drop 34) == [1,2]
