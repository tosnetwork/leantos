import InclusionMeta
import QueueLabels

namespace Materialize.Pending
open QueueLabels Cells.SharedGraph.Multiple SharedView Inclusion

structure Leaf where
  key : Nat
  -- Leaf augmentation. An explicit emitted_lt overrides the message creation time.
  leafTime : Nat
  enqueued : Nat
  fee : Nat
  deriving DecidableEq, Repr

def bitsAt (v : View) (i : Nat) (path : List Nat) : Option (Bits × Nat) := do
  let (false,odd,0::0::xs,n) ← v.read (i,path) | none
  let bits := xs.flatMap (pack 8)
  if odd then
    let true::rest ← pure (bits.reverse.dropWhile (!·)) | none
    return (rest.reverse,n)
  return (bits,n)

-- Regular intermediate addresses. Version two metadata remains opaque.
def amount (v : View) (i : Nat) (path : List Nat) : Option Nat := do
  let (bits,1) ← bitsAt v i path | none
  let (version,bs) ← field 4 bits
  guard (version == 4 || version == 5)
  let (a,cs) ← field 8 bs
  let (b,ds) ← field 8 cs
  guard (a ≤ 96 && b ≤ 96)
  let (w,es) ← field 4 ds
  let (f,tail) ← field (w*8) es
  guard (if version == 4 then tail.isEmpty else tail.length ≥ 2)
  return f

def walk (v : View) (i : Nat) : Nat → Cursor → List Nat → Option (List Leaf)
  | 0,_,_ => none
  | fuel+1,c,p => do
    let (bits,n) ← bitsAt v i p
    let (d,rest) ← extend c bits
    let (time,tail) ← field 64 rest
    if d.left == 0 then
      guard (n == 1 && d.key.length == 352)
      let (t,[]) ← field 64 tail | none
      let fee ← amount v i (p ++ [0])
      return [⟨value d.key,time,t,fee⟩]
    guard (n == 2 && tail.isEmpty)
    let l ← walk v i fuel (← descend d false) (p ++ [0])
    let r ← walk v i fuel (← descend d true) (p ++ [1])
    return l ++ r

def leaves (v : View) (i : Nat) : Option (List Leaf) := do
  let (b::_,n) ← bitsAt v i [0] | none
  if !b then return []
  guard (0 < n)
  walk v i 353 start [0,0]

abbrev Labels := List (Nat × (String × String))

def pending (labels : Labels) (v : View) (i : Nat) : Option (List String) := do
  let xs ← leaves v i
  xs.mapM fun x => do
    let (msg,env) ← labels.lookup x.key
    return msg ++ ":" ++ env ++ ":" ++ toString x.leafTime ++ ":" ++ toString x.fee

def load (c : Catalog) (labels : Labels) (p : Reencode.Packet) (i : Nat) : Option Source := do
  let m ← ticket c (view p) i
  let k ← target p i [0]
  let rows ← pending labels (view p) i
  return ⟨p,i,m,[(k,rows)]⟩

theorem ordered {p q : Reencode.Packet} (cert : Agreement p q) (i : Nat) :
    leaves (view p) i = leaves (view q) i := by
  rw [identical cert]

theorem pair (c : Catalog) (labels : Labels) {p q : Reencode.Packet}
    (cert : Agreement p q) (i : Nat) {s : Source} (ok : load c labels p i = some s) :
    ∃ t, load c labels q i = some t ∧ Related s t := by
  unfold load at *
  rw [←identical cert,route cert.right]
  cases a : ticket c (view p) i with
  | none => simp [a] at ok
  | some m =>
    cases b : target p i [0] with
    | none => simp [a,b] at ok
    | some k =>
      cases e : pending labels (view p) i with
      | none => simp [a,b,e] at ok
      | some xs =>
        simp [a,b,e] at ok
        subst s
        refine ⟨⟨q,i,m,[(Cells.Reindex.slot cert.toRight k,xs)]⟩,rfl,cert,rfl,rfl,?_⟩
        intro j h
        change target p i [0] = some j at h
        rw [b] at h
        cases h
        simp

theorem status (c : Catalog) (labels : Labels) {p q : Reencode.Packet}
    (cert : Agreement p q) (i : Nat) :
    load c labels p i = none ↔ load c labels q i = none := by
  constructor
  · intro fail
    cases e : load c labels q i with
    | none => rfl
    | some t =>
      obtain ⟨_,h,_⟩ := pair c labels (p := q) (q := p) ⟨cert.toLeft,cert.toRight,cert.left,cert.right⟩ i e
      rw [fail] at h
      contradiction
  · intro fail
    cases e : load c labels p i with
    | none => rfl
    | some s =>
      obtain ⟨_,h,_⟩ := pair c labels cert i e
      rw [fail] at h
      contradiction

abbrev Selection := Reencode.Packet × Nat

def paired (a b : Selection) := a.2 = b.2 ∧ Nonempty (Agreement a.1 b.1)

inductive Aligned : List Selection → List Selection → Prop where
  | nil : Aligned [] []
  | cons {x y xs ys} : paired x y → Aligned xs ys → Aligned (x::xs) (y::ys)

def readAll (c : Catalog) (labels : Labels) (xs : List Selection) :=
  xs.mapM fun x => load c labels x.1 x.2

theorem together (c : Catalog) (labels : Labels) {a b : List Selection}
    (h : Aligned a b) {xs : List Source} (ok : readAll c labels a = some xs) :
    ∃ ys, readAll c labels b = some ys ∧ Matched xs ys := by
  induction h generalizing xs with
  | nil =>
    simp [readAll] at ok
    subst xs
    exact ⟨[],rfl,.nil⟩
  | @cons x y a b one _ ih =>
    obtain ⟨r,⟨cert⟩⟩ := one
    cases e : load c labels x.1 x.2 with
    | none => simp [readAll,List.mapM_cons,e] at ok
    | some s =>
      cases z : readAll c labels a with
      | none =>
        unfold readAll at z
        simp [readAll,List.mapM_cons,e,z] at ok
      | some tail =>
        obtain ⟨t,et,rel⟩ := pair c labels cert x.2 e
        obtain ⟨ys,ey,m⟩ := ih z
        rw [r] at et
        unfold readAll at z ey
        simp [readAll,List.mapM_cons,e,z] at ok
        subst xs
        exact ⟨t::ys,by simp [readAll,List.mapM_cons,et,ey],.cons rel m⟩

open PairedHistory.Readback.Receipts.Reopen

theorem replay (c : Catalog) (labels : Labels) {a b : List Selection}
    (h : Aligned a b) {xs : List Source} (ok : readAll c labels a = some xs)
    {p : Snapshot} (got : snapshot xs = some p) (x : Snapshot) (before after : List Snapshot) :
    ∃ ys, readAll c labels b = some ys ∧ snapshot ys = some p ∧
      scan x (before ++ p::p::after) = scan x (before ++ p::after) := by
  obtain ⟨ys,ey,m⟩ := together c labels h ok
  exact ⟨ys,ey,(snapshotEq m).symm.trans got,duplicate x p before after⟩

-- The v2 fixture has emitted_lt 24000012, fee 6054 and no metadata.
private def envelope (odd : Bool) (bytes : List Nat) : View :=
  ⟨fun _ => some (false,odd,0::0::bytes,1),fun _ _ => False⟩

#guard amount (envelope true [0x50,0x06,0x02,0x17,0xa6,0x80,0,0,0,0,0xb7,0x1b,0x06,0x20]) 0 [] == some 6054
#guard amount (envelope false [0x40,0x06,0x02,0x17,0xa6]) 0 [] == some 6054
#guard amount (envelope false [0x40,0x06,0x00]) 0 [] == some 0
#guard amount (envelope false [0x40,0x06,0x02,0x17]) 0 [] == none
#guard amount (envelope false [0x50,0x06,0x02,0x17,0xa6]) 0 [] == none

end Materialize.Pending
#print axioms Materialize.Pending.ordered
#print axioms Materialize.Pending.pair
#print axioms Materialize.Pending.together
#print axioms Materialize.Pending.replay
#print axioms Materialize.Pending.status
