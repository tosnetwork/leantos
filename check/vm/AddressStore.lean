import Machine

namespace Machine.AddressStore
open Machine.Address

-- Non-null slice with a standard 100 prefix. x encodes the workchain.
-- The prefix parser succeeds and all references are readable.
def cpp (k x n r b : Nat) := valid k 3 (1024+x) n r b
def rust (n r b u : Nat) := decide (n ≤ 1023-b ∧ r ≤ 4-u)

variable {k x n r b u : Nat}

theorem exact (hk : 12 ≤ k) (hx : x < 256) :
    cpp k x n r b = true ↔ n = 267 ∧ r = 0 ∧ b ≤ 756 := by
  have a : accepted k (1024+x) = true := by
    simp [accepted,show ¬1024+x < 512 by omega,show 1024+x < 1280 by omega]
  simp [cpp,valid,fits,a,load,standard x hx,show ¬k < 12 by omega]
  omega

theorem contains (hk : 12 ≤ k) (hx : x < 256)
    (h : cpp k x n r b = true) : rust n r b u = true := by
  have := (exact hk hx).mp h
  simp [rust]
  omega

theorem different (hk : 12 ≤ k) (hx : x < 256) (hn : 267 ≤ n) (hu : u ≤ 4) :
    cpp k x n r b ≠ rust n r b u ↔
      (267 < n ∨ 0 < r) ∧ b+n ≤ 1023 ∧ u+r ≤ 4 := by
  have := @contains k x n r b u hk hx
  have hc := @exact k x n r b hk hx
  unfold rust at *
  simp only [decide_eq_true_eq] at *
  cases e : cpp k x n r b <;> rw [e] at hc this <;> simp_all <;> omega

-- Cells are represented by data bits and ordered reference identities.
abbrev Payload := List Bool × List Nat

inductive Result where
  | stored (builder : Payload) (flag : Option Bool)
  | restored (slice builder : Payload)
  | overflow
  deriving DecidableEq

def finish (dst src : Payload) (quiet ok : Bool) : Result :=
  if ok then .stored (dst.1 ++ src.1, dst.2 ++ src.2) (if quiet then some false else none)
  else if quiet then .restored src dst else .overflow

theorem resultDiff (dst src : Payload) (q : Bool)
    (hk : 12 ≤ k) (hx : x < 256) (hn : 267 ≤ src.1.length) (hu : dst.2.length ≤ 4) :
    finish dst src q (cpp k x src.1.length src.2.length dst.1.length) ≠
      finish dst src q (rust src.1.length src.2.length dst.1.length dst.2.length) ↔
      (267 < src.1.length ∨ 0 < src.2.length) ∧
      dst.1.length + src.1.length ≤ 1023 ∧ dst.2.length + src.2.length ≤ 4 := by
  rw [← different hk hx hn hu]
  suffices h : ∀ a b, finish dst src q a ≠ finish dst src q b ↔ a ≠ b from h _ _
  intro a b
  cases a <;> cases b <;> cases q <;> simp [finish]

#guard cpp 12 255 267 0 756
#guard !cpp 15 0 268 0 755
#guard rust 268 0 755 4
#guard !rust 268 0 756 0
#guard rust 267 1 756 3
#guard !rust 267 1 756 4
#guard finish ([true],[3]) ([false],[2]) true true =
  .stored ([true,false],[3,2]) (some false)
#guard finish ([],[3]) ([],[2]) true false = .restored ([],[2]) ([],[3])

#print axioms exact
#print axioms contains
#print axioms different
#print axioms resultDiff

-- MsgMetadata with a 4-bit constructor, uint32 depth, standard address
-- without anycast and uint64 logical time. Observe the entire remainder.
def readTime (p : Payload) : List Bool × Payload :=
  let rest := p.1.drop 303
  (rest.take 64, rest.drop 64, p.2)

def message (header addr tail stamp : List Bool) (refs : List Nat) : Payload :=
  (header ++ addr ++ tail ++ stamp,refs)

variable (header addr tail stamp : List Bool) (refs : List Nat)

theorem readBack (hh : header.length = 36) (ha : addr.length = 267) :
    readTime (message header addr tail stamp refs) =
      ((tail ++ stamp).take 64,(tail ++ stamp).drop 64,refs) := by
  have w : (header ++ addr).length = 303 := by simp [hh,ha]
  unfold readTime message
  simp only [List.append_assoc (header ++ addr),← w,List.drop_left]

theorem cleanEnd (hh : header.length = 36) (ha : addr.length = 267)
    (hs : stamp.length = 64) :
    readTime (message header addr tail stamp refs) = (stamp,[],[]) ↔
      tail = [] ∧ refs = [] := by
  rw [readBack _ _ _ _ _ hh ha]
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,r⟩
    have s := congrArg List.length h
    simp only [List.length_drop,List.length_append,hs,List.length_nil] at s
    exact ⟨List.length_eq_zero_iff.mp (by omega),r⟩
  · rintro ⟨rfl,rfl⟩
    simp [← hs]

theorem maskedTail (hh : header.length = 36) (ha : addr.length = 267)
    (hs : stamp.length = 64) :
    readTime (message header addr stamp stamp []) = (stamp,stamp,[]) := by
  rw [readBack _ _ _ _ _ hh ha]
  simp [← hs]

theorem strictEnd (hk : 12 ≤ k) (hx : x < 256)
    (hh : header.length = 36) (ha : addr.length = 267) (hs : stamp.length = 64) :
    cpp k x (addr ++ tail).length refs.length header.length = true ↔
      readTime (message header addr tail stamp refs) = (stamp,[],[]) := by
  rw [exact hk hx,cleanEnd _ _ _ _ _ hh ha hs]
  simp [hh,ha]

theorem appendFits (hh : header.length = 36) (ha : addr.length = 267)
    (hs : stamp.length = 64) :
    rust (addr ++ tail).length refs.length header.length 0 = true ∧
      (message header addr tail stamp refs).1.length ≤ 1023 ↔
      tail.length ≤ 656 ∧ refs.length ≤ 4 := by
  simp [rust,message,hh,ha,hs]
  omega

theorem lateOverflow (hh : header.length = 36) (ha : addr.length = 267)
    (hs : stamp.length = 64) :
    rust (addr ++ tail).length refs.length header.length 0 = true ∧
      1023 < (message header addr tail stamp refs).1.length ↔
      657 ≤ tail.length ∧ tail.length ≤ 720 ∧ refs.length ≤ 4 := by
  simp [rust,message,hh,ha,hs]
  omega

#guard rust (267+720) 4 36 0
#guard !rust (267+721) 0 36 0
#guard readTime (message (List.replicate 36 false) (List.replicate 267 true)
  [] (List.replicate 64 true) [9]) = (List.replicate 64 true,[],[9])

#print axioms readBack
#print axioms cleanEnd
#print axioms maskedTail
#print axioms strictEnd
#print axioms appendFits
#print axioms lateOverflow

-- Shared standard-address domain of the two host readers. Keep the
-- numeric fields as wire bits, including the signed workchain byte.
structure Fields where
  depth : List Bool
  account : List Bool
  time : List Bool
  deriving DecidableEq, Repr

def Fields.valid (v : Fields) :=
  v.depth.length = 32 ∧ v.account.length = 264 ∧ v.time.length = 64

def packMeta (v : Fields) : List Bool :=
  [false,false,false,false] ++ v.depth ++ [true,false,false] ++ v.account ++ v.time

def unpackMeta (p : Payload) : Option (Fields × Payload) :=
  let bits := p.1
  let d := bits.drop 4
  let a := d.drop 32
  let id := a.drop 3
  let t := id.drop 264
  if bits.take 4 = [false,false,false,false] ∧ a.take 3 = [true,false,false] ∧
      367 ≤ bits.length then
    some (⟨d.take 32,id.take 264,t.take 64⟩,t.drop 64,p.2)
  else none

theorem metaLength (v : Fields) (h : v.valid) : (packMeta v).length = 367 := by
  simp [packMeta,h.1,h.2.1,h.2.2]

theorem metaRead (v : Fields) (h : v.valid) (suffix : List Bool) :
    unpackMeta (packMeta v ++ suffix,refs) = some (v,suffix,refs) := by
  simp only [unpackMeta,packMeta,List.append_assoc,← h.1,← h.2.1,← h.2.2]
  simp
  obtain ⟨_,_,_⟩ := h
  omega

theorem metaWrite (p : Payload) (v : Fields) (rest : Payload)
    (ok : unpackMeta p = some (v,rest)) :
    v.valid ∧ (packMeta v ++ rest.1,rest.2) = p := by
  obtain ⟨bits,rs⟩ := p
  simp only [unpackMeta] at ok
  split at ok
  next h =>
    obtain ⟨tag,addr,len⟩ := h
    cases ok
    constructor
    · simp only [Fields.valid,List.length_take,List.length_drop]
      omega
    · simp only [packMeta,← tag,← addr,List.append_assoc,List.take_append_drop]
  next => contradiction

theorem metaIff (p : Payload) (v : Fields) (rest : Payload) :
    unpackMeta p = some (v,rest) ↔ v.valid ∧ (packMeta v ++ rest.1,rest.2) = p := by
  refine ⟨metaWrite p v rest,?_⟩
  rintro ⟨h,rfl⟩
  exact metaRead _ v h _

theorem metaTruncated (p : Payload) (h : p.1.length < 367) : unpackMeta p = none := by
  simp [unpackMeta,Nat.not_le.mpr h]

theorem metaRemainder (p : Payload) (v : Fields) (rest : Payload)
    (ok : unpackMeta p = some (v,rest)) :
    readTime p = (v.time,rest) := by
  obtain ⟨h,rfl⟩ := metaWrite p v rest ok
  simp only [readTime,packMeta,List.append_assoc]
  have w : (([false,false,false,false] ++ v.depth) ++ [true,false,false] ++ v.account).length = 303 := by
    simp [h.1,h.2.1]
  simp only [← w,← h.2.2]
  simp

#guard unpackMeta (List.replicate 367 false,[]) = none
#guard unpackMeta (List.replicate 367 true,[]) = none
#guard unpackMeta (packMeta ⟨List.replicate 32 false,List.replicate 264 false,
  List.replicate 64 true⟩ ++ [true],[1]) =
  some (⟨List.replicate 32 false,List.replicate 264 false,List.replicate 64 true⟩,[true],[1])

#print axioms metaLength
#print axioms metaRead
#print axioms metaWrite
#print axioms metaIff
#print axioms metaTruncated
#print axioms metaRemainder
end Machine.AddressStore
