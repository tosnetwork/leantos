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

-- Start after the v2 tag, routing addresses and forwarding fee.
-- The message reference is consumed before the two optional fields.
def putOpt (put : α → List Bool) : Option α → List Bool
  | none => [false]
  | some v => true :: put v

def getOpt (get : Payload → Option (α × Payload)) (p : Payload) :
    Option (Option α × Payload) :=
  match p.1 with
  | [] => none
  | false :: bs => some (none,bs,p.2)
  | true :: bs => (get (bs,p.2)).map fun (v,r) => (some v,r)

def Encodes (put : α → List Bool) (get : Payload → Option (α × Payload))
    (valid : α → Prop) : Prop :=
  ∀ p v r, get p = some (v,r) ↔ valid v ∧ (put v ++ r.1,r.2) = p

def optValid (valid : α → Prop) : Option α → Prop
  | none => True
  | some v => valid v

theorem optionalCodec {put : α → List Bool} {get : Payload → Option (α × Payload)}
    {valid : α → Prop} (h : Encodes put get valid) :
    Encodes (putOpt put) (getOpt get) (optValid valid) := by
  rintro ⟨_ | ⟨b,bs⟩,rs⟩ v r
  · cases v <;> simp [getOpt,putOpt]
  cases b <;> cases v <;> simp [getOpt,putOpt,optValid,Option.map_eq_some_iff,h _ _ _]
  all_goals cases r <;> simp [Prod.ext_iff,eq_comm]

def getTime (p : Payload) : Option (List Bool × Payload) :=
  if 64 ≤ p.1.length then some (p.1.take 64,p.1.drop 64,p.2) else none

theorem timeCodec : Encodes id getTime (fun t => t.length = 64) := by
  rintro ⟨bits,rs⟩ t ⟨suffix,refs'⟩
  constructor
  · simp only [getTime]
    split
    · intro e
      cases e
      simp [Nat.min_eq_left (by assumption : 64 ≤ bits.length)]
    · simp
  · rintro ⟨h,e⟩
    cases e
    simp [getTime,← h]

abbrev EnvelopeTail := Nat × Option (List Bool) × Option Fields

def tailValid (v : EnvelopeTail) :=
  optValid (fun t : List Bool => t.length = 64) v.2.1 ∧ optValid Fields.valid v.2.2

def putTail (v : EnvelopeTail) (r : Payload) : Payload :=
  (putOpt id v.2.1 ++ putOpt packMeta v.2.2 ++ r.1,v.1 :: r.2)

def getTail (p : Payload) : Option (EnvelopeTail × Payload) := do
  let msg :: rs := p.2 | none
  let (time,mid) ← getOpt getTime (p.1,rs)
  let (md,rest) ← getOpt unpackMeta mid
  return ((msg,time,md),rest)

theorem tailCodec (p : Payload) (v : EnvelopeTail) (r : Payload) :
    getTail p = some (v,r) ↔ tailValid v ∧ putTail v r = p := by
  obtain ⟨bits,rs⟩ := p
  obtain ⟨msg,time,md⟩ := v
  cases rs with
  | nil => simp [getTail,putTail]
  | cons i rs =>
    have ht := optionalCodec timeCodec
    have hm := optionalCodec (show Encodes packMeta unpackMeta Fields.valid from metaIff)
    simp [getTail,Option.bind_eq_some_iff,ht _ _ _,hm _ _ _,tailValid,putTail,List.append_assoc]

    constructor
    · rintro ⟨a,m,b,⟨ha,he,hb⟩,d,⟨hd,hm',hr⟩,hi,rfl,rfl⟩
      exact ⟨⟨ha,hd⟩,by rw [hm',he],hi.symm,hr.trans hb⟩
    · rintro ⟨⟨ht',hd⟩,he,hi,hr⟩
      exact ⟨time,_,_,⟨ht',he,rfl⟩,md,⟨hd,rfl,hr⟩,hi.symm,rfl,rfl⟩

def completeTail (p : Payload) : Option EnvelopeTail := do
  let (v,rest) ← getTail p
  if rest = ([],[]) then some v else none

theorem completeIff (p : Payload) (v : EnvelopeTail) :
    completeTail p = some v ↔ tailValid v ∧ putTail v ([],[]) = p := by
  unfold completeTail
  cases e : getTail p with
  | none => simp [← tailCodec,e]
  | some pair =>
    obtain ⟨u,r⟩ := pair
    rw [← tailCodec,e]
    by_cases h : r = ([],[]) <;> simp [h]

theorem noMessage (bits : List Bool) : getTail (bits,[]) = none := by
  simp [getTail]

theorem tailRefs (p : Payload) (v : EnvelopeTail) (r : Payload)
    (ok : getTail p = some (v,r)) : p.2 = v.1 :: r.2 := by
  rw [← ((tailCodec p v r).mp ok).2]
  rfl

#guard getTail ([false,false,true],[3,7]) = some ((3,none,none),[true],[7])
#guard completeTail ([false,false],[3]) = some (3,none,none)
#guard completeTail ([false,false],[3,7]) = none
#guard getTail ([true,false],[3]) = none
#guard getTail ([false,true],[3]) = none

#print axioms optionalCodec
#print axioms timeCodec
#print axioms tailCodec
#print axioms completeIff
#print axioms noMessage
#print axioms tailRefs

-- Structural decoding above admits two absent fields. Both pinned
-- writers use tag 4 for that case and the v2 reader rejects it.
def usesV2 (v : EnvelopeTail) := v.2.1.isSome || v.2.2.isSome

def readEnvelopeEnd (v2 : Bool) (p : Payload) : Option EnvelopeTail :=
  if v2 then (completeTail p).filter usesV2
  else match p with
    | ([],[msg]) => some (msg,none,none)
    | _ => none

theorem v2Iff (p : Payload) (v : EnvelopeTail) :
    readEnvelopeEnd true p = some v ↔
      (tailValid v ∧ putTail v ([],[]) = p) ∧ usesV2 v = true := by
  simp [readEnvelopeEnd,Option.filter_eq_some_iff,completeIff]

theorem envelopeRound (v : EnvelopeTail) (h : tailValid v) :
    readEnvelopeEnd (usesV2 v) (if usesV2 v then putTail v ([],[]) else ([],[v.1])) =
      some v := by
  cases e : usesV2 v
  · obtain ⟨m,_ | t,_ | d⟩ := v <;> simp [usesV2] at e <;> rfl
  · simp [v2Iff,h,e]

#guard readEnvelopeEnd true ([false,false],[7]) = none
#guard readEnvelopeEnd false ([],[7]) = some (7,none,none)

#print axioms v2Iff
#print axioms envelopeRound

-- Fixed-width, most significant bit first.
def wireNat (xs : List Bool) := xs.foldl (fun n b => 2*n + b.toNat) 0

def wireBits : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, x => wireBits n (x/2) ++ [decide (x%2 = 1)]

theorem wireLength (n x : Nat) : (wireBits n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [wireBits,ih]

theorem wireRound (n x : Nat) (h : x < 2^n) : wireNat (wireBits n x) = x := by
  induction n generalizing x with
  | zero => simp at h; subst x; rfl
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have half := ih (x/2) (by omega)
    unfold wireNat at *
    simp only [wireBits,List.foldl_append,List.foldl_cons,List.foldl_nil,half]
    by_cases b : x%2 = 1 <;> simp [b] <;> omega

structure Routing where
  current : Nat
  nextHop : Nat
  width : Nat
  fee : Nat
  deriving DecidableEq, Repr

def Routing.valid (a : Routing) : Prop :=
  a.current ≤ 96 ∧ a.nextHop ≤ 96 ∧ a.width < 16 ∧ a.fee < 2^(8*a.width) ∧
    (a.width = 0 ∨ 2^(8*(a.width-1)) ≤ a.fee)

instance (a : Routing) : Decidable a.valid := by unfold Routing.valid; infer_instance

def putRoute (a : Routing) :=
  wireBits 8 a.current ++ wireBits 8 a.nextHop ++ wireBits 4 a.width ++
    wireBits (8*a.width) a.fee

def getRoute (bits : List Bool) : Option (Routing × List Bool) :=
  let b := bits.drop 8
  let c := b.drop 8
  let d := c.drop 4
  let n := wireNat (c.take 4)
  let a : Routing := ⟨wireNat (bits.take 8), wireNat (b.take 8), n, wireNat (d.take (8*n))⟩
  if 20 + 8*n ≤ bits.length ∧ a.valid then some (a,d.drop (8*n)) else none

theorem wireTake (n x : Nat) (xs : List Bool) :
    (wireBits n x ++ xs).take n = wireBits n x := by
  simpa only [wireLength] using List.take_left (l₁ := wireBits n x) (l₂ := xs)

theorem wireDrop (n x : Nat) (xs : List Bool) :
    (wireBits n x ++ xs).drop n = xs := by
  simpa only [wireLength] using List.drop_left (l₁ := wireBits n x) (l₂ := xs)

theorem routeRound (a : Routing) (xs : List Bool) (h : a.valid) :
    getRoute (putRoute a ++ xs) = some (a,xs) := by
  obtain ⟨cur,nxt,w,fee,minimal⟩ := h
  have c := wireRound 8 a.current (by omega)
  have b := wireRound 8 a.nextHop (by omega)
  have n := wireRound 4 a.width w
  have f := wireRound _ _ fee
  simp only [getRoute,putRoute,List.append_assoc,wireDrop,wireTake,c,b,n,f]
  simp only [List.length_append,wireLength]
  split
  · rfl
  · rename_i bad
    exact False.elim (bad ⟨by omega,⟨cur,nxt,w,fee,minimal⟩⟩)

#print axioms wireLength
#print axioms wireRound
#print axioms wireTake
#print axioms wireDrop
#print axioms routeRound

def putRegular (a : Routing) (v : EnvelopeTail) : Payload :=
  let body := if usesV2 v then putTail v ([],[]) else ([],[v.1])
  ([false,true,false,usesV2 v] ++ (putRoute a ++ body.1),body.2)

def getRegular (p : Payload) : Option (Routing × EnvelopeTail) := do
  let false :: true :: false :: v2 :: bits := p.1 | none
  let (a,rest) ← getRoute bits
  let v ← readEnvelopeEnd v2 (rest,p.2)
  return (a,v)

theorem regularRound (a : Routing) (v : EnvelopeTail) (ha : a.valid) (hv : tailValid v) :
    getRegular (putRegular a v) = some (a,v) := by
  have h := envelopeRound v hv
  have empty : getRoute (putRoute a) = some (a,[]) := by simpa using routeRound a [] ha
  cases e : usesV2 v <;>
    simp only [e,Bool.false_eq_true,ite_false,ite_true] at h <;>
    simp [putRegular,e,getRegular,routeRound a _ ha,empty,h]

theorem invalidRoute (a : Routing) (xs : List Bool) (w : a.width < 16)
    (c : a.current < 256) (n : a.nextHop < 256) (f : a.fee < 2^(8*a.width))
    (bad : ¬ a.valid) : getRoute (putRoute a ++ xs) = none := by
  simp only [getRoute,putRoute,List.append_assoc,wireDrop,wireTake,wireRound 8 _ c,
    wireRound 8 _ n,wireRound 4 _ w,wireRound _ _ f]
  simp [bad]

#guard getRoute (putRoute ⟨96,0,0,0⟩) = some (⟨96,0,0,0⟩,[])
#guard getRoute (putRoute ⟨97,0,0,0⟩) = none
#guard getRoute (putRoute ⟨0,97,0,0⟩) = none
#guard getRoute (putRoute ⟨0,96,2,255⟩) = none
#guard getRoute (putRoute ⟨0,96,2,256⟩) = some (⟨0,96,2,256⟩,[])
#guard getRoute (putRoute ⟨0,96,15,2^120-1⟩) = some (⟨0,96,15,2^120-1⟩,[])

#print axioms regularRound
#print axioms invalidRoute

-- Simple and extended workchains are represented by their raw signed
-- wire words, so the original width is observable even for small IDs.
inductive Hop where
  | regular (count : Nat)
  | named (extended : Bool) (workchain prefixWord : Nat)
  deriving DecidableEq, Repr

def wcWidth (extended : Bool) := if extended then 32 else 8

def Hop.valid : Hop → Prop
  | .regular k => k ≤ 96
  | .named e wc word => wc < 2^wcWidth e ∧ word < 2^64

def putHop : Hop → List Bool
  | .regular k => false :: wireBits 7 k
  | .named e wc word => true :: e :: (wireBits (wcWidth e) wc ++ wireBits 64 word)

def getHop : List Bool → Option (Hop × List Bool)
  | false :: xs =>
    let k := wireNat (xs.take 7)
    if 7 ≤ xs.length ∧ k ≤ 96 then some (.regular k,xs.drop 7) else none
  | true :: e :: xs =>
    let n := wcWidth e
    let ys := xs.drop n
    if n+64 ≤ xs.length then
      some (.named e (wireNat (xs.take n)) (wireNat (ys.take 64)),ys.drop 64)
    else none
  | _ => none

theorem hopRound (a : Hop) (xs : List Bool) (ok : a.valid) :
    getHop (putHop a ++ xs) = some (a,xs) := by
  cases a with
  | regular k =>
    change k ≤ 96 at ok
    simp only [putHop,List.cons_append,getHop,wireTake,wireDrop,wireRound 7 k (by omega)]
    simp [wireLength,ok]
  | named e wc word =>
    obtain ⟨w,p⟩ := ok
    simp only [putHop,List.cons_append,List.append_assoc,getHop,wireTake,wireDrop,
      wireRound _ _ w,wireRound _ _ p]
    simp [wireLength]

theorem hopUnique (a b : Hop) (x y : List Bool) (ha : a.valid) (hb : b.valid)
    (same : putHop a ++ x = putHop b ++ y) : a = b ∧ x = y := by
  have h := hopRound a x ha
  rw [same,hopRound b y hb] at h
  simpa using (Eq.symm h)

def putPair (a b : Hop) := putHop a ++ putHop b

def getPair (bits : List Bool) : Option (Hop × Hop × List Bool) := do
  let (a,mid) ← getHop bits
  let (b,rest) ← getHop mid
  return (a,b,rest)

theorem pairRound (a b : Hop) (xs : List Bool) (ha : a.valid) (hb : b.valid) :
    getPair (putPair a b ++ xs) = some (a,b,xs) := by
  simp [putPair,getPair,List.append_assoc,hopRound a _ ha,hopRound b _ hb]

theorem hopSize (a : Hop) :
    (putHop a).length = 8 ∨ (putHop a).length = 74 ∨ (putHop a).length = 98 := by
  cases a with
  | regular => simp [putHop,wireLength]
  | named e _ _ => cases e <;> simp [putHop,wireLength,wcWidth]

#print axioms hopRound
#print axioms hopUnique
#print axioms pairRound
#print axioms hopSize

structure PathFields where
  first : Hop
  second : Hop
  width : Nat
  fee : Nat
  deriving DecidableEq, Repr

def PathFields.valid (a : PathFields) :=
  a.first.valid ∧ a.second.valid ∧ a.width < 16 ∧ a.fee < 2^(8*a.width) ∧
    (a.width = 0 ∨ 2^(8*(a.width-1)) ≤ a.fee)

def putPath (a : PathFields) :=
  putPair a.first a.second ++ (wireBits 4 a.width ++ wireBits (8*a.width) a.fee)

def getPath (bits : List Bool) : Option (PathFields × List Bool) := do
  let (a,b,c) ← getPair bits
  let n := wireNat (c.take 4)
  let d := c.drop 4
  let fee := wireNat (d.take (8*n))
  if 4+8*n ≤ c.length ∧ (n = 0 ∨ 2^(8*(n-1)) ≤ fee) then
    return (⟨a,b,n,fee⟩,d.drop (8*n))
  else none

theorem pathRound (a : PathFields) (xs : List Bool) (ok : a.valid) :
    getPath (putPath a ++ xs) = some (a,xs) := by
  obtain ⟨ha,hb,w,f,m⟩ := ok
  unfold putPath getPath
  rw [List.append_assoc,pairRound _ _ _ ha hb]
  simp only [Option.bind,Bind.bind,List.append_assoc,wireTake,wireDrop,
    wireRound 4 _ w,wireRound _ _ f]
  simp [m,wireLength]

def putEnvelope (a : PathFields) (v : EnvelopeTail) : Payload :=
  let body := if usesV2 v then putTail v ([],[]) else ([],[v.1])
  ([false,true,false,usesV2 v] ++ (putPath a ++ body.1),body.2)

def getEnvelope (p : Payload) : Option (PathFields × EnvelopeTail) := do
  let false :: true :: false :: v2 :: bits := p.1 | none
  let (a,rest) ← getPath bits
  let v ← readEnvelopeEnd v2 (rest,p.2)
  return (a,v)

theorem allRoutes (a : PathFields) (v : EnvelopeTail) (ha : a.valid) (hv : tailValid v) :
    getEnvelope (putEnvelope a v) = some (a,v) := by
  have h := envelopeRound v hv
  have empty : getPath (putPath a) = some (a,[]) := by simpa using pathRound a [] ha
  cases e : usesV2 v <;>
    simp only [e,Bool.false_eq_true,ite_false,ite_true] at h <;>
    simp [putEnvelope,e,getEnvelope,pathRound a _ ha,empty,h]

theorem pathLimit (a : PathFields) (h : a.valid) : (putPath a).length ≤ 320 := by
  have x := hopSize a.first
  have y := hopSize a.second
  have w := h.2.2.1
  simp only [putPath,putPair,List.length_append,wireLength]
  omega

#guard getHop [true] = none
#guard getHop (putHop (.regular 97)) = none
#guard getHop (putHop (.named false 255 0)) = some (.named false 255 0,[])
#guard getHop (putHop (.named true (2^32-1) (2^64-1))) =
  some (.named true (2^32-1) (2^64-1),[])
#guard getHop (putHop (.named true 0 0)).dropLast = none

#print axioms pathRound
#print axioms allRoutes
#print axioms pathLimit

theorem envelopeLimit (a : PathFields) (v : EnvelopeTail) (ha : a.valid) (hv : tailValid v) :
    (putEnvelope a v).1.length ≤ 757 ∧ (putEnvelope a v).2 = [v.1] := by
  have path := pathLimit a ha
  obtain ⟨msg,t,md⟩ := v
  obtain ⟨ht,hm⟩ := hv
  have timeBound : (putOpt id t).length ≤ 65 := by
    cases t <;> simp [optValid] at ht <;> simp [putOpt,ht]
  have metaBound : (putOpt packMeta md).length ≤ 368 := by
    cases md with
    | none => decide
    | some m => simp [putOpt,metaLength m hm]
  unfold putEnvelope
  split <;> simp [putTail] <;> omega

#print axioms envelopeLimit

-- Internal message subset with standard endpoints, no extra currencies
-- and no StateInit. Inline bodies preserve all remaining references.
structure Amount where
  width : Nat
  value : Nat
  deriving DecidableEq, Repr

def Amount.valid (a : Amount) :=
  a.width < 16 ∧ a.value < 2^(8*a.width) ∧
  (a.width = 0 ∨ 2^(8*(a.width-1)) ≤ a.value)

def putAmount (a : Amount) :=
  wireBits 4 a.width ++ wireBits (8*a.width) a.value

def getAmount (xs : List Bool) : Option (Amount × List Bool) :=
  let w := wireNat (xs.take 4)
  let rest := xs.drop 4
  let x := wireNat (rest.take (8*w))
  if 4+8*w ≤ xs.length ∧ (w = 0 ∨ 2^(8*(w-1)) ≤ x) then
    some (⟨w,x⟩,rest.drop (8*w))
  else none

theorem amountRound (a : Amount) (xs : List Bool) (h : a.valid) :
    getAmount (putAmount a ++ xs) = some (a,xs) := by
  obtain ⟨w,f,m⟩ := h
  simp only [getAmount,putAmount,List.append_assoc,wireTake,wireDrop,
    wireRound 4 _ w,wireRound _ _ f]
  simp [m,wireLength]

def putEndpoint (a : List Bool) := [true,false,false] ++ a
def getEndpoint (xs : List Bool) : Option (List Bool × List Bool) :=
  if xs.take 3 = [true,false,false] ∧ 267 ≤ xs.length then
    some ((xs.drop 3).take 264,(xs.drop 3).drop 264)
  else none

theorem endpointRound (a xs : List Bool) (h : a.length = 264) :
    getEndpoint (putEndpoint a ++ xs) = some (a,xs) := by
  simp [getEndpoint,putEndpoint,← h]

inductive MsgBody where
  | inlineData (p : Payload)
  | child (ref : Nat)
  deriving DecidableEq, Repr

def putBody : MsgBody → Payload
  | .inlineData (bits,rs) => (false :: false :: bits,rs)
  | .child i => ([false,true],[i])

def getBody : Payload → Option MsgBody
  | (false :: false :: xs,rs) => some (.inlineData (xs,rs))
  | ([false,true],[i]) => some (.child i)
  | _ => none

theorem bodyRound (b : MsgBody) : getBody (putBody b) = some b := by
  cases b <;> rfl

structure Internal where
  ihrDisabled : Bool
  bounce : Bool
  bounced : Bool
  src : List Bool
  dst : List Bool
  value : Amount
  flags : Amount
  fee : Amount
  created : List Bool
  body : MsgBody
  deriving DecidableEq, Repr

def Internal.valid (m : Internal) :=
  m.src.length = 264 ∧ m.dst.length = 264 ∧ m.value.valid ∧
    m.flags.valid ∧ m.fee.valid ∧ m.created.length = 96

def putInternal (m : Internal) : Payload :=
  (false :: m.ihrDisabled :: m.bounce :: m.bounced ::
    (putEndpoint m.src ++ (putEndpoint m.dst ++ (putAmount m.value ++
      false :: (putAmount m.flags ++ (putAmount m.fee ++
        (m.created ++ (putBody m.body).1)))))),(putBody m.body).2)

def getInternal (p : Payload) : Option Internal := do
  let false :: ihr :: b :: bounced :: xs := p.1 | none
  let (src,x) ← getEndpoint xs
  let (dst,y) ← getEndpoint x
  let (value,false :: z) ← getAmount y | none
  let (flags,u) ← getAmount z
  let (fee,t) ← getAmount u
  guard (96 ≤ t.length)
  let body ← getBody (t.drop 96,p.2)
  return ⟨ihr,b,bounced,src,dst,value,flags,fee,t.take 96,body⟩

theorem internalRound (m : Internal) (h : m.valid) :
    getInternal (putInternal m) = some m := by
  obtain ⟨s,d,v,g,f,t⟩ := h
  simp only [getInternal,putInternal,endpointRound _ _ s,endpointRound _ _ d,
    amountRound _ _ v,amountRound _ _ g,amountRound _ _ f,Bind.bind,Option.bind]
  cases e : m.body <;> simp [← t,guard,putBody,getBody,← e]


def openMessage (lookup : Nat → Option Payload) (root : Payload) :
    Option (PathFields × EnvelopeTail × Internal) := do
  let (a,v) ← getEnvelope root
  let cell ← lookup v.1
  let m ← getInternal cell
  return (a,v,m)

theorem linkedRound (lookup : Nat → Option Payload) (a : PathFields)
    (v : EnvelopeTail) (m : Internal) (ha : a.valid) (hv : tailValid v)
    (hm : m.valid) (link : lookup v.1 = some (putInternal m)) :
    openMessage lookup (putEnvelope a v) = some (a,v,m) := by
  simp [openMessage,allRoutes a v ha hv,link,internalRound m hm]

theorem missingMessage (lookup : Nat → Option Payload) (a : PathFields)
    (v : EnvelopeTail) (ha : a.valid) (hv : tailValid v) (missing : lookup v.1 = none) :
    openMessage lookup (putEnvelope a v) = none := by
  simp [openMessage,allRoutes a v ha hv,missing]

theorem internalSize (m : Internal) (h : m.valid) :
    (putInternal m).1.length = 647 + 8*(m.value.width + m.flags.width + m.fee.width) +
      (putBody m.body).1.length := by
  obtain ⟨s,d,_,_,_,t⟩ := h
  simp [putInternal,putEndpoint,putAmount,wireLength,s,d,t]
  omega

#guard getBody ([false,true],[42]) = some (.child 42)
#guard getBody ([false,true],[]) = none
#guard getBody ([false,true],[42,43]) = none
#guard getBody ([false,true,true],[42]) = none
#guard getBody ([false,false,true],[42]) = some (.inlineData ([true],[42]))

#print axioms amountRound
#print axioms endpointRound
#print axioms bodyRound
#print axioms internalRound
#print axioms linkedRound
#print axioms missingMessage
#print axioms internalSize

def fitsCell (p : Payload) := p.1.length ≤ 1023 ∧ p.2.length ≤ 4

theorem inlineFits (m : Internal) (h : m.valid) (p : Payload)
    (b : m.body = .inlineData p) :
    fitsCell (putInternal m) ↔
      8*(m.value.width + m.flags.width + m.fee.width) + p.1.length ≤ 374 ∧
      p.2.length ≤ 4 := by
  unfold fitsCell
  rw [internalSize m h]
  simp only [putInternal,b,putBody,List.length_cons]
  omega

theorem childFits (m : Internal) (h : m.valid) (i : Nat) (b : m.body = .child i) :
    fitsCell (putInternal m) := by
  have v := h.2.2.1.1
  have g := h.2.2.2.1.1
  have f := h.2.2.2.2.1.1
  unfold fitsCell
  rw [internalSize m h]
  simp [putInternal,b,putBody]
  omega

#print axioms inlineFits
#print axioms childFits

-- NewBounceBody, with a signed 32-bit exit code.
def exitWord (x : Int) : Nat := (if x < 0 then x + 4294967296 else x).toNat
def exitInt (n : Nat) : Int := if n < 2147483648 then n else (n : Int) - 4294967296

theorem exitRound (x : Int) (lo : -2147483648 ≤ x) (hi : x < 2147483648) :
    exitWord x < 2^32 ∧ exitInt (exitWord x) = x := by
  unfold exitInt exitWord
  split <;> split <;> omega

abbrev Compute := Nat × Nat

def computeValid (p : Compute) := p.1 < 2^32 ∧ p.2 < 2^32

def putCompute (p : Compute) := wireBits 32 p.1 ++ wireBits 32 p.2

def getCompute (xs : List Bool) : Option (Option Compute) :=
  match xs with
  | [false] => some none
  | true :: bits =>
    if bits.length = 64 then some (some (wireNat (bits.take 32),wireNat (bits.drop 32)))
    else none
  | _ => none

theorem computeRound (c : Option Compute) (h : optValid computeValid c) :
    getCompute (putOpt putCompute c) = some c := by
  cases c with
  | none => rfl
  | some p =>
    change computeValid p at h
    simp [getCompute,putOpt,putCompute,wireLength,
      wireRound _ _ h.1,wireRound _ _ h.2]

structure Bounce where
  original : Nat
  info : Nat
  phase : Nat
  code : Int
  compute : Option Compute
  deriving DecidableEq, Repr

def Bounce.valid (b : Bounce) :=
  b.phase < 256 ∧ -2147483648 ≤ b.code ∧ b.code < 2147483648 ∧ optValid computeValid b.compute

def putBounce (b : Bounce) : Payload :=
  (wireBits 32 0xfffffffe ++ (wireBits 8 b.phase ++
    (wireBits 32 (exitWord b.code) ++ putOpt putCompute b.compute)),[b.original,b.info])

def getBounce (p : Payload) : Option Bounce := do
  let [original,info] := p.2 | none
  let xs := p.1.drop 32
  let ys := xs.drop 8
  guard (p.1.take 32 = wireBits 32 0xfffffffe)
  let c ← getCompute (ys.drop 32)
  return ⟨original,info,wireNat (xs.take 8),exitInt (wireNat (ys.take 32)),c⟩

theorem bounceRound (b : Bounce) (h : b.valid) : getBounce (putBounce b) = some b := by
  obtain ⟨ph,lo,hi,c⟩ := h
  obtain ⟨w,e⟩ := exitRound b.code lo hi
  simp only [getBounce,putBounce,wireTake,wireDrop,wireRound 8 _ ph,
    wireRound 32 _ w,e,computeRound _ c]
  simp [guard]

theorem bounceSize (b : Bounce) :
    (putBounce b).1.length = (if b.compute.isSome then 137 else 73) ∧
      (putBounce b).2 = [b.original,b.info] := by
  cases e : b.compute <;> simp [putBounce,e,putOpt,putCompute,wireLength]

#print axioms exitRound
#print axioms computeRound
#print axioms bounceRound
#print axioms bounceSize

-- NewBounceOriginalInfo with an empty extra-currency dictionary.
structure Origin where
  value : Amount
  lt : Nat
  atSec : Nat
  deriving DecidableEq, Repr

def Origin.valid (o : Origin) := o.value.valid ∧ o.lt < 2^64 ∧ o.atSec < 2^32

def putOrigin (o : Origin) : Payload :=
  (putAmount o.value ++ false :: (wireBits 64 o.lt ++ wireBits 32 o.atSec),[])

def getOrigin (p : Payload) : Option Origin := do
  let (value,false :: bits) ← getAmount p.1 | none
  guard (p.2 = [] ∧ bits.length = 96)
  return ⟨value,wireNat (bits.take 64),wireNat (bits.drop 64)⟩

theorem originRound (o : Origin) (h : o.valid) : getOrigin (putOrigin o) = some o := by
  obtain ⟨v,t,s⟩ := h
  simp [getOrigin,putOrigin,amountRound _ _ v,wireLength,wireRound _ _ t,wireRound _ _ s,guard]

def resolveBody (lookup : Nat → Option Payload) : MsgBody → Option Payload
  | .inlineData p => some p
  | .child i => lookup i

def readBounce (lookup : Nat → Option Payload) (root : Payload) :
    Option (Bounce × Payload × Origin) := do
  let (_,_,m) ← openMessage lookup root
  guard m.bounced
  let p ← resolveBody lookup m.body
  let b ← getBounce p
  let original ← lookup b.original
  let cell ← lookup b.info
  let o ← getOrigin cell
  return (b,original,o)

theorem linkedBounce (lookup : Nat → Option Payload) (a : PathFields)
    (v : EnvelopeTail) (m : Internal) (b : Bounce) (o : Origin) (original : Payload)
    (ha : a.valid) (hv : tailValid v) (hm : m.valid) (hb : b.valid) (ho : o.valid)
    (link : lookup v.1 = some (putInternal m)) (flag : m.bounced = true)
    (body : resolveBody lookup m.body = some (putBounce b))
    (src : lookup b.original = some original) (info : lookup b.info = some (putOrigin o)) :
    readBounce lookup (putEnvelope a v) = some (b,original,o) := by
  simp [readBounce,linkedRound lookup a v m ha hv hm link,flag,guard,body,
    bounceRound b hb,src,info,originRound o ho]

#guard exitInt 0xffffffff = -1
#guard exitInt 0x80000000 = -2147483648
#guard getCompute [true] = none
#guard getCompute [false,false] = none
#guard getBounce (putBounce ⟨1,2,0,-2,none⟩) = some ⟨1,2,0,-2,none⟩
#guard getBounce (putBounce ⟨2,1,255,2147483647,some (0,17)⟩) =
  some ⟨2,1,255,2147483647,some (0,17)⟩

#print axioms originRound
#print axioms linkedBounce
end Machine.AddressStore
