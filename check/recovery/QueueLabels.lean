import QueueFrontier

namespace QueueLabels

abbrev Bits := List Bool

def pack : Nat → Nat → Bits
  | 0, _ => []
  | w+1, n => pack w (n / 2) ++ [n % 2 == 1]

def value (xs : Bits) := xs.foldl (fun a b => 2*a + b.toNat) 0

theorem packLength (w n : Nat) : (pack w n).length = w := by
  induction w generalizing n <;> simp [pack, *]

theorem unpack (w n : Nat) (bound : n < 2^w) : value (pack w n) = n := by
  induction w generalizing n with
  | zero => simp at bound; simp [value,pack,bound]
  | succ w ih =>
    rw [Nat.pow_succ] at bound
    have prev := ih (n/2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr bound)
    unfold value at *
    rw [pack,List.foldl_append,prev]
    cases bit : (n % 2 == 1) <;> simp at bit ⊢ <;> omega

def width (limit : Nat) := if limit = 0 then 0 else limit.log2+1

theorem sizeFits {n limit : Nat} (h : n ≤ limit) : n < 2^(width limit) := by
  unfold width
  split
  · simp; omega
  · exact Nat.lt_of_le_of_lt h Nat.lt_log2_self

def field (w : Nat) (xs : Bits) : Option (Nat × Bits) :=
  if w ≤ xs.length then some (value (xs.take w),xs.drop w) else none

theorem readField (w n : Nat) (bound : n < 2^w) (tail : Bits) :
    field w (pack w n ++ tail) = some (n,tail) := by
  have len := packLength w n
  have a := List.take_left (l₁ := pack w n) (l₂ := tail)
  have b := List.drop_left (l₁ := pack w n) (l₂ := tail)
  rw [len] at a b
  simp [field,len,a,b,unpack w n bound]

def unary : Bits → Option (Nat × Bits)
  | [] => none
  | false::xs => some (0,xs)
  | true::xs => do
    let (n,tail) ← unary xs
    return (n+1,tail)

theorem readUnary (n : Nat) (tail : Bits) :
    unary (List.replicate n true ++ false::tail) = some (n,tail) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,unary,ih]

def literal (limit n : Nat) (xs : Bits) : Option (Bits × Bits) :=
  if n ≤ limit ∧ n ≤ xs.length then some (xs.take n,xs.drop n) else none

def decode (limit : Nat) : Bits → Option (Bits × Bits)
  | false::xs => do
    let (n,rest) ← unary xs
    literal limit n rest
  | true::false::xs => do
    let (n,rest) ← field (width limit) xs
    literal limit n rest
  | true::true::b::xs => do
    let (n,rest) ← field (width limit) xs
    if n ≤ limit then some (List.replicate n b,rest) else none
  | _ => none

def short (xs : Bits) := false :: (List.replicate xs.length true ++ false :: xs)
def long (limit : Nat) (xs : Bits) := true :: false :: (pack (width limit) xs.length ++ xs)
def same (limit n : Nat) (b : Bool) := true :: true :: b :: pack (width limit) n

theorem readShort {limit : Nat} (xs rest : Bits) (ok : xs.length ≤ limit) :
    decode limit (short xs ++ rest) = some (xs,rest) := by
  simp [short,decode,readUnary,literal,ok]

theorem readLong {limit : Nat} (xs rest : Bits) (ok : xs.length ≤ limit) :
    decode limit (long limit xs ++ rest) = some (xs,rest) := by
  simp [long,decode,readField _ _ (sizeFits ok),literal,ok]

theorem readSame {limit n : Nat} (b : Bool) (rest : Bits) (ok : n ≤ limit) :
    decode limit (same limit n b ++ rest) = some (List.replicate n b,rest) := by
  simp [same,decode,readField _ _ (sizeFits ok),ok]

theorem literalBound {limit n : Nat} {wire xs rest : Bits}
    (ok : literal limit n wire = some (xs,rest)) : xs.length ≤ limit := by
  unfold literal at ok
  split at ok
  · simp at ok
    rw [← ok.1,List.length_take]
    omega
  · contradiction

theorem decodeBound {limit : Nat} {wire xs rest : Bits}
    (ok : decode limit wire = some (xs,rest)) : xs.length ≤ limit := by
  match wire with
  | false::ys =>
    cases h : unary ys with
    | none => simp [decode,h] at ok
    | some p =>
      obtain ⟨n,z⟩ := p
      simp [decode,h] at ok
      exact literalBound ok
  | true::false::ys =>
    cases h : field (width limit) ys with
    | none => simp [decode,h] at ok
    | some p =>
      obtain ⟨n,z⟩ := p
      simp [decode,h] at ok
      exact literalBound ok
  | true::true::b::ys =>
    cases h : field (width limit) ys with
    | none => simp [decode,h] at ok
    | some p =>
      obtain ⟨n,z⟩ := p
      by_cases hn : n ≤ limit
      · simp [decode,h,hn] at ok
        rw [← ok.1,List.length_replicate]
        exact hn
      · simp [decode,h,hn] at ok
  | [] | [true] | [true,true] => contradiction

structure Cursor where
  key : Bits
  left : Nat
  deriving DecidableEq, Repr

def extend (c : Cursor) (wire : Bits) : Option (Cursor × Bits) := do
  let (label,rest) ← decode c.left wire
  return (⟨c.key ++ label,c.left - label.length⟩,rest)

def descend (c : Cursor) (b : Bool) : Option Cursor :=
  if c.left = 0 then none else some ⟨c.key ++ [b],c.left - 1⟩

def Whole (c : Cursor) := c.key.length + c.left = 352

theorem extendWhole {c next : Cursor} {wire tail : Bits}
    (h : Whole c) (ok : extend c wire = some (next,tail)) : Whole next := by
  cases e : decode c.left wire with
  | none => simp [extend,e] at ok
  | some p =>
    obtain ⟨label,rest⟩ := p
    have le := decodeBound e
    simp [extend,e] at ok
    rw [← ok.1]
    simp [Whole] at h ⊢
    omega

theorem descendWhole {c next : Cursor} {b : Bool}
    (h : Whole c) (ok : descend c b = some next) :
    Whole next ∧ next.left < c.left := by
  unfold descend at ok
  split at ok
  · contradiction
  · simp at ok
    rw [← ok]
    simp [Whole] at h ⊢
    omega

def start : Cursor := ⟨[],352⟩

inductive Path : Cursor → Prop where
  | root {wire c tail} (ok : extend start wire = some (c,tail)) : Path c
  | child {p b mid wire c tail} (parent : Path p) (step : descend p b = some mid)
      (ok : extend mid wire = some (c,tail)) : Path c

theorem pathWhole {c : Cursor} (p : Path c) : Whole c := by
  induction p with
  | root ok => exact extendWhole (c := start) rfl ok
  | child _ step ok ih => exact extendWhole (descendWhole ih step).1 ok

theorem leafIff {c : Cursor} (p : Path c) : c.left = 0 ↔ c.key.length = 352 := by
  have h := pathWhole p
  unfold Whole at h
  omega

theorem branchIff {c : Cursor} (p : Path c) : 0 < c.left ↔ c.key.length < 352 := by
  have h := pathWhole p
  unfold Whole at h
  omega

theorem childProgress {p mid c : Cursor} {wire tail : Bits} {b : Bool}
    (parent : Path p) (step : descend p b = some mid)
    (ok : extend mid wire = some (c,tail)) : c.left < p.left := by
  have d := (descendWhole (pathWhole parent) step).2
  cases e : decode mid.left wire with
  | none => simp [extend,e] at ok
  | some pair =>
    obtain ⟨label,rest⟩ := pair
    simp [extend,e] at ok
    rw [← ok.1]
    simp
    omega

#print axioms packLength
#print axioms unpack
#print axioms sizeFits
#print axioms readField
#print axioms readUnary
#print axioms readShort
#print axioms readLong
#print axioms readSame
#print axioms literalBound
#print axioms decodeBound
#print axioms extendWhole
#print axioms descendWhole
#print axioms pathWhole
#print axioms leafIff
#print axioms branchIff
#print axioms childProgress

open NeighborQueue

-- The bit budget excludes the time and the payload after the label.
def Child (p : Cursor) (bit : Bool) (c : Cursor) : Prop :=
  ∃ mid wire tail, descend p bit = some mid ∧ extend mid wire = some (c,tail)

theorem childPath {p c : Cursor} {b : Bool} (parent : Path p) (h : Child p b c) :
    Path c ∧ c.left < p.left := by
  obtain ⟨_,_,_,step,ok⟩ := h
  exact ⟨.child parent step ok,childProgress parent step ok⟩

-- A node of a tree constructed with the minimum-time augmentation.
-- Leaf flags are supplied externally. Decoding their payload is separate.
inductive Built : Cursor → Tree → Prop where
  | leaf {c : Cursor} {m : Msg} (full : c.left = 0)
      (identifier : m.key.hash = value (c.key.drop 96)) : Built c (.leaf m)
  | fork {c a b : Cursor} {l r : Tree}
      (left : Child c false a) (right : Child c true b)
      (ltree : Built a l) (rtree : Built b r) :
      Built c (.fork (min (stamp l) (stamp r)) l r)

theorem builtFits {c : Cursor} {t : Tree} (path : Path c) (tree : Built c t) :
    fits t c.key.length := by
  cases tree with
  | leaf full _ => exact (leafIff path).mp full
  | fork left _ _ _ =>
    have dec := (childPath path left).2
    exact (branchIff path).mp (by omega)

theorem builtGood {c : Cursor} {t : Tree} (tree : Built c t) : Good t := by
  induction tree with
  | leaf => trivial
  | fork _ _ _ _ il ir => exact ⟨Nat.min_le_left _ _,Nat.min_le_right _ _,il,ir⟩

theorem builtFloor {c : Cursor} {t : Tree} (tree : Built c t)
    {m : Msg} (mem : m ∈ t.items) : stamp t ≤ m.key.time :=
  lower t (builtGood tree) m mem

theorem identifierWidth {c : Cursor} (path : Path c) (full : c.left = 0) :
    (c.key.drop 96).length = 256 := by
  rw [List.length_drop,(leafIff path).mp full]

#print axioms childPath
#print axioms builtFits
#print axioms builtGood
#print axioms builtFloor
#print axioms identifierWidth

#guard decode 0 [true,false] == some ([],[])
#guard decode 1 [false,true,false,true,false] == some ([true],[false])
#guard decode 2 [true,false,true,false,true,false,true] == some ([true,false],[true])
#guard decode 2 [true,true,true,true,false,false] == some ([true,true],[false])
#guard decode 2 [true,true,true,true,true] == none
#guard decode 2 [false,true,true,false,true] == none
#guard (descend ⟨[],0⟩ true).isNone
#guard descend ⟨[true],1⟩ false == some ⟨[true,false],0⟩

end QueueLabels
