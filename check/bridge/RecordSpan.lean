import Std

namespace RecordSpan
abbrev Tokens := List Nat

-- Both length functions can inspect only the already consumed prefix.
structure Plan where
  base : Nat
  more : Tokens → Nat
  last : Tokens → Nat

def middle (p : Plan) (xs : Tokens) := p.base + p.more (xs.take p.base)
def span (p : Plan) (xs : Tokens) := middle p xs + p.last (xs.take (middle p xs))
def read (p : Plan) (xs : Tokens) : Option (Tokens × Tokens) :=
  let n := span p xs
  if n ≤ xs.length then some (xs.take n,xs.drop n) else none

theorem lower (p : Plan) (xs : Tokens) : p.base ≤ middle p xs ∧ middle p xs ≤ span p xs :=
  ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩

theorem stable (p : Plan) (xs ys : Tokens) (ok : span p xs ≤ xs.length) :
    span p (xs ++ ys) = span p xs := by
  obtain ⟨a,b⟩ := lower p xs
  have m : middle p (xs ++ ys) = middle p xs := by
    unfold middle
    rw [List.take_append_of_le_length (by omega : p.base ≤ xs.length)]
  unfold span
  rw [m,List.take_append_of_le_length (by omega : middle p xs ≤ xs.length)]

theorem split (p : Plan) (row rest : Tokens) (ok : span p row = row.length) :
    read p (row ++ rest) = some (row,rest) := by
  simp [read,stable p row rest (by omega),ok]

theorem ownWidth (p : Plan) (xs : Tokens) :
    span p (xs.take (span p xs)) = span p xs := by
  obtain ⟨a,b⟩ := lower p xs
  have m : middle p (xs.take (span p xs)) = middle p xs := by
    simp [middle,List.take_take,Nat.min_eq_left (Nat.le_trans a b)]
  change middle p (xs.take (span p xs)) + p.last ((xs.take (span p xs)).take (middle p (xs.take (span p xs)))) = _
  rw [m,List.take_take,Nat.min_eq_left b]
  rfl

theorem readIff (p : Plan) (xs row rest : Tokens) :
    read p xs = some (row,rest) ↔ xs = row ++ rest ∧ span p row = row.length := by
  constructor
  · unfold read
    dsimp only
    split
    · next ok =>
      intro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [List.take_append_drop,ownWidth p xs,List.length_take,Nat.min_eq_left ok]
      exact ⟨rfl,rfl⟩
    · simp
  · rintro ⟨rfl,h⟩
    exact split p row rest h

theorem truncated (p : Plan) (xs ys : Tokens)
    (whole : span p (xs ++ ys) = (xs ++ ys).length) (short : ys ≠ []) :
    read p xs = none := by
  have pos : 0 < ys.length := by cases ys <;> simp_all
  by_cases h : span p xs ≤ xs.length
  · rw [stable p xs ys h,List.length_append] at whole
    omega
  · simp [read,h]

def atIndex (n : Nat) (xs : Tokens) := xs[n]?.getD 0
def simple (base : Nat) (f : Tokens → Nat) : Plan := ⟨base,f,fun _ => 0⟩
def following (base : Nat) (scale : Nat) : Plan :=
  ⟨base, fun xs => atIndex (base-1) xs + 1, fun xs => scale * xs.getLast?.getD 0⟩

-- Layout only. Opcode admission and value bounds are checked separately.
def layout : Nat → Option Plan
  | 2000 => some (simple 2 (atIndex 1))
  | 2002 => some (following 6 1)
  | 2005 => some (following 7 1)
  | 2006 | 2008 => some (simple 6 (atIndex 5))
  | 2009 => some (following 6 33)
  | 2015 => some (simple 5 (fun xs => (atIndex 3 xs + 7)/8 + 32*atIndex 4 xs))
  | 2016 => some (simple 3 (atIndex 2))
  | 2017 => some (simple 4 (atIndex 3))
  | 2024 => some (simple 5 (fun xs =>
    if (atIndex 0 xs).testBit 1 then 33 else atIndex 3 xs))
  | _ => none

theorem simpleWidth (base : Nat) (f : Tokens → Nat) (header body : Tokens)
    (size : header.length = base) (len : f header = body.length) :
    span (simple base f) (header ++ body) = (header ++ body).length := by
  simp [span,middle,simple,← size,len]

theorem twoWidths (base scale : Nat) (header left right : Tokens) (count : Nat)
    (size : header.length = base) (len : atIndex (base-1) header = left.length)
    (endLen : scale * count = right.length) :
    let row := header ++ left ++ [count] ++ right
    span (following base scale) row = row.length := by
  let front := header ++ left ++ [count]
  have mid : middle (following base scale) (front ++ right) = front.length := by
    have l : atIndex (header.length-1) header = left.length := by simpa [size] using len
    simp [middle,following,front,List.append_assoc,← size,l]
  change middle (following base scale) (front ++ right) +
    scale * ((front ++ right).take (middle (following base scale) (front ++ right))).getLast?.getD 0
    = (front ++ right).length
  rw [mid,List.take_left]
  simp [front,endLen]
  omega

theorem consume (p : Plan) (xs rest : Tokens) :
    (read p (xs ++ rest) = some (xs,rest)) ↔ span p xs = xs.length :=
  (readIff _ _ _ _).trans (by simp)

-- Width witnesses exercise the layout independently of value admission.
def probe (op : Nat) (xs : Tokens) := (layout op).map (fun p => span p xs)
#guard (probe 2000 [1,34] == some 36)
#guard (probe 2002 [0,0,0,0,0,2,0,0,3] == some 12)
#guard (probe 2005 [0,0,0,0,0,0,1,0,4] == some 13)
#guard (probe 2006 [0,0,0,0,0,10] == some 16)
#guard (probe 2008 [0,0,0,0,0,7] == some 13)
#guard (probe 2009 [0,0,0,0,0,1,10,2] == some 74)
#guard (probe 2015 [0,0,0,9,1] == some 39)
#guard (probe 2016 [0,0,3] == some 6)
#guard (probe 2017 [0,0,0,4] == some 8)
#guard (probe 2024 [2,0,0,7,0] == some 38)
#guard (probe 2024 [1,0,0,7,0] == some 12)
#guard (probe 2025 [1,2] == none)

#print axioms lower
#print axioms stable
#print axioms split
#print axioms ownWidth
#print axioms readIff
#print axioms truncated
#print axioms simpleWidth
#print axioms twoWidths
#print axioms consume
end RecordSpan

namespace RecordSpan
structure Row where
  key : Nat
  op : Nat
  args : Tokens
  plan : Plan
  known : layout op = some plan
  valid : span plan args = args.length

def Row.tokens (r : Row) := r.key :: r.op :: r.args

def takeRow : Tokens → Option (Tokens × Tokens)
  | key :: op :: xs => do
    let p ← layout op
    let (row,rest) ← read p xs
    return (key :: op :: row,rest)
  | _ => none

def scan : Nat → Tokens → Option (List Tokens × Tokens)
  | 0, xs => some ([],xs)
  | n+1, xs => do
    let (row,rest) ← takeRow xs
    let (rows,suffix) ← scan n rest
    return (row :: rows,suffix)

theorem rowBoundary (r : Row) (suffix : Tokens) :
    takeRow (r.tokens ++ suffix) = some (r.tokens,suffix) := by
  simp only [Row.tokens,List.cons_append,takeRow,r.known,bind,Option.bind,split _ _ _ r.valid]
  rfl

theorem mixed (rs : List Row) (suffix : Tokens) :
    scan rs.length (rs.flatMap Row.tokens ++ suffix) = some (rs.map Row.tokens,suffix) := by
  induction rs with
  | nil => simp [scan]
  | cons r rs ih =>
    rw [List.length_cons,List.flatMap_cons,List.append_assoc,scan,rowBoundary]
    simp [ih]

theorem shortRow (k op : Nat) (p : Plan) (xs ys : Tokens) (ok : layout op = some p)
    (whole : span p (xs ++ ys) = (xs ++ ys).length) (short : ys ≠ []) :
    takeRow (k :: op :: xs) = none := by
  simp [takeRow,ok,truncated p xs ys whole short]

#print axioms rowBoundary
#print axioms mixed
#print axioms shortRow
end RecordSpan
