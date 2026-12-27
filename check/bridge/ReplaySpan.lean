namespace ReplaySpan

abbrev Tokens := List Nat

-- For a pair of payloads, the first stage includes the second count.
-- The second stage may inspect that count but cannot see the next row.
structure RecordSpan where
  header : Nat
  first : Tokens → Nat := fun _ => 0
  second : Tokens → Nat := fun _ => 0

def prefixSize (s : RecordSpan) (xs : Tokens) :=
  s.header + s.first (xs.take s.header)

def size (s : RecordSpan) (xs : Tokens) :=
  let n := prefixSize s xs
  n + s.second (xs.take n)

theorem lower (s : RecordSpan) (xs : Tokens) : s.header ≤ size s xs := by
  dsimp only [size,prefixSize]
  omega

theorem stableSize (s : RecordSpan) (xs ys : Tokens) (h : size s xs ≤ xs.length) :
    size s (xs ++ ys) = size s xs := by
  have a := Nat.le_trans (lower s xs) h
  have b : prefixSize s xs ≤ xs.length := by dsimp only [size] at h; omega
  have eq : prefixSize s (xs ++ ys) = prefixSize s xs := by
    simp only [prefixSize,List.take_append_of_le_length a]
  simp only [size,eq,List.take_append_of_le_length b]

def lastCount (xs : Tokens) := xs.getLast?.getD 0

def record (op : Nat) : RecordSpan :=
  match op with
  | 2000 => {header := 2, first := lastCount}
  | 2002 => {header := 6, first := fun xs => lastCount xs + 1, second := lastCount}
  | 2005 => {header := 7, first := fun xs => lastCount xs + 1, second := lastCount}
  | 2006 | 2008 => {header := 6, first := lastCount}
  | 2009 => {header := 6, first := fun xs => lastCount xs + 1,
             second := fun xs => 33 * lastCount xs}
  | 2015 => {header := 5, first := fun xs => (xs[3]?.getD 0 + 7)/8 + 32 * lastCount xs}
  | 2016 => {header := 3, first := lastCount}
  | 2017 => {header := 4, first := lastCount}
  | 2024 => {header := 5, first := fun xs =>
      if xs[0]?.getD 0 / 2 % 2 = 1 then 33 else xs[3]?.getD 0}
  | 2041 => {header := 5}
  | 2042 | 2043 | 2044 => {header := 3}
  | _ => {header := ReplayFixed.lengthFor op}

def lengthFor (op : Nat) := (record op).header

def span (op : Nat) (xs : Tokens) :=
  if lengthFor op = 0 then 0 else size (record op) xs

theorem stableSpan (op : Nat) (xs ys : Tokens) (h : xs.length = span op xs) :
    span op (xs ++ ys) = span op xs := by
  by_cases z : lengthFor op = 0
  · simp [span,z]
  simp only [span,z,↓reduceIte] at h ⊢
  exact stableSize _ _ _ (Nat.le_of_eq h.symm)

-- A short prefix can read a different length if a count has been cut off.
-- Even so, it cannot itself be long enough to constitute a complete row.
theorem truncated (op : Nat) (xs ys : Tokens)
    (width : (xs ++ ys).length = span op (xs ++ ys)) (tail : 0 < ys.length) :
    xs.length < span op xs := by
  by_cases z : lengthFor op = 0
  · simp only [span,z,↓reduceIte,List.length_append] at width
    omega
  simp only [span,z,↓reduceIte] at width ⊢
  by_cases h : size (record op) xs ≤ xs.length
  · rw [stableSize _ _ _ h,List.length_append] at width
    omega
  · omega

#guard size (record 2000) [4,3,1,2,3] == 5
#guard size (record 2002) [0,4,2,2,0,2,1,0,3,0,1,0] == 12
#guard size (record 2005) [0,4,1,2,2,0,0,1,1] == 9
#guard size (record 2006) [72,4,2,3,0,2,1,0] == 8
#guard size (record 2008) [0,4,2,0,3,0] == 6
#guard size (record 2009) [100,4,2,0,0,2,5,6,3] == 108
#guard size (record 2024) [2,1000,2,63,2] == 38
#guard size (record 2024) [1,1000,2,63,2] == 68

theorem dedicated (op : Nat) (lo : 2000 ≤ op) (hi : op ≤ 2048) : 0 < lengthFor op := by
  have h : (List.range 49).all (fun i => decide (0 < lengthFor (2000+i))) = true := by decide
  have e := List.all_eq_true.mp h (op-2000) (List.mem_range.mpr (by omega))
  rw [show 2000+(op-2000)=op by omega] at e
  exact of_decide_eq_true e

end ReplaySpan
#print axioms ReplaySpan.lower
#print axioms ReplaySpan.stableSize
#print axioms ReplaySpan.stableSpan
#print axioms ReplaySpan.truncated
#print axioms ReplaySpan.dedicated
