import All

-- Top-relative tags, with an explicit fault and retained partial state.
namespace Compound.Mutable

open Machine Machine.Shuffle
abbrev Slots := List Nat
abbrev State := Nat × Slots
def atSlot (xs : Slots) (i : Nat) : Nat := xs[i]?.getD 0
def source (a b j : Nat) := if j = a then b else if j = b then a else j

def swap (st : State) (i j : Nat) : State :=
  let xs := st.2
  if st.1 ≠ 0 then st else
  if i ≥ xs.length ∨ j ≥ xs.length then (2,xs) else
  let a := atSlot xs (source i j i)
  let b := atSlot xs (source i j j)
  let xs := xs.set i a
  let xs := xs.set j b
  (st.1,xs)

def dup (st : State) (i : Nat) : State :=
  let xs := st.2
  if st.1 ≠ 0 then st else
  if i ≥ xs.length then (2,xs) else
  let value := atSlot xs i
  let xs := value :: xs
  (st.1,xs)

def dropAt (st : State) (i : Nat) : State :=
  let xs := st.2
  if st.1 ≠ 0 then st else
  if i ≥ xs.length then (2,xs) else
  let xs := xs.eraseIdx i
  (st.1,xs)

def slots (n : Nat) (f : Nat → Nat) := (List.range n).map f

theorem len (n : Nat) (f : Nat → Nat) : (slots n f).length = n := by simp [slots]
attribute [local simp] len

theorem get (n : Nat) (f : Nat → Nat) (i : Nat) (h : i < n) :
    atSlot (slots n f) i = f i := by
  simp [atSlot,slots,List.getElem?_range h]

theorem repr (n : Nat) (f : Nat → Nat) (xs : Slots) (h : xs.length = n)
    (a : ∀ i < n, atSlot xs i = f i) : xs = slots n f := by
  apply List.ext_getElem (by simp [h])
  intro i hi hj
  have hh := a i (by omega)
  rw [←get n f i (by omega)] at hh
  simpa [atSlot,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using hh

theorem castExact (n i : Nat) (h : i < n) (lim : n ≤ 65536) : i%65536 = i :=
  Nat.mod_eq_of_lt (by omega)

theorem sticky (st : State) (i j : Nat) (h : st.1 ≠ 0) :
    swap st i j = st ∧ dup st i = st ∧ dropAt st i = st := by
  simp [swap,dup,dropAt,h]

theorem underflow (xs : Slots) (i j : Nat) (h : xs.length ≤ i) :
    swap (0,xs) i j = (2,xs) ∧ swap (0,xs) j i = (2,xs) ∧
    dup (0,xs) i = (2,xs) ∧ dropAt (0,xs) i = (2,xs) := by
  simp [swap,dup,dropAt,h]

theorem swapExact (n i j : Nat) (f : Nat → Nat) (a : i < n) (b : j < n) :
    swap (0,slots n f) i j = (0,slots n (Ordinary.write (.exchange i j) f)) := by
  have ib : source i j i < n := by simp [source,b]
  have jb : source i j j < n := by unfold source; split <;> simp_all
  simp only [swap,len,ge_iff_le,Nat.not_le.mpr a,Nat.not_le.mpr b,get _ _ _ ib,get _ _ _ jb]
  simp only [ne_eq,not_true_eq_false,false_or,↓reduceIte,Prod.mk.injEq,true_and]
  apply repr _ _ _ (by simp)
  intro k hk
  rw [Ordinary.effect]
  simp only [atSlot,List.getElem?_set,List.length_set,len,a,b,↓reduceIte,Function.comp_apply,slot,source]
  have eq := get n f k hk
  unfold atSlot at eq
  grind

theorem copyExact (n i : Nat) (f : Nat → Nat) (a : i < n) :
    dup (0,slots n f) i = (0,slots (n+1) (Ordinary.write (.push i) f)) := by
  simp [dup,get _ _ _ a,Nat.not_le.mpr a]
  apply repr _ _ _ (by simp)
  rintro (_|k) hk
  · simp [atSlot,Ordinary.write]
  · simpa [atSlot,Ordinary.write] using get n f k (by omega)

theorem dropExact (n i : Nat) (f : Nat → Nat) (a : i < n) :
    dropAt (0,slots n f) i = (0,slots (n-1) (fun k => if k < i then f k else f (k+1))) := by
  simp [dropAt,Nat.not_le.mpr a]
  apply repr _ _ _ (by simp [List.length_eraseIdx,a])
  intro k hk
  by_cases h : k < i
  · simpa [atSlot,List.getElem?_eraseIdx,h] using get n f k (by omega)
  · simpa [atSlot,List.getElem?_eraseIdx,h] using get n f (k+1) (by omega)

def popAt (st : State) (i : Nat) : State :=
  if st.1 ≠ 0 then st else
  if i ≥ st.2.length then (2,st.2) else
  dropAt (0,st.2.set i (atSlot st.2 0)) 0

theorem popExact (n i : Nat) (f : Nat → Nat) (a : i < n) :
    popAt (0,slots n f) i = (0,slots (n-1) (Ordinary.write (.pop i) f)) := by
  simp only [popAt,dropAt,List.length_set,len,get _ _ _ (show 0 < n by omega),
    ge_iff_le,Nat.not_le.mpr a,Nat.not_le.mpr (show 0 < n by omega),ne_eq,not_true_eq_false,
    ↓reduceIte,Prod.mk.injEq,true_and]
  apply repr _ _ _ (by simp)
  intro k hk
  simp only [atSlot,List.getElem?_eraseIdx,List.getElem?_set,len,a,↓reduceIte,Ordinary.write]
  have e := get n f (k+1) (by omega)
  unfold atSlot at e
  grind

-- The ordinary call table represents drop_at(0) by pop 0.
theorem dropZero (st : State) : popAt st 0 = dropAt st 0 := by
  obtain ⟨fault,xs⟩ := st
  cases xs
  · simp [popAt,dropAt]
  · by_cases h : fault = 0 <;> simp [popAt,dropAt,atSlot,h]

def act (st : State) : Shuffle → State
  | .nop => st
  | .exchange i j => swap st i j
  | .push i => dup st i
  | .pop i => popAt st i

def view (st : State) : Option Slots := if st.1 = 0 then some st.2 else none

theorem step (s : Shuffle) (n : Nat) (f : Nat → Nat) :
    act (0,slots n f) s =
      if Ordinary.allowed s n then (0,slots (Ordinary.grow s n) (Ordinary.write s f))
      else (2,slots n f) := by
  cases s with
  | nop => rfl
  | exchange i j =>
    by_cases a : i < n
    · by_cases b : j < n
      · simpa [act,Ordinary.allowed,Ordinary.grow,a,b] using swapExact n i j f a b
      · simp [act,Ordinary.allowed,b,swap,Nat.le_of_not_lt b]
    · simp [act,Ordinary.allowed,a,swap,Nat.le_of_not_lt a]
  | push i =>
    by_cases a : i < n
    · simpa [act,Ordinary.allowed,Ordinary.grow,a] using copyExact n i f a
    · simp [act,Ordinary.allowed,a,dup,Nat.le_of_not_lt a]
  | pop i =>
    by_cases a : i < n
    · simpa [act,Ordinary.allowed,Ordinary.grow,a] using popExact n i f a
    · simp [act,Ordinary.allowed,a,popAt,Nat.le_of_not_lt a]

theorem halt (ss : List Shuffle) (st : State) (h : st.1 ≠ 0) : ss.foldl act st = st := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have eq : act st s = st := by cases s <;> simp [act,swap,dup,popAt,h]
    rw [List.foldl_cons,eq,ih]

theorem execute (ss : List Shuffle) (n : Nat) (f : Nat → Nat) :
    view (ss.foldl act (0,slots n f)) = Ordinary.execute ss n f := by
  induction ss generalizing n f with
  | nil => rfl
  | cons s ss ih =>
    rw [List.foldl_cons,step,Ordinary.execute]
    split
    · exact ih _ _
    · rw [halt _ _ (by simp)]
      rfl

theorem tagged (ss : List Shuffle) (n : Nat) :
    view (ss.foldl act (0,List.range n)) = sources ss n := by
  simpa [slots] using (execute ss n id).trans (Ordinary.tagged ss n)

def drops (count i : Nat) (st : State) := Nat.repeat (fun s => dropAt s i) count st

theorem already (n i : Nat) (st : State) (h : st.1 ≠ 0) : drops n i st = st := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change dropAt (drops n i st) i = st
    rw [ih]
    exact (sticky st i i h).2.2

theorem commute (n i : Nat) (st : State) :
    drops (n+1) i st = drops n i (dropAt st i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change dropAt (drops (n+1) i st) i = dropAt (drops n i (dropAt st i)) i
    rw [ih]

theorem many (n i : Nat) (xs : Slots) :
    view (drops n i (0,xs)) = Blocks.eraseMany n i xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [commute,Blocks.eraseMany]
    split
    · rename_i h
      simpa [dropAt,Nat.not_le.mpr h] using ih (xs.eraseIdx i)
    · rename_i h
      simp [dropAt,Nat.le_of_not_lt h]
      rw [already _ _ _ (by simp)]
      rfl

-- Stack.run is entered once on fresh position tags. A failed execution
-- exposes the fault via emit, never an intermediate vector.
def run (op arg n : Nat) : Bool × Option Slots :=
  let y := (arg >>> 4) &&& 15
  let z := arg &&& 15
  let xs := List.range n
  if op = 85 then
    (true,if y+z+2 > n then none else some (Blocks.rotv (y+1) (z+1) xs))
  else if op = 94 then
    (true,if y+z+2 > n then none else some (Segment.segment xs z (y+2)))
  else if op = 108 then
    if y = 0 then (false,none) else (true,view (drops y z (0,xs)))
  else
    let p := Ordinary.lower op arg
    (p.isSome,p.bind fun ss => view (ss.foldl act (0,xs)))

def emit (base budget : Nat) (p : Bool × Option Slots) : Compound.Receipt :=
  let f := if p.1 then (if p.2.isSome then 0 else 2) else 6
  let (code,gas) := Segment.rawMeter base budget f
  (code,gas,if code ≠ 0 then [if code = 14 then gas else 0] else p.2.getD [])

def receipt (op arg n g : Nat) :=
  let cost := baseGas op
  emit cost g (run op arg n)

theorem rotated (arg n g : Nat) :
    receipt 85 arg n g = Blocks.finish g (Blocks.driverSwap (Blocks.hi arg) (Blocks.lo arg) n) := by
  rfl

theorem reversed (arg n g : Nat) : receipt 94 arg n g = Segment.forward arg n g := by
  simp only [receipt,baseGas,run,emit,Segment.forward,Segment.hi,Segment.lo]
  by_cases h : (arg >>> 4 &&& 15) + (arg &&& 15) + 2 > n
  · by_cases a : g < 26 <;> by_cases b : g < 76 <;>
      simp [h,Segment.rawMeter,a,b]
  · simp [h,Segment.rawMeter]

theorem removed (arg n g : Nat) (a : 16 ≤ arg) (b : arg < 256) :
    receipt 108 arg n g = Blocks.finish g (Blocks.driverDrop (Blocks.hi arg) (Blocks.lo arg) n) := by
  have nz := (Blocks.decode arg b).2.1.mp a
  have nn : (arg >>> 4 &&& 15) ≠ 0 := Nat.ne_of_gt nz
  simp only [receipt,run,nn,many,↓reduceIte]
  rfl

theorem ordinary (op arg n g : Nat) (a : op ≠ 85) (b : op ≠ 94) (c : op ≠ 108) :
    receipt op arg n g = Ordinary.forward op arg n g := by
  have e (ss : List Shuffle) :
      view (ss.foldl act (0,List.range n)) = Ordinary.execute ss n id := by
    rw [tagged,Ordinary.tagged]
  simp only [receipt,run,a,b,c,↓reduceIte,e]
  rfl

theorem runExact (op arg n g : Nat) (valid : Compound.accepts op arg = true) :
    receipt op arg n g = Compound.driver op arg n g := by
  unfold Compound.driver
  split
  · subst op;exact rotated _ _ _
  split
  · subst op;exact reversed _ _ _
  split
  · subst op
    have h := Compound.classified 108 arg valid
    have no : (108 : Nat) ∉ Ordinary.selected := by decide
    simp [no] at h
    exact removed _ _ _ h.1 h.2
  exact ordinary _ _ _ _ (by assumption) (by assumption) (by assumption)

theorem compoundExact (op arg n g : Nat) (valid : Compound.accepts op arg = true) :
    receipt op arg n g = Machine.compound op arg n g := by
  rw [runExact _ _ _ _ valid,Compound.agreement _ _ _ _ valid]

theorem wireExact (key op arg n g : Nat) (valid : Compound.accepts op arg = true) :
    Compound.wire key (receipt op arg n g) = Compound.wire key (Machine.compound op arg n g) := by
  rw [compoundExact _ _ _ _ valid]

#guard swap (0,[7,9]) 0 1 == (0,[9,7])
#guard dup (0,[7,9]) 1 == (0,[9,7,9])
#guard dropAt (0,[7,9]) 1 == (0,[7])
#guard drops 3 0 (0,[7,9]) == (2,[])
#guard receipt 0x5b 0 1 68 == (2,68,[0])
#guard receipt 0x5b 0 1 67 == (14,68,[68])

end Compound.Mutable
