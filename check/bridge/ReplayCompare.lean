namespace ReplayCompare
open Machine
def cmp : List Nat → List Nat → Nat
  | [], [] => 1
  | [], _::_ => 0
  | _::_, [] => 2
  | a::x, b::y => if a < b then 0 else if b < a then 2 else cmp x y

theorem cmpOK (x y : List Nat) :
    (cmp x y = 0 ↔ x < y) ∧ (cmp x y = 1 ↔ x = y) ∧
    (cmp x y = 2 ↔ y < x) ∧ cmp x y ≤ 2 := by
  induction x generalizing y with
  | nil => cases y <;> simp [cmp, List.nil_lt_cons]
  | cons a x ih =>
    cases y with
    | nil => simp [cmp, List.nil_lt_cons]
    | cons b y =>
      have h := ih y
      simp only [cmp, List.cons_lt_cons_iff, List.cons.injEq]
      rcases Nat.lt_trichotomy a b with h'|h'|h'
      · simp [h', Nat.not_lt_of_ge (Nat.le_of_lt h'), Nat.ne_of_lt h', (Nat.ne_of_lt h').symm]
      · subst b; simpa using h
      · simp [h', Nat.not_lt_of_ge (Nat.le_of_lt h'), Nat.ne_of_lt h', (Nat.ne_of_lt h').symm]

def scan : List Nat → List Nat → Bool
  | [], _ => true
  | _::_, [] => false
  | a::x, b::y => if a ≠ b then false else scan x y

theorem scanOK (x y : List Nat) : scan x y = true ↔ x = y.take x.length := by
  induction x generalizing y with
  | nil => simp [scan]
  | cons a x ih =>
    cases y <;> simp [scan, ih]

def side (back proper : Bool) (a b : List Nat) : Bool :=
  let same := if a.length ≤ b.length then
    scan a (b.drop (if back then b.length-a.length else 0)) else true
  same && (if proper then decide (a.length < b.length) else decide (a.length ≤ b.length))

theorem sideOK (back proper : Bool) (a b : List Nat) : side back proper a b =
    if back then Slices.edge proper a.reverse b.reverse else Slices.edge proper a b := by
  apply Bool.eq_iff_iff.mpr
  have f : a = b.take a.length → a.length ≤ b.length := by
    intro h; have p := congrArg List.length h; simp at p; omega
  have t : a = b.drop (b.length-a.length) → a.length ≤ b.length := by
    intro h; have p := congrArg List.length h; simp at p; omega
  have r : (b.drop (b.length-a.length)).length ≤ a.length := by simp; omega
  cases back <;> cases proper <;>
    simp [side, Slices.edge, List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take,
      List.take_reverse, List.reverse_inj] <;>
    simp only [scanOK,List.take_of_length_le r] <;> grind

def runCount (bit : Nat) : List Nat → Nat
  | [] => 0
  | b::bs => if b ≠ bit then 0 else runCount bit bs + 1

theorem countOK (bit : Nat) (x : List Nat) :
    runCount bit x = (x.takeWhile (· == bit)).length := by
  induction x with
  | nil => rfl
  | cons b x ih => by_cases h : b = bit <;> simp [h, runCount, ih]

def backward (x : List Nat) := (List.range x.length).map fun i => x[x.length - 1 - i]?.getD 0

theorem backwardOK (x : List Nat) : backward x = x.reverse := by
  apply List.ext_getElem
  · simp [backward]
  · intro i h g
    have gi : i < x.length := by simpa using g
    have j : x.length - 1 - i < x.length := by omega
    simp [backward, List.getElem_reverse, List.getElem?_eq_getElem j]

def result (op refs : Nat) (x y : List Nat) : Int :=
  if op ≥ 16 then runCount (op%2) (if op < 18 then y else backward y)
  else if op ≤ 2 then Slices.flag
    (if op == 2 then refs == 0 else y.length == 0 && (op != 0 || refs == 0))
  else if op = 3 then Slices.flag (!y.isEmpty && y[0]? == some 1)
  else if op = 4 ∨ op = 5 then
    if op = 4 then Int.ofNat (cmp x y) - 1 else Slices.flag (cmp x y == 1)
  else
    let (a,b) := if op%2 = 0 then (x,y) else (y,x)
    Slices.flag (side (decide (op ≥ 12)) (decide (op%4 ≥ 2)) a b)

theorem resultOK (op refs : Nat) (x y : List Nat) :
    result op refs x y = Slices.eval op refs x y := by
  have h := cmpOK x y
  by_cases small : op ≤ 5
  · have cases6 : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by omega
    rcases cases6 with rfl|rfl|rfl|rfl|rfl|rfl
    · cases y <;> rfl
    · cases y <;> rfl
    · rfl
    · cases y <;> rfl
    · simp [result, Slices.eval, ← h.1, ← h.2.2.1]
      grind
    · simp [result, Slices.eval]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp [h.2.1]
  · have bound (a : Nat) (ha : a ≤ 5) : op ≠ a := by omega
    have n : ¬ op ≤ 2 := by omega
    simp only [result, Slices.eval, bound 0 (by decide), bound 1 (by decide),
      bound 2 (by decide), bound 3 (by decide), bound 4 (by decide), bound 5 (by decide),
      n, ite_false, or_self, backwardOK, countOK]
    split
    · rfl
    · split <;> simp_all [sideOK]

def row (op l t refs g : Nat) (x y : List Nat) : Nat × Nat × Int :=
  let bin := op ≥ 4 ∧ op < 16
  let f := if t = 0 ∨ (bin ∧ l = 0) then 2 else if t = 1 ∨ (bin ∧ l = 1) then 7 else 0
  let used := 26 + if f = 0 then 5 else 50
  let (status, gas) := if g < 26 then (14,26) else if g < used then (14,used) else (f,used)
  (status, gas, if status = 14 then gas else if status ≠ 0 then 0 else result op refs x y)

theorem rowOK (op l t refs g : Nat) (x y : List Nat) :
    row op l t refs g x y =
    (let (code,gas,v) := Literal.run 26 g (Slices.step op l t refs x y)
     (code,gas,v.getD 0)) := by
  unfold row Slices.step Literal.run
  simp only [ge_iff_le, resultOK]
  by_cases h : t = 0 ∨ (4 ≤ op ∧ op < 16) ∧ l = 0 <;>
    by_cases j : t = 1 ∨ (4 ≤ op ∧ op < 16) ∧ l = 1 <;>
    simp [h,j] <;> split <;> first | (simp; done) | split <;> simp
end ReplayCompare
#print axioms ReplayCompare.cmpOK
#print axioms ReplayCompare.scanOK
#print axioms ReplayCompare.sideOK
#print axioms ReplayCompare.countOK
#print axioms ReplayCompare.backwardOK
#print axioms ReplayCompare.resultOK
#print axioms ReplayCompare.rowOK
