import Layouts

/- The two observations of one plain send. A reading that can be packed
   still excludes the root. A failed pack is a retry, not a refusal. -/
namespace TrialTrace
open Transfer Transfer.Printed Layouts

structure Fields where
  fits : Bool
  packed : Bool
  code : Nat
  debit : Nat
  net : Nat
  mine : Nat
  rest : Nat
  fine : Nat
  cells : Nat
  bits : Nat
  deriving Repr, DecidableEq

def refused (why : Why) (cost : Nat) : Fields :=
  ⟨true, false, why.code, 0, 0, 0, 0, cost, 0, 0⟩

def terminal : End → Fields
  | .refused why cost => refused why cost
  | .sent d n m r f c b => ⟨true, true, 0, d, n, m, r, f, c, b⟩

inductive Reading where
  | reject (why : Why) (cost : Nat)
  | ready (debit net mine rest reserve : Nat)
  deriving Repr, DecidableEq

def inspect (i : Input) (x : Layout) : Reading :=
  if tooBig.apply [i.read, x.cells, i.l.bits, x.bits, i.l.depth, x.depth] = 1 then
    .reject .tooBig (fine.apply [look.apply [i.p.cell], i.read, x.cells])
  else match Division.afterRead i.p i.b.balance i.value i.pay i.read x.cells x.bits with
    | .refused _ cost => .reject .unpaid cost
    | .sent d n m r f => .ready d n m r f

def beforePack (x : Layout) : Reading → Fields
  | .reject why cost => refused why cost
  | .ready d n m r f => ⟨true, false, 0, d, n, m, r, f, x.cells, x.bits⟩

def complete (i : Input) (x : Layout) : Reading → Option End
  | .reject why cost => some (.refused why cost)
  | .ready d n m r f => do
    let root ← x.root
    let cells := sum.apply [x.cells, 1]
    let bits := sum.apply [x.bits, root]
    if tooMuch.apply [i.l.allCells, i.b.cells, cells, i.l.allBits, i.b.bits, bits] = 1 then
      some (.refused .tooMuch f)
    else some (.sent d n m r f cells bits)

structure Row where
  reading : Fields
  ending : Option Fields
  book : Book
  answer : Option Nat
  deriving Repr, DecidableEq

def observe (i : Input) (x : Layout) : Row :=
  let r := inspect i x
  match complete i x r with
  | none => ⟨beforePack x r, none, i.b, none⟩
  | some e =>
    let (book, code) := finished i.b i.ignore e
    ⟨beforePack x r, some (terminal e), book, some code⟩

def trace (i : Input) : List Layout → List Row
  | [] => []
  | x :: xs =>
    let row := observe i x
    row :: (if row.ending.isNone then trace i xs else [])

def spec (i : Input) (x : Layout) := attempt i.p i.l i.b i.value i.pay x

theorem splitStep (i : Input) (x : Layout) :
    complete i x (inspect i x) = step i x := by
  simp only [inspect, step]
  split
  · rfl
  cases h : Division.afterRead i.p i.b.balance i.value i.pay i.read x.cells x.bits with
  | refused => rfl
  | sent d n m r f =>
    have hf : f = fine.apply [look.apply [i.p.cell], i.read, x.cells] := by
      simp only [Division.afterRead] at h
      split at h <;> cases h
      rfl
    cases hr : x.root <;> simp [complete, hr, hf]

theorem fields (i : Input) (v : Valid i) (x : Layout) :
    observe i x =
    match spec i x with
    | none => ⟨beforePack x (inspect i x), none, i.b, none⟩
    | some e => ⟨beforePack x (inspect i x), some (terminal e),
       (i.b.finish i.ignore e).1, some (Transfer.Printed.Result.number (i.b.finish i.ignore e).2)⟩ := by
  simp only [observe, spec, splitStep, single i v]
  cases attempt i.p i.l i.b i.value i.pay x <;> simp [finish_is_printed]

theorem retryIff (i : Input) (v : Valid i) (x : Layout) :
    (observe i x).ending = none ↔ spec i x = none := by
  rw [fields i v]
  cases spec i x <;> simp

theorem retryState (i : Input) (v : Valid i) (x : Layout) (h : spec i x = none) :
    (observe i x).book = i.b ∧ (observe i x).answer = none ∧ x.root = none := by
  have k := (splitStep i x).trans (single i v x)
  change complete i x (inspect i x) = spec i x at k
  rw [h] at k
  rw [fields i v, h]
  refine ⟨rfl, rfl, ?_⟩
  cases hi : inspect i x with
  | reject => simp [hi, complete] at k
  | ready =>
    cases hr : x.root
    · rfl
    · simp [hi, complete, hr] at k; split at k <;> contradiction

theorem retryPrefix (i : Input) (v : Valid i) (pre post : List Layout)
    (h : ∀ x ∈ pre, spec i x = none) :
    trace i (pre ++ post) = pre.map (observe i) ++ trace i post := by
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => h y (by simp [hy]))
    have no := (retryIff i v x).mpr (h x (by simp))
    simp [trace, no, tail]

theorem stopped (i : Input) (v : Valid i) (pre : List Layout) (x : Layout)
    (post : List Layout) (e : End)
    (h : ∀ y ∈ pre, spec i y = none) (k : spec i x = some e) :
    trace i (pre ++ x :: post) = pre.map (observe i) ++ [observe i x] := by
  rw [retryPrefix i v pre _ h]
  simp [trace, fields i v x, k]

theorem noResult (i : Input) (v : Valid i) (xs : List Layout) :
    Layouts.run i xs = none ↔ (trace i xs).findSome? Row.ending = none := by
  induction xs with
  | nil => simp [Layouts.run, trace]
  | cons x xs ih =>
    rw [Layouts.run, single i v, trace, fields i v x]
    unfold spec
    cases attempt i.p i.l i.b i.value i.pay x with
    | none => exact ih
    | some e => simp

theorem first (i : Input) (v : Valid i) (xs : List Layout) :
    (trace i xs).findSome? Row.ending =
      (firstEnd i.p i.l i.b i.value i.pay xs).map terminal := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [trace, fields i v x, firstEnd]
    unfold spec
    cases attempt i.p i.l i.b i.value i.pay x with
    | none => exact ih
    | some e => rfl

/-- Independent projection of the original, unprinted settlement rules. -/
def measured (i : Input) (x : Layout) : Fields :=
  let cap := allowance i.p.look i.l.cells (lookFunds i.pay i.b.balance i.value)
  if cap < x.cells ∨ i.l.bits < x.bits ∨ i.l.depth < x.depth then
    ⟨true, false, 40, 0, 0, 0, 0, i.p.look * min cap x.cells, 0, 0⟩
  else match settle i.p i.l.cells i.b.balance i.value i.pay x.cells x.bits with
    | .refused _ cost => ⟨true, false, 37, 0, 0, 0, 0, cost, 0, 0⟩
    | .sent d n m r f => ⟨true, false, 0, d, n, m, r, f, x.cells, x.bits⟩

theorem reading (i : Input) (v : Valid i) (x : Layout) :
    (observe i x).reading = measured i x := by
  have budget := ((valid_iff i).mp v).2.2
  obtain ⟨_, verified, hp, hl, ⟨t⟩⟩ := v
  have charge := Division.trial verified i.p i.b.balance i.value i.l.cells i.read
    x.cells x.bits i.pay hp hl t
  have test (a b c d e f : Nat) :
      (tooBig.apply [a,b,c,d,e,f] = 1) = (a < b ∨ c < d ∨ e < f) := by
    simp only [Rule.apply, tooBig, Term.eval, List.getD_cons_zero, List.getD_cons_succ]
    by_cases h : a < b <;> by_cases h' : c < d <;> by_cases h'' : e < f <;> simp [h,h',h'']
  have before : (observe i x).reading = beforePack x (inspect i x) := by
    simp only [observe]
    split <;> rfl
  rw [before]
  unfold inspect
  rw [charge]
  simp only [test, look_eq, fine_eq, measured, budget]
  split
  · rfl
  cases settle i.p i.l.cells i.b.balance i.value i.pay x.cells x.bits <;> rfl

def decode (f : Fields) : Option End :=
  if !f.fits then none
  else match f.code with
    | 0 => if f.packed then some (.sent f.debit f.net f.mine f.rest f.fine f.cells f.bits) else none
    | 37 => some (.refused .unpaid f.fine)
    | 40 => some (.refused .tooBig f.fine)
    | 47 => some (.refused .tooMuch f.fine)
    | _ => none

theorem lossless (e : End) : decode (terminal e) = some e := by
  cases e with
  | sent => rfl
  | refused why => cases why <;> rfl

theorem selectionIff (i : Input) (v : Valid i) (xs : List Layout) (e : End) :
    (trace i xs).findSome? Row.ending = some (terminal e) ↔
      firstEnd i.p i.l i.b i.value i.pay xs = some e := by
  rw [first i v]
  cases firstEnd i.p i.l i.b i.value i.pay xs with
  | none => simp
  | some a =>
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun h => Option.some.inj ((lossless a).symm.trans ((congrArg decode h).trans (lossless e))),
           congrArg terminal⟩

private def input : Input :=
  ⟨⟨0, 0, 262144, 32768⟩, ⟨8, 64, 2, 3, 64⟩, ⟨100, 0, 0, 0, 0, 0, 0, 0⟩,
   12, false, false, 8⟩
private def miss : Layout := ⟨1, 2, 1, none⟩
private def fits : Layout := ⟨1, 1, 1, some 5⟩

theorem examples :
    Valid input ∧
    trace input [miss, fits, miss] =
      [⟨⟨true,false,0,12,8,2,2,1,1,2⟩, none, input.b, none⟩,
       ⟨⟨true,false,0,12,8,2,2,1,1,1⟩, some ⟨true,true,0,12,8,2,2,1,2,6⟩,
         ⟨88,0,2,4,1,2,6,0⟩, some 0⟩] ∧
    (trace input [miss, miss]).length = 2 ∧
    (observe input ⟨1,1,1,some 64⟩).ending = some ⟨true,false,47,0,0,0,0,1,0,0⟩ ∧
    (observe input ⟨9,1,1,none⟩).answer = some 40 ∧
    (observe {input with value := 1, read := 1} miss).answer = some 37 := by
  simp only [valid_iff]
  decide

end TrialTrace
#print axioms TrialTrace.splitStep
#print axioms TrialTrace.fields
#print axioms TrialTrace.retryIff
#print axioms TrialTrace.retryState
#print axioms TrialTrace.retryPrefix
#print axioms TrialTrace.stopped
#print axioms TrialTrace.noResult
#print axioms TrialTrace.first
#print axioms TrialTrace.reading
#print axioms TrialTrace.lossless
#print axioms TrialTrace.selectionIff
#print axioms TrialTrace.examples
