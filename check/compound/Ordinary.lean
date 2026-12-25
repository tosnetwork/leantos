import Segments
namespace Ordinary
open Machine Machine.Shuffle

-- Slot update, directly in forward order. Only j below the next depth is read.
def write (s : Shuffle) (f : Nat → Nat) (j : Nat) : Nat :=
  match s with
  | .nop => f j
  | .exchange i k =>
    let a := f (if i = i then k else i)
    let b := f (if k = i then k else i)
    if j = k then b else if j = i then a else f j
  | .push i => if j = 0 then f i else f (j-1)
  | .pop i => if j+1 = i then f 0 else f (j+1)

def allowed (s : Shuffle) (n : Nat) : Bool :=
  match s with
  | .nop => true
  | .exchange i k => decide (i < n ∧ k < n)
  | .push i | .pop i => decide (i < n)

def grow (s : Shuffle) (n : Nat) : Nat :=
  match s with
  | .push _ => n+1
  | .pop _ => n-1
  | _ => n

def execute : List Shuffle → Nat → (Nat → Nat) → Option (List Nat)
  | [], n, f => some ((List.range n).map f)
  | s::ss,n,f => if allowed s n then execute ss (grow s n) (write s f) else none

theorem tested (s : Shuffle) (n : Nat) : allowed s n = true ↔ need s ≤ n := by
  cases s <;> simp [allowed,need] <;> omega

theorem grown (s : Shuffle) (n : Nat) : grow s n = width s n := by cases s <;> rfl

theorem effect (s : Shuffle) (f : Nat → Nat) : write s f = f ∘ slot s := by
  funext j
  cases s <;> simp only [write,slot,Function.comp_apply]
  all_goals repeat' first | rfl | split | simp_all

theorem defined (s : Shuffle) (n j : Nat) (ok : allowed s n = true)
    (valid : j < grow s n) : slot s j < n := by
  cases s <;> simp [allowed,grow,slot] at * <;> (repeat' first | omega | split)

theorem trace (ss : List Shuffle) (n : Nat) (f : Nat → Nat) :
    execute ss n f = (sources ss n).map (List.map f) := by
  induction ss generalizing n f with
  | nil => rfl
  | cons s ss ih =>
    simp only [execute,sources,tested,grown,effect]
    split
    · rw [ih]
      cases sources ss (width s n) <;> simp
    · rfl

theorem tagged (ss : List Shuffle) (n : Nat) : execute ss n id = sources ss n := by
  rw [trace]
  cases sources ss n <;> simp

theorem symmetric (i j : Nat) (ss : List Shuffle) (n : Nat) :
    sources (exchange i j :: ss) n = sources (exchange j i :: ss) n := by
  have h : slot (exchange i j) = slot (exchange j i) := by
    funext k; simp only [slot]; repeat' first | omega | split
  simp only [sources,need,width,h, Nat.max_comm i j]
  rfl

theorem twoSwap (n : Nat) :
    sources [exchange 0 2,exchange 1 3] n = sources [exchange 1 3,exchange 0 2] n := by
  have h : slot (exchange 0 2) ∘ slot (exchange 1 3) =
      slot (exchange 1 3) ∘ slot (exchange 0 2) := by
    funext k; simp only [slot,Function.comp_apply]; repeat' first | omega | split
  simp only [sources,need,width]
  by_cases a : 3 ≤ n <;> by_cases b : 4 ≤ n <;> simp [show max 0 2 = 2 by decide, show max 1 3 = 3 by decide, a,b,h] <;> omega

def finish (c g : Nat) (p : Option (List Shuffle)) (xs : Option (List Nat)) :=
  let f := if p.isSome then (if xs.isSome then 0 else 2) else 6
  let (code,gas) := Segment.rawMeter c g f
  (code,gas,if code ≠ 0 then [if code = 14 then gas else 0] else xs.getD [])

theorem charging (op arg n g : Nat) :
    finish (baseGas op) g (plan op arg) ((plan op arg).bind (sources · n)) =
      Machine.compound op arg n g := by
  unfold Machine.compound finish
  cases hp : plan op arg with
  | none =>
    simp only [Segment.rawMeter, Option.bind_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    split <;> simp <;> try split <;> rfl
  | some ss =>
    cases hs : sources ss n <;> simp [Segment.rawMeter,hs]
    all_goals repeat' first | rfl | split | omega
end Ordinary

namespace Ordinary
open Machine Machine.Shuffle
def lower (op arg : Nat) : Option (List Shuffle) :=
  let x := (arg/256)%16
  let y := (arg/16)%16
  let z := arg%16
  match op with
  | 16 => if y = 0 ∨ y ≥ z then none else some [exchange (y) (z)]
  | 17 => some [exchange (0) (arg)]
  | 64 => some [exchange (2) ((op % 16)), exchange (1) (y), exchange (0) (z)]
  | 65 => some [exchange (2) ((op % 16)), exchange (1) (y), exchange (0) (z)]
  | 66 => some [exchange (2) ((op % 16)), exchange (1) (y), exchange (0) (z)]
  | 67 => some [exchange (2) ((op % 16)), exchange (1) (y), exchange (0) (z)]
  | 68 => some [exchange (2) ((op % 16)), exchange (1) (y), exchange (0) (z)]
  | 69 => some [exchange (2) ((op % 16)), exchange (1) (y), exchange (0) (z)]
  | 70 => some [exchange (2) ((op % 16)), exchange (1) (y), exchange (0) (z)]
  | 71 => some [exchange (2) ((op % 16)), exchange (1) (y), exchange (0) (z)]
  | 72 => some [exchange (2) ((op % 16)), exchange (1) (y), exchange (0) (z)]
  | 73 => some [exchange (2) ((op % 16)), exchange (1) (y), exchange (0) (z)]
  | 74 => some [exchange (2) ((op % 16)), exchange (1) (y), exchange (0) (z)]
  | 75 => some [exchange (2) ((op % 16)), exchange (1) (y), exchange (0) (z)]
  | 76 => some [exchange (2) ((op % 16)), exchange (1) (y), exchange (0) (z)]
  | 77 => some [exchange (2) ((op % 16)), exchange (1) (y), exchange (0) (z)]
  | 78 => some [exchange (2) ((op % 16)), exchange (1) (y), exchange (0) (z)]
  | 79 => some [exchange (2) ((op % 16)), exchange (1) (y), exchange (0) (z)]
  | 80 => some [exchange (1) (y), exchange (0) (z)]
  | 81 => some [exchange (0) (y), push (z)]
  | 82 => some [push (y), exchange (0) (1), exchange (0) (z)]
  | 83 => some [push (y), push (z+1)]
  | 84 => match arg/4096 with
    | 0 => some [exchange (2) (x), exchange (1) (y), exchange (0) (z)]
    | 1 => some [exchange (1) (x), exchange (0) (y), push (z)]
    | 2 => some [exchange (1) (x), push (y), exchange (0) (1), exchange (0) (z)]
    | 3 => some [exchange (0) (x), push (y), push (z+1)]
    | 4 => some [push (x), exchange (0) (2), exchange (1) (y), exchange (0) (z)]
    | 5 => some [push (x), exchange (0) (1), exchange (0) (y), push (z)]
    | 6 => some [push (x), exchange (0) (1), push (y), exchange (0) (1), exchange (0) (z)]
    | 7 => some [push (x), push (y+1), push (z+2)]
    | _ => none
  | 86 => some [push (arg)]
  | 87 => some [pop arg]
  | 88 => some [exchange (1) (2), exchange (0) (1)]
  | 89 => some [exchange (0) (1), exchange (1) (2)]
  | 90 => some [exchange (0) (2), exchange (1) (3)]
  | 91 => some [pop (0), pop (0)]
  | 92 => some [push (1), push (1)]
  | 93 => some [push (3), push (3)]
  | 95 => some (if y = 0 then List.replicate z (pop 0) else List.replicate y (push z))
  | 102 => some [exchange (0) (1), push (1)]
  | _ => none
def selected : List Nat := [16, 17, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 95, 102]
def Match (p q : Option (List Shuffle)) (n : Nat) : Prop :=
  p.isSome = q.isSome ∧ p.bind (sources · n) = q.bind (sources · n)
theorem swapAfterPush (x : Nat) (ss : List Shuffle) (n : Nat) :
    sources (push x :: exchange 0 2 :: ss) n = sources (push x :: exchange 2 0 :: ss) n := by
  change (if need (push x) ≤ n then (sources (exchange 0 2 :: ss) (width (push x) n)).map (List.map (slot (push x))) else none) = _
  rw [symmetric 0 2]; rfl
theorem matchPlan (op arg n : Nat) (h : op ∈ selected) :
    Match (lower op arg) (plan op arg) n := by
  simp only [selected, List.mem_cons, List.not_mem_nil] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  all_goals try exact ⟨rfl,rfl⟩
  · simp only [lower,plan]; split <;> split <;> first | exact ⟨rfl,rfl⟩ | omega
  · simp only [lower,plan]
    generalize arg / 4096 = k
    rcases k with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | _))))))) <;> try exact ⟨rfl,rfl⟩
    constructor
    · rfl
    simp only [Option.bind_some, show ¬ (84:Nat) < 80 by decide, ↓reduceIte]
    exact swapAfterPush _ _ _
  · exact ⟨rfl,twoSwap n⟩
  · contradiction
end Ordinary

namespace Ordinary
open Machine Machine.Shuffle

def forward (op arg n g : Nat) :=
  let p := lower op arg
  let xs := p.bind (fun ss => execute ss n id)
  let cost := if op = 84 then 34 else if (op ≥ 88 ∧ op ≤ 93) ∨ op = 102 then 18 else 26
  finish cost g p xs

theorem equal (op arg n g : Nat) (keep : op ∈ selected) :
    forward op arg n g = Machine.compound op arg n g := by
  have h := matchPlan op arg n keep
  have eg : (fun ss => execute ss n id) = (fun ss => sources ss n) := by
    funext ss; exact tagged ss n
  rw [← charging]
  simp only [forward, finish, eg, h.1, h.2]
  rfl

end Ordinary
namespace Ordinary
open Machine Machine.Shuffle
theorem traceLength (ss : List Shuffle) (n : Nat) (f : Nat → Nat) (out : List Nat)
    (ok : execute ss n f = some out) : out.length ≤ n+ss.length := by
  induction ss generalizing n f with
  | nil => simp [execute] at ok; subst out; simp
  | cons s ss ih =>
    simp only [execute] at ok
    split at ok
    · have lim := ih _ _ ok
      have step : grow s n ≤ n+1 := by cases s <;> simp [grow] <;> omega
      simp only [List.length_cons]
      omega
    · contradiction

theorem planLength (op arg : Nat) (ss : List Shuffle) (ok : lower op arg = some ss) :
    ss.length ≤ 15 := by
  unfold lower at ok
  dsimp only at ok
  split at ok <;> (repeat' first | split at ok | contradiction | (simp at ok; subst ss; simp <;> omega))
theorem outputSize (op arg n : Nat) (xs : List Nat) (depth : n ≤ 256)
    (ok : (lower op arg).bind (fun ss => execute ss n id) = some xs) :
    xs.length ≤ 271 := by
  cases h : lower op arg with
  | none => simp [h] at ok
  | some ss =>
    simp only [h, Option.bind_some] at ok
    have t := traceLength ss n id xs ok
    have b := planLength op arg ss h
    omega
end Ordinary
