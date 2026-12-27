import Machine

namespace Machine.ShuffleProgram

-- A top-first sequence of ordinary shuffle instructions. 16 and 17
-- start longer encodings and must never be treated as single bytes.
def decode (b : Nat) : Option Shuffle :=
  if b < 64 ∧ b ≠ 16 ∧ b ≠ 17 then some (shuffle b) else none

theorem domain (b : Nat) :
    (decode b).isSome = true ↔ b < 64 ∧ b ≠ 16 ∧ b ≠ 17 := by
  unfold decode
  split <;> simp_all

-- Pull the next instruction's input requirement back across this one.
def required : List Shuffle → Nat
  | [] => 0
  | s::ss => max (need s) (match s with
    | .push _ => required ss - 1
    | .pop _ => required ss + 1
    | _ => required ss)

theorem more (s : Shuffle) (ss : List Shuffle) (n : Nat) :
    required (s::ss) ≤ n ↔ need s ≤ n ∧ required ss ≤ width s n := by
  cases s <;> simp only [required,width,need] <;> omega

def depth : List Shuffle → Nat → Nat
  | [], n => n
  | s::ss, n => depth ss (width s n)

def origin : List Shuffle → Nat → Nat
  | [], j => j
  | s::ss, j => slot s (origin ss j)

theorem joinDepth (xs ys : List Shuffle) (n : Nat) :
    depth (xs ++ ys) n = depth ys (depth xs n) := by
  induction xs generalizing n <;> simp_all [depth]

theorem split (xs ys : List Shuffle) (n : Nat) :
    required (xs ++ ys) ≤ n ↔ required xs ≤ n ∧ required ys ≤ depth xs n := by
  induction xs generalizing n with
  | nil => simp [required,depth]
  | cons s ss ih => simp only [List.cons_append,more,ih,depth,and_assoc]

theorem compose (xs ys : List Shuffle) (j : Nat) :
    origin (xs ++ ys) j = origin xs (origin ys j) := by
  induction xs <;> simp_all [origin]

theorem bounded (ss : List Shuffle) (n j : Nat) (ok : required ss ≤ n)
    (out : j < depth ss n) : origin ss j < n := by
  induction ss generalizing n with
  | nil => exact out
  | cons s ss ih =>
    obtain ⟨a,b⟩ := (more s ss n).mp ok
    exact within s n _ a (ih _ b out)

-- Accumulate the charge for each attempted event, including an unpaid one.
-- A failed run has no ordinary result stack. Its exception payload is separate.
structure Report (α : Type) where
  code : Nat
  gas : Nat
  steps : Nat
  stack : List α

def run {α : Type} (g : Nat) : List Shuffle → Nat → (Nat → α) → Nat → Nat → Report α
  | [], n, get, cost, k =>
    if g < cost+5 then ⟨14,cost+5,k+2,[]⟩
    else ⟨0,cost+5,k+1,(List.range n).map get⟩
  | s::ss, n, get, cost, k =>
    if g < cost+18 then ⟨14,cost+18,k+2,[]⟩
    else if n < need s then
      if g < cost+68 then ⟨14,cost+68,k+3,[]⟩ else ⟨2,cost+68,k+2,[]⟩
    else run g ss (width s n) (fun j => get (slot s j)) (cost+18) (k+1)

variable {α : Type} (g : Nat)

theorem prefixRun (xs ys : List Shuffle) (n : Nat) (get : Nat → α) (cost k : Nat)
    (ok : required xs ≤ n) (paid : cost + 18*xs.length ≤ g) :
    run g (xs ++ ys) n get cost k =
      run g ys (depth xs n) (fun j => get (origin xs j)) (cost + 18*xs.length) (k+xs.length) := by
  induction xs generalizing n get cost k with
  | nil => simp [origin,depth]
  | cons s ss ih =>
    obtain ⟨a,b⟩ := (more s ss n).mp ok
    rw [List.length_cons] at paid
    rw [List.cons_append,run,ite_eq_right (by omega),ite_eq_right (by omega),
      ih _ _ _ _ b (by omega),List.length_cons,depth]
    rw [show cost+18+18*ss.length = cost+18*(ss.length+1) by omega,
      show k+1+ss.length = k+(ss.length+1) by omega]
    rfl

theorem success (ss : List Shuffle) (n : Nat) (get : Nat → α) (cost k : Nat) :
    (run g ss n get cost k).code = 0 ↔
      required ss ≤ n ∧ cost + 18*ss.length + 5 ≤ g := by
  induction ss generalizing n get cost k with
  | nil => simp [run,required]; split <;> simp <;> omega
  | cons s ss ih =>
    rw [run,more,List.length_cons]
    split
    · simp; omega
    · split
      · split <;> simp <;> omega
      · rw [ih]; omega

theorem result (ss : List Shuffle) (n : Nat) (get : Nat → α)
    (ok : required ss ≤ n) (paid : 18*ss.length+5 ≤ g) :
    run g ss n get 0 0 =
      ⟨0,18*ss.length+5,ss.length+1,(List.range (depth ss n)).map (fun j => get (origin ss j))⟩ := by
  have h := prefixRun g ss [] n get 0 0 ok (by omega)
  simpa [run,show ¬g < 18*ss.length+5 by omega] using h

theorem short (xs ys : List Shuffle) (s : Shuffle) (n : Nat) (get : Nat → α)
    (ok : required xs ≤ n) (paid : 18*xs.length ≤ g) (bad : depth xs n < need s) :
    run g (xs ++ s::ys) n get 0 0 =
      if g < 18*xs.length+18 then ⟨14,18*xs.length+18,xs.length+2,[]⟩
      else if g < 18*xs.length+68 then ⟨14,18*xs.length+68,xs.length+3,[]⟩
      else ⟨2,18*xs.length+68,xs.length+2,[]⟩ := by
  rw [prefixRun g xs (s::ys) n get 0 0 ok (by omega)]
  simp [run,bad]

theorem firstMissing (ss : List Shuffle) (n : Nat) (bad : n < required ss) :
    ∃ xs s ys, ss = xs ++ s::ys ∧ required xs ≤ n ∧ depth xs n < need s := by
  induction ss generalizing n with
  | nil => simp [required] at bad
  | cons s ss ih =>
    by_cases h : n < need s
    · exact ⟨[],s,ss,rfl,Nat.zero_le _,h⟩
    · have ht : width s n < required ss := by
        have e := more s ss n
        omega
      obtain ⟨xs,t,ys,e,a,b⟩ := ih _ ht
      exact ⟨s::xs,t,ys,by rw [e];rfl,(more s xs n).mpr ⟨by omega,a⟩,b⟩

theorem readSlot (ss : List Shuffle) (n j : Nat) (get : Nat → α)
    (ok : required ss ≤ n) (paid : 18*ss.length+5 ≤ g) (out : j < depth ss n) :
    (run g ss n get 0 0).stack[j]? = some (get (origin ss j)) := by
  rw [result g ss n get ok paid]
  simp [out]

theorem aliases (ss : List Shuffle) (n i j : Nat)
    (ok : required ss ≤ n) (paid : 18*ss.length+5 ≤ g)
    (a : i < depth ss n) (b : j < depth ss n) :
    (∀ get : Nat → Nat, (run g ss n get 0 0).stack[i]? = (run g ss n get 0 0).stack[j]?) ↔
      origin ss i = origin ss j := by
  simp only [readSlot g ss n i _ ok paid a, readSlot g ss n j _ ok paid b, Option.some.injEq]
  exact ⟨fun h => h id, fun h get => congrArg get h⟩

def receipt (r : Report Nat) : Nat × Nat × List Nat :=
  (r.code,r.gas,if r.code = 14 then [r.gas] else if r.code = 2 then [0] else r.stack)

theorem singleton (s : Shuffle) (n : Nat) :
    receipt (run g [s] n id 0 0) = shuffleResult s n g := by
  by_cases h : g < 18
  · simp [receipt,run,shuffleResult,h]
  by_cases a : n < need s
  · by_cases b : g < 68 <;> simp [receipt,run,shuffleResult,h,a,b]
  by_cases b : g < 23 <;> simp [receipt,run,shuffleResult,h,a,b]

private def sample (bs : List Nat) (n g : Nat) :=
  receipt (run g (bs.map shuffle) n id 0 0)

#guard (decode 16).isNone && (decode 17).isNone && (decode 64).isNone
#guard required [shuffle 32,shuffle 47] = 15
#guard required [shuffle 48,shuffle 47] = 17
#guard sample [32,33,1] 1 59 = (0,59,[0,0,0])
#guard sample [48,63] 16 35 = (14,36,[36])
#guard sample [48,63] 16 85 = (14,86,[86])
#guard sample [48,63] 16 86 = (2,86,[0])
#guard sample [48,63] 17 40 = (14,41,[41])
#guard sample [48,63] 17 41 = (0,41,(List.range 14).map (·+2) ++ [1])
#guard sample [1,49] 2 41 = (0,41,[1])

end Machine.ShuffleProgram

#print axioms Machine.ShuffleProgram.domain
#print axioms Machine.ShuffleProgram.more
#print axioms Machine.ShuffleProgram.joinDepth
#print axioms Machine.ShuffleProgram.split
#print axioms Machine.ShuffleProgram.compose
#print axioms Machine.ShuffleProgram.bounded
#print axioms Machine.ShuffleProgram.prefixRun
#print axioms Machine.ShuffleProgram.success
#print axioms Machine.ShuffleProgram.result
#print axioms Machine.ShuffleProgram.short
#print axioms Machine.ShuffleProgram.firstMissing
#print axioms Machine.ShuffleProgram.readSlot
#print axioms Machine.ShuffleProgram.aliases
#print axioms Machine.ShuffleProgram.singleton
