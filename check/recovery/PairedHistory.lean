namespace PairedHistory

-- Opaque labels are compared for equality only.
abbrev Identity := Nat × Nat × Nat × String

structure Block where
  id : Identity
  tx : List (String × Nat)
  delivered : List String
  queued : List String
  deriving DecidableEq

abbrev Mark := Identity × Nat
abbrev History := List Block

def through (history : History) (n : Nat) :=
  history.takeWhile (fun b => decide (b.id.1 ≤ n))

def output (history : History) := history.flatMap Block.delivered
def charges (history : History) := ((history.flatMap Block.tx).map Prod.snd).sum
def roots (history : History) := history.map (fun b => b.id.2.2.2)
def delta (s t : History) := t.drop s.length

def checked (bit : Nat) (catalog : History) (rows : List Mark) : Option History :=
  if rows.all (fun r => r.2.testBit bit) ∧ rows.map Prod.fst = catalog.map Block.id
  then some catalog else none

structure Pair where
  init : Nat
  gc : Nat
  shard : Nat
  scan : Nat
  last : Nat
  client : Nat
  keeper : Nat
  archive : Nat
  cpp : List Mark
  rust : List Mark

def aligned (x : Pair) :=
  x.init = 0 ∧ x.gc = 0 ∧ x.scan ≤ x.shard ∧ x.shard = x.last ∧
  x.last = x.client ∧ x.last = x.keeper ∧ x.last = x.archive

instance (x : Pair) : Decidable (aligned x) := by unfold aligned; infer_instance

def readPair (book : History) (x : Pair) : Option (History × History) := do
  if aligned x then
    let c ← checked 22 (through book x.shard) x.cpp
    let r ← checked 10 (through book x.last) x.rust
    return (c,r)
  else none

theorem matching {bit cat rows h} (ok : checked bit cat rows = some h) :
    h = cat ∧ rows.map Prod.fst = cat.map Block.id ∧
    ∀ m ∈ rows, m.2.testBit bit = true := by
  unfold checked at ok
  split at ok
  · next flag =>
    exact ⟨(Option.some.inj ok).symm,flag.2,List.all_eq_true.mp flag.1⟩
  · contradiction

theorem paired {book x c r} (ok : readPair book x = some (c,r)) :
    aligned x ∧ c = through book x.shard ∧ r = c ∧
    x.cpp.map Prod.fst = x.rust.map Prod.fst ∧
    (∀ a ∈ x.cpp, a.2.testBit 22 = true) ∧ (∀ a ∈ x.rust, a.2.testBit 10 = true) := by
  by_cases p : aligned x
  · cases h : checked 22 (through book x.shard) x.cpp with
    | none => simp [readPair,p,h] at ok
    | some v =>
      cases k : checked 10 (through book x.last) x.rust with
      | none => simp [readPair,p,h,k] at ok
      | some w =>
        simp [readPair,p,h,k] at ok
        obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨hv,cv,av⟩ := matching h
        obtain ⟨hw,cw,aw⟩ := matching k
        rw [← p.2.2.2.1] at hw cw
        exact ⟨p,hv,hw.trans hv.symm,cv.trans cw.symm,av,aw⟩
  · simp [readPair,p] at ok

theorem extendsAt (book : History) {a b : Nat} (le : a ≤ b) :
    through book a <+: through book b := by
  induction book with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    by_cases below : x.id.1 ≤ a
    · obtain ⟨ys,h⟩ := ih
      exact ⟨ys,by simp [through,below,Nat.le_trans below le] at h ⊢; exact h⟩
    · simp [through,below]

theorem advance {book x y c r d s}
    (before : readPair book x = some (c,r)) (after : readPair book y = some (d,s))
    (le : x.shard ≤ y.shard) :
    c ++ delta r s = d ∧ output r ++ output (delta c d) = output s ∧
    charges c + charges (delta r s) = charges d ∧
    roots c ++ roots (delta c d) = roots s := by
  obtain ⟨_,ec,rfl,_⟩ := paired before
  obtain ⟨_,ed,rfl,_⟩ := paired after
  have pre : r <+: s := by rw [ec,ed]; exact extendsAt book le
  obtain ⟨z,rfl⟩ := pre
  simp [output,delta,charges,roots]

theorem restart {book x y c r d s}
    (before : readPair book x = some (c,r)) (after : readPair book y = some (d,s))
    (same : x.shard = y.shard) :
    r = d ∧ delta c s = [] ∧ output d = output c ∧ charges d = charges r ∧
    roots s = roots r := by
  obtain ⟨_,ec,rfl,_⟩ := paired before
  obtain ⟨_,ed,rfl,_⟩ := paired after
  simp [delta,ec,ed,same]

theorem fresh {book x y c r d s}
    (before : readPair book x = some (c,r)) (after : readPair book y = some (d,s))
    (le : x.shard ≤ y.shard) (project : Block → List String)
    (unique : (book.flatMap project).Nodup) :
    ((delta r s).flatMap project).Nodup ∧
    ∀ label ∈ c.flatMap project, label ∉ (delta r s).flatMap project := by
  have decomp := (advance before after le).1
  have sub : d <+: book := by
    rw [(paired after).2.1]
    exact List.takeWhile_prefix _
  obtain ⟨tail,h⟩ := sub
  have split : c ++ delta r s ++ tail = book := by rw [decomp]; exact h
  rw [← split,List.flatMap_append,List.flatMap_append] at unique
  obtain ⟨_,nodup,disjoint⟩ := List.nodup_append.mp (List.nodup_append.mp unique).1
  exact ⟨nodup, fun label left right => disjoint label left label right rfl⟩

#print axioms fresh
#print axioms matching
#print axioms paired
#print axioms extendsAt
#print axioms advance
#print axioms restart

-- Each accepted observation extends the previous cut, possibly by zero
-- blocks. A failed read or a decreasing cut invalidates the whole trace.
def collect (book : History) (x : Pair) (prior : History) :
    List Pair → Option (History × History)
  | [] => some ([], prior)
  | y :: ys => do
      if x.shard ≤ y.shard then
        let (d,s) ← readPair book y
        let (suffix,last) ← collect book y s ys
        return (delta prior d ++ suffix, last)
      else none

theorem trace {book x c r ys changes last}
    (start : readPair book x = some (c,r))
    (ok : collect book x r ys = some (changes,last)) :
    c ++ changes = last ∧ last <+: book := by
  induction ys generalizing x c r changes with
  | nil =>
    simp [collect] at ok
    obtain ⟨rfl,rfl⟩ := ok
    obtain ⟨_,eq,same,_⟩ := paired start
    simp [same,eq,through,List.takeWhile_prefix]
  | cons y ys ih =>
    by_cases le : x.shard ≤ y.shard
    · cases step : readPair book y with
      | none => simp [collect,le,step] at ok
      | some p =>
        obtain ⟨d,s⟩ := p
        cases more : collect book y s ys with
        | none => simp [collect,le,step,more] at ok
        | some p =>
          obtain ⟨tail,z⟩ := p
          simp [collect,le,step,more] at ok
          obtain ⟨rfl,rfl⟩ := ok
          obtain ⟨join,sub⟩ := ih step more
          have same := (paired step).2.2.1
          subst s
          exact ⟨by rw [← List.append_assoc,(advance start step le).1,join],sub⟩
    · simp [collect,le] at ok

theorem traceEffects {book x c r ys changes last}
    (start : readPair book x = some (c,r))
    (ok : collect book x r ys = some (changes,last)) :
    output c ++ output changes = output last ∧
    charges c + charges changes = charges last ∧
    roots c ++ roots changes = roots last := by
  rw [← (trace start ok).1]
  simp [output,charges,roots]

theorem traceFresh {book x c r ys changes last}
    (start : readPair book x = some (c,r))
    (ok : collect book x r ys = some (changes,last))
    (project : Block → List String) (unique : (book.flatMap project).Nodup) :
    ((c.flatMap project) ++ (changes.flatMap project)).Nodup := by
  obtain ⟨eq,tail,h⟩ := trace start ok
  rw [← h,← eq,List.flatMap_append,List.flatMap_append] at unique
  exact (List.nodup_append.mp unique).1

#print axioms trace
#print axioms traceEffects
#print axioms traceFresh
end PairedHistory

namespace PairedHistory
private def a : Block := ⟨(1,0,1,"a"), [("t",3)], [], ["m"]⟩
private def b : Block := ⟨(2,0,2,"b"), [("u",4)], ["m"], []⟩
private def snap (n : Nat) (h : History) : Pair :=
  ⟨0,0,n,0,n,n,n,n,h.map (fun t => (t.id,4194304)),h.map (fun t => (t.id,1024))⟩
private def first := snap 1 [a]
private def second := snap 2 [a,b]
#guard (readPair [a,b] first == some ([a],[a]))
#guard (collect [a,b] first [a] [first,second,second] == some ([b],[a,b]))
#guard (collect [a,b] first [a] [second,first] == none)
#guard (readPair [a,b] { first with rust := first.cpp } == none)
#guard (readPair [a,b] { first with cpp := [((1,0,1,"x"),4194304)] } == none)
#guard (readPair [a,b] { first with scan := 2 } == none)
end PairedHistory
