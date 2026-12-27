import SeedContext

namespace SeedSequence

-- Compose the four seed instructions in SeedContext order. A nonzero
-- selector uses a signed eight-bit immediate. The oracle supplies three
-- words. Slot 6 is read after each update, then slot 3 before return.

open SeedContext

abbrev C := Context (Option Int)

abbrev Word := Fin (2^256)

abbrev Oracle := Int → Int → Word × Word × Word

structure Op where
  k : Nat
  x : Int

def code (a : Op) : List Nat :=
  (if a.k=0 then [] else [128,(a.x % 256).toNat]) ++
  [248,if a.k < 2 then 16+a.k else 18+a.k,248,38]

def seed (c : C) := c.inner[6]?.join.getD 0

def good (c : C) := ∃ v : Int, c.inner[6]? = some (some v) ∧ 0 ≤ v ∧ v < 2^256

def valid (a : Op) := a.k < 4 ∧ -128 ≤ a.x ∧ a.x < 128 ∧ result a.k 0 a.x = 0

def read (o : Oracle) (c : C) (a : Op) :=
  let w := o (seed c) a.x
  readback c a.k a.x w.1.val w.2.1.val w.2.2.val

def next (o : Oracle) (z : Int) (a : Op) :=
  let w := o z a.x
  updated a.k a.x w.1.val w.2.2.val

def push (o : Oracle) (z : Int) (a : Op) :=
  let w := o z a.x
  payload a.k a.x w.1.val w.2.1.val w.2.2.val

theorem readValues (o : Oracle) (c : C) (a : Op) :
    (read o c a).1 = push o (seed c) a :=
  (observe c a.k a.x _ _ _).1

theorem written (o : Oracle) (c : C) (a : Op) :
    (read o c a).2.inner[6]? = some (some (next o (seed c) a)) :=
  (observe c a.k a.x _ _ _).2.2.2.1

theorem handoff (o : Oracle) (c : C) (a : Op) :
    seed (read o c a).2 = next o (seed c) a := by simp [seed,written]

theorem bounded (o : Oracle) (z : Int) (a : Op) (h : valid a) :
    0 ≤ next o z a ∧ next o z a < 2^256 := by
  have p := (o z a.x).1.isLt
  have q := (o z a.x).2.2.isLt
  have v := h.2.2.2
  simp [result] at v
  unfold next updated
  simp only
  (repeat' split) <;> omega

theorem ready (o : Oracle) (c : C) (a : Op) (h : valid a) :
    good (read o c a).2 := ⟨_,written o c a,bounded o _ a h⟩

def eval (o : Oracle) (c : C) (xs : List Int) : List Op → C × List Int
  | [] => (c,xs)
  | a::l =>
    let y := read o c a
    eval o y.2 (xs++y.1) l

def project (o : Oracle) (z : Int) (xs : List Int) : List Op → Int × List Int
  | [] => (z,xs)
  | a::l => project o (next o z a) (xs++push o z a) l

theorem trace (o : Oracle) (c : C) (xs : List Int) (l : List Op) :
    (seed (eval o c xs l).1,(eval o c xs l).2) = project o (seed c) xs l := by
  induction l generalizing c xs with
  | nil => rfl
  | cons a l ih =>
    rw [eval,project]
    simp only
    rw [ih,readValues,handoff]

theorem stable (o : Oracle) (c : C) (xs : List Int) (l : List Op) :
    let d := (eval o c xs l).1
    d.inner.length = c.inner.length ∧ d.extra = c.extra ∧ ∀ i, 6 ≠ i → d.inner[i]? = c.inner[i]? := by
  induction l generalizing c xs with
  | nil => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨p,q,r⟩ := ih (read o c a).2 (xs++(read o c a).1)
    have obs := observe c a.k a.x (o (seed c) a.x).1.val (o (seed c) a.x).2.1.val (o (seed c) a.x).2.2.val
    exact ⟨p.trans obs.2.2.1,q.trans obs.2.1,fun i h => (r i h).trans (obs.2.2.2.2 i h)⟩

theorem chainReady (o : Oracle) (c : C) (xs : List Int) (l : List Op)
    (h : good c) (v : ∀ a ∈ l, valid a) : good (eval o c xs l).1 := by
  induction l generalizing c xs with
  | nil => exact h
  | cons a l ih =>
    exact ih _ _ (ready o c a (v a (by simp))) (fun x p => v x (by simp [p]))

theorem compose (o : Oracle) (c : C) (xs : List Int) (l r : List Op) :
    eval o c xs (l++r) = eval o (eval o c xs l).1 (eval o c xs l).2 r := by
  induction l generalizing c xs with
  | nil => rfl
  | cons a l ih => exact ih _ _

theorem nextCall (o : Oracle) (c : C) (xs : List Int) (l : List Op) (a : Op) :
    let z := project o (seed c) xs l
    (eval o c xs (l++[a])).2 = z.2 ++ push o z.1 a := by
  rw [compose, ← trace]
  simp [eval,readValues]

abbrev Event := Nat × Nat

def prefixFees (a : Op) : List Event := if a.k=0 then [] else [(26,1)]

def block (n m : Nat) (a : Op) : List Event :=
  prefixFees a ++ [(26,1),(n,0),(m,0),(26,1)]

def stagesList (n m : Nat) : List Op → List Event
  | [] => [(26,1),(5,1)]
  | a::l =>
    if result a.k 0 a.x = 0 then block n m a ++ stagesList n m l
    else prefixFees a ++ [(26,1),(50,1)]

def failure : List Op → Nat
  | [] => 0
  | a::l => if result a.k 0 a.x = 0 then failure l else result a.k 0 a.x

def meter (g u n : Nat) : List Event → Nat × Nat
  | [] => (u,n)
  | (x,y)::l =>
    if g < u+x then (u+x,n+y+1) else meter g (u+x) (n+y) l

theorem cost (g u n : Nat) (es : List Event) :
    (meter g u n es).1 = Machine.Page.charge g u (es.map Prod.fst) := by
  induction es generalizing u n with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨x,y⟩ := e
    simp only [meter,List.map_cons,Machine.Page.charge]
    split
    · rfl
    · exact ih _ _

theorem funded (es : List Event) (g u n : Nat) (h : u+(es.map Prod.fst).sum ≤ g) :
    meter g u n es = (u+(es.map Prod.fst).sum,n+(es.map Prod.snd).sum) := by
  induction es generalizing u n with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨x,y⟩ := e
    simp only [List.map_cons,List.sum_cons] at *
    rw [meter,ite_eq_right (by omega),ih _ _ (by omega)]
    simp [Nat.add_assoc]

theorem aborted (n m : Nat) (a : Op) (l : List Op) (e : result a.k 0 a.x ≠ 0) :
    stagesList n m (a::l) = prefixFees a ++ [(26,1),(50,1)] ∧ failure (a::l) = result a.k 0 a.x := by
  simp [stagesList,failure,e]

def prep (l : List Op) := (l.filter (fun a => a.k != 0)).length

theorem total (n m : Nat) (l : List Op) (v : ∀ a ∈ l, valid a) :
    ((stagesList n m l).map Prod.fst).sum = (52+n+m)*l.length + 26*prep l + 31 ∧
    ((stagesList n m l).map Prod.snd).sum = 2*l.length + prep l + 2 ∧ failure l = 0 := by
  induction l with
  | nil => simp [prep,stagesList,failure]
  | cons a l ih =>
    obtain ⟨x,y,z⟩ := ih (fun c h => v c (by simp [h]))
    have e := (v a (by simp)).2.2.2
    simp only [stagesList,failure,e,z,↓reduceIte]
    by_cases eq : a.k=0 <;>
      simp [block,prefixFees,eq,x,y,prep,Nat.mul_succ]
    all_goals omega

def initial (b : Bool) : List Event := if b then [(26,1)] else []

def charges (c : C) (b : Bool) (l : List Op) :=
  initial b ++ stagesList c.inner.length (c.extra.length+1) l

structure Receipt where
  status : Int
  gas : Nat
  ticks : Nat
  commit : Bool
  stack : List Int

def execute (o : Oracle) (c : C) (xs : List Int) (b : Bool) (g : Nat) (l : List Op) : Receipt :=
  let t := meter g 0 0 (charges c b l)
  let saved := b && decide (26 ≤ g)
  if g < t.1 then ⟨-14,t.1,t.2,saved,[t.1]⟩ else
  if failure l ≠ 0 then ⟨failure l,t.1,t.2,saved,[0]⟩ else
  let r := eval o c xs l
  ⟨0,t.1,t.2,true,r.2 ++ [(r.1.inner[3]?.join).getD 0]⟩

def due (c : C) (b : Bool) (l : List Op) := ((charges c b l).map Prod.fst).sum

theorem exhausted (o : Oracle) (c : C) (xs : List Int) (b : Bool) (g : Nat) (l : List Op) :
    (execute o c xs b g l).status = -14 ↔ g < due c b l := by
  have h : g < (meter g 0 0 (charges c b l)).1 ↔ g < due c b l := by
    rw [cost,Writes.threshold,Nat.zero_add];rfl
  unfold execute
  simp only
  split
  · simp_all
  · split <;> simp_all <;> omega

theorem success (o : Oracle) (c : C) (xs : List Int) (b : Bool) (g : Nat) (l : List Op)
    (v : ∀ a ∈ l, valid a) (h : due c b l ≤ g) :
    execute o c xs b g l =
    ⟨0,due c b l,((charges c b l).map Prod.snd).sum,true,
      (project o (seed c) xs l).2 ++ [(c.inner[3]?.join).getD 0]⟩ := by
  have r := funded (charges c b l) g 0 0 (by simpa [due] using h)
  have p := (stable o c xs l).2.2 3 (by decide)
  have u := (total 0 0 l v).2.2
  unfold due at *
  simp [execute,r,Nat.not_lt.mpr h,p,u,← trace]

theorem reject (o : Oracle) (c : C) (xs : List Int) (b : Bool) (g : Nat) (l : List Op)
    (v : failure l ≠ 0) (h : due c b l ≤ g) :
    execute o c xs b g l =
      ⟨failure l,due c b l,((charges c b l).map Prod.snd).sum,b && decide (26 ≤ g),[0]⟩ := by
  have r := funded (charges c b l) g 0 0 (by simpa [due] using h)
  unfold due at *
  simp [execute,r,Nat.not_lt.mpr h,v]

theorem feeShape (o : Oracle) (c : C) (xs : List Int) (l r : List Op) (b : Bool) :
    charges (eval o c xs l).1 b r = charges c b r := by
  have p := stable o c xs l
  simp [charges,p.1,p.2.1]

theorem prefixFee (n m : Nat) (l tail : List Op) (v : ∀ a ∈ l, valid a) :
    stagesList n m (l++tail) = l.flatMap (block n m) ++ stagesList n m tail ∧
    failure (l++tail) = failure tail := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨p,q⟩ := ih (fun x h => v x (by simp [h]))
    simp [stagesList,failure,(v a (by simp)).2.2.2,p,q]

theorem closedBill (c : C) (b : Bool) (l : List Op) (v : ∀ a ∈ l, valid a) :
    due c b l = (if b then 26 else 0) +
      ((52+c.inner.length+(c.extra.length+1))*l.length+26*prep l+31) := by
  cases b <;> simp [due,charges,initial,(total _ _ l v).1]

#guard meter 25 0 0 [(26,1),(5,1)] == (26,2)
#guard meter 31 0 0 [(26,1),(5,1)] == (31,2)

end SeedSequence

#print axioms SeedSequence.readValues
#print axioms SeedSequence.written
#print axioms SeedSequence.handoff
#print axioms SeedSequence.bounded
#print axioms SeedSequence.ready
#print axioms SeedSequence.trace
#print axioms SeedSequence.stable
#print axioms SeedSequence.chainReady
#print axioms SeedSequence.compose
#print axioms SeedSequence.nextCall
#print axioms SeedSequence.cost
#print axioms SeedSequence.funded
#print axioms SeedSequence.aborted
#print axioms SeedSequence.total
#print axioms SeedSequence.exhausted
#print axioms SeedSequence.success
#print axioms SeedSequence.reject
#print axioms SeedSequence.feeShape
#print axioms SeedSequence.prefixFee
#print axioms SeedSequence.closedBill
