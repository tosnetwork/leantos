import Std

/- Finite neighbour queues. Identifiers are opaque ordered values.
   old and now record processing before and after the update.
   got records an import. The counter includes any extra imports. -/
namespace NeighborQueue

structure Place where
  time : Nat
  hash : Nat
  deriving Repr, DecidableEq

def Place.upTo (x y : Place) : Prop := x.time < y.time ∨ (x.time = y.time ∧ x.hash ≤ y.hash)

structure Msg where
  key : Place
  old : Bool
  now : Bool
  got : Bool
  deriving Repr

def reached (c : Place) (m : Msg) := c.time != 0 &&
  (m.key.time < c.time || (m.key.time == c.time && m.key.hash ≤ c.hash))

def legal (c : Place) (m : Msg) : Prop :=
  (m.old = true → m.now = true) ∧ (m.now = true → m.old = true ∨ reached c m = true)

def earlier (a b : Msg) := ¬ b.key.upTo a.key

def right (c : Place) (m : Msg) : Bool :=
  (m.got == (m.now && !m.old)) && (m.now || !reached c m)

def checked (c : Place) (m : Msg) : Bool :=
  if m.old then m.now && !m.got
  else if m.now then m.got && reached c m
  else !m.got && !reached c m

def imports : List Msg → Nat
  | [] => 0
  | m::ms => (if m.got then 1 else 0) + imports ms

def scan (c : Place) : List Msg → Nat → Bool
  | [], k => k == 0
  | m::ms, k =>
    if !checked c m then false else
    let take := m.now && !m.old
    if take && k == 0 then false else
    let rest := if take then k-1 else k
    if rest == 0 && m.key == c then true
    else if !m.now then rest == 0
    else scan c ms rest

def walk (c : Place) (xs : List Msg) (k : Nat) :=
  if k == 0 && c.time == 0 then true else scan c xs k

theorem status (c : Place) (m : Msg) : legal c m → checked c m = right c m := by
  unfold legal checked right
  cases m.old <;> cases m.now <;> cases m.got <;> cases reached c m <;> decide

theorem suffix (c : Place) (xs : List Msg)
    (law : ∀ m ∈ xs, legal c m) (far : ∀ m ∈ xs, reached c m = false)
    (zero : imports xs = 0) : xs.all (right c) = true := by
  induction xs with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at law far
    simp only [imports, Nat.add_eq_zero_iff] at zero
    have miss : m.got = false := by
      have z := zero.1
      cases t : m.got <;> simp_all
    have eq : m.now = m.old := by
      have l := law.1
      unfold legal at l
      simp [far.1] at l
      exact Bool.eq_iff_iff.mpr ⟨l.2,l.1⟩
    rw [List.all_cons,ih law.2 far.2 zero.2]
    simp [right, miss, eq, far.1]

theorem later (c : Place) (m y : Msg) (ord : earlier m y)
    (stop : m.key = c ∨ reached c m = false) : reached c y = false := by
  unfold earlier Place.upTo at ord
  rcases stop with rfl | neg
  · simp [reached]; omega
  · simp [reached] at neg ⊢; omega

theorem countEq (c : Place) (m : Msg) (ok : right c m = true) :
    (m.now && !m.old) = m.got ∧ (m.now = false → reached c m = false) := by
  simp [right] at ok
  exact ⟨ok.1.symm, fun h => ok.2.resolve_left (by simp [h])⟩

theorem noImports (c : Place) (xs : List Msg) (law : ∀ m ∈ xs, legal c m)
    (far : ∀ m ∈ xs, reached c m = false) (ok : xs.all (right c) = true) :
    imports xs = 0 := by
  induction xs with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at law far
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have h := law.1
    simp [legal,far.1] at h
    have miss : m.got = false := by
      rw [← (countEq c m ok.1).1]
      rw [Bool.eq_iff_iff.mpr ⟨h.2,h.1⟩]
      simp
    simp [imports,miss,ih law.2 far.2 ok.2]

theorem scanIff (c : Place) (xs : List Msg)
    (law : ∀ m ∈ xs, legal c m) (ord : xs.Pairwise earlier) (extra : Nat) :
    scan c xs (imports xs + extra) = true ↔ extra = 0 ∧ xs.all (right c) = true := by
  induction xs with
  | nil => simp [imports, scan]
  | cons m ms ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at law
    rw [List.pairwise_cons] at ord
    rw [scan, status c m law.1, List.all_cons]
    by_cases h : right c m = true
    · obtain ⟨debit,stop⟩ := countEq c m h
      have sub : (if m.got then imports (m::ms)+extra-1 else imports (m::ms)+extra)
          = imports ms + extra := by cases e : m.got <;> simp [imports,e] <;> omega
      have under : (m.got && imports (m::ms) + extra == 0) = false := by
        cases e : m.got <;> simp [imports,e] <;> omega
      simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, debit, under, sub,
        Bool.true_and]
      split
      · rename_i hit
        simp at hit
        have good := suffix c ms law.2 (fun y hy => later c m y (ord.1 y hy)
          (Or.inl hit.2)) hit.1.1
        simp [good,hit.1.2]
      · split
        · rename_i done
          simp at done
          simp only [beq_iff_eq, Nat.add_eq_zero_iff]
          have far := fun y hy => later c m y (ord.1 y hy) (Or.inr (stop done))
          constructor
          · exact fun z => ⟨z.2,suffix c ms law.2 far z.1⟩
          · intro ok
            exact ⟨noImports c ms law.2 far ok.2,ok.1⟩
        · exact ih law.2 ord.2
    · simp [h]

theorem walkIff (c : Place) (xs : List Msg)
    (law : ∀ m ∈ xs, legal c m) (ord : xs.Pairwise earlier) (extra : Nat) :
    walk c xs (imports xs + extra) = true ↔ extra = 0 ∧ xs.all (right c) = true := by
  unfold walk
  split
  · rename_i empty
    simp at empty
    have good := suffix c xs law (fun m _ => by simp [reached,empty.2]) empty.1.1
    simp [good,empty.1.2]
  · exact scanIff c xs law ord extra

#print axioms status
#print axioms suffix
#print axioms later
#print axioms countEq
#print axioms noImports
#print axioms scanIff
#print axioms walkIff


inductive Tree where
  | leaf (m : Msg)
  | fork (lt : Nat) (l r : Tree)

def Tree.items : Tree → List Msg
  | .leaf m => [m]
  | .fork _ l r => l.items ++ r.items

def contents (ts : List Tree) := (ts.map Tree.items).flatten

def ahead (m : Msg) : Tree → Prop
  | .leaf y => m.key.upTo y.key
  | .fork t _ _ => m.key.time < t

def Floor (t : Tree) : Prop :=
  match t with
  | .leaf _ => True
  | .fork k l r => ∀ m ∈ l.items ++ r.items, k ≤ m.key.time

inductive Trace : List Tree → List Msg → Prop where
  | done : Trace [] []
  | expand {k l r ts next ys} (inserted : next.Perm (l::r::ts))
      (tail : Trace next ys) : Trace (.fork k l r::ts) ys
  | emit {m ts ys} (first : ∀ t ∈ ts, ahead m t)
      (aug : ∀ t ∈ ts, Floor t) (tail : Trace ts ys) : Trace (.leaf m::ts) (m::ys)

theorem complete {ts ys} (h : Trace ts ys) : ys.Perm (contents ts) := by
  induction h with
  | done => exact .nil
  | expand ins _ ih =>
    exact ih.trans (by simpa [contents,Tree.items] using (ins.map Tree.items).flatten)
  | @emit m _ _ _ _ _ ih => simpa [contents,Tree.items] using ih.cons m

theorem ordered {ts ys} (h : Trace ts ys) : ys.Pairwise (fun a b => a.key.upTo b.key) := by
  induction h with
  | done => exact .nil
  | expand _ _ ih => exact ih
  | emit first aug tail ih =>
    rw [List.pairwise_cons]
    refine ⟨?_,ih⟩
    intro y hy
    have mem := (complete tail).mem_iff.mp hy
    simp only [contents,List.mem_flatten,List.mem_map] at mem
    obtain ⟨_,⟨t,ht,rfl⟩,hm⟩ := mem
    have f := first t ht
    have g := aug t ht
    cases t with
    | leaf z => simp [Tree.items] at hm; subst y; exact f
    | fork k l r => exact Or.inl (Nat.lt_of_lt_of_le f (g y hm))

theorem strict {ts ys} (h : Trace ts ys) (unique : ((contents ts).map Msg.key).Nodup) :
    ys.Pairwise earlier := by
  have u := ((complete h).map Msg.key).nodup_iff.mpr unique
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at u
  apply ((ordered h).and u).imp
  intro a b cond
  obtain ⟨le,ne⟩ := cond
  intro rev
  unfold Place.upTo at le rev
  apply ne
  cases ha : a.key
  cases hb : b.key
  rw [ha,hb] at le rev
  simp at le rev ⊢
  omega

theorem importsPerm {xs ys : List Msg} (h : xs.Perm ys) : imports xs = imports ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [imports,ih]
  | swap a b xs => simp [imports,Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem forestIff {ts ys} (h : Trace ts ys)
    (unique : ((contents ts).map Msg.key).Nodup) (c : Place)
    (law : ∀ m ∈ contents ts, legal c m) (extra : Nat) :
    walk c ys (imports (contents ts) + extra) = true ↔
      extra = 0 ∧ (contents ts).all (right c) = true := by
  have p := complete h
  rw [← importsPerm p,walkIff c ys (fun m hm => law m (p.mem_iff.mp hm))
       (strict h unique) extra,p.all_eq]

#print axioms complete
#print axioms ordered
#print axioms strict
#print axioms importsPerm
#print axioms forestIff


def stamp : Tree → Nat
 | .leaf m => m.key.time
 | .fork t _ _ => t

def tie : Tree → Nat
 | .leaf m => m.key.hash + 1
 | .fork _ _ _ => 0

def leRoot (x y : Tree) := stamp x < stamp y || (stamp x == stamp y && tie x ≤ tie y)

def Sorted (ts : List Tree) := ts.Pairwise (fun x y => leRoot x y = true)

theorem sortOk (ts : List Tree) : Sorted (ts.mergeSort leRoot) := by
  apply List.pairwise_mergeSort
  · intro a b c; simp [leRoot]; omega
  · intro a b; simp [leRoot]; omega

def Good : Tree → Prop
  | .leaf _ => True
  | .fork t l r => t ≤ stamp l ∧ t ≤ stamp r ∧ Good l ∧ Good r

theorem lower (t : Tree) (law : Good t) (m : Msg) (mem : m ∈ t.items) :
    stamp t ≤ m.key.time := by
  induction t with
  | leaf y => simp [Tree.items] at mem; subst m; exact Nat.le_refl _
  | fork t l r il ir =>
    simp [Tree.items] at mem
    obtain ⟨a,b,c,d⟩ := law
    exact mem.elim (fun h => Nat.le_trans a (il c h)) (fun h => Nat.le_trans b (ir d h))

theorem augOK (t : Tree) (law : Good t) : Floor t := by
  cases t with
  | leaf _ => trivial
  | fork k l r => exact lower (.fork k l r) law

def weight : Tree → Nat
  | .leaf _ => 1
  | .fork _ l r => weight l + weight r + 1

def sizeF (ts : List Tree) := (ts.map weight).sum

theorem sortedSize (ts : List Tree) : sizeF (ts.mergeSort leRoot) = sizeF ts := by
  have p := (List.mergeSort_perm ts leRoot).map weight
  unfold sizeF
  generalize (ts.mergeSort leRoot).map weight = a at *
  generalize ts.map weight = b at *
  induction p with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b xs => simp [Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem hasTrace (ts : List Tree) (sorted : Sorted ts)
    (good : ∀ t ∈ ts, Good t) : ∃ ys, Trace ts ys := by
  cases ts with
  | nil => exact ⟨[],.done⟩
  | cons t ts =>
    have first := (List.pairwise_cons.mp sorted).1
    have tail := (List.pairwise_cons.mp sorted).2
    simp only [List.mem_cons,forall_eq_or_imp] at good
    cases t with
    | leaf m =>
      obtain ⟨ys,h⟩ := hasTrace ts tail good.2
      refine ⟨m::ys,.emit ?_ (fun x hx => augOK x (good.2 x hx)) h⟩
      intro x hx
      have l : leRoot (.leaf m) x = true := first x hx
      cases x <;> simp [ahead,leRoot,stamp,tie,Place.upTo] at l ⊢
      · exact l.imp_left of_decide_eq_true
      · exact of_decide_eq_true l
    | fork k l r =>
      have p := List.mergeSort_perm (l::r::ts) leRoot
      obtain ⟨ys,h⟩ := hasTrace _ (sortOk (l::r::ts)) (by
        intro x hx
        have mem := p.mem_iff.mp hx
        rcases List.mem_cons.mp mem with rfl|h
        · exact good.1.2.2.1
        rcases List.mem_cons.mp h with rfl|h
        · exact good.1.2.2.2
        exact good.2 x h)
      exact ⟨ys,.expand p h⟩
termination_by sizeF ts
decreasing_by
  all_goals subst_vars; try rw [sortedSize]
  all_goals simp [sizeF,weight] <;> omega

theorem allRoots (ts : List Tree) (good : ∀ t ∈ ts, Good t)
    (uniq : ((contents ts).map Msg.key).Nodup) (c : Place)
    (law : ∀ m ∈ contents ts, legal c m) (extra : Nat) :
    ∃ ys, Trace (ts.mergeSort leRoot) ys ∧ ys.Perm (contents ts) ∧ ys.Pairwise earlier ∧
      (walk c ys (imports (contents ts) + extra) = true ↔
       extra = 0 ∧ (contents ts).all (right c) = true) := by
  have p := List.mergeSort_perm ts leRoot
  obtain ⟨ys,h⟩ := hasTrace _ (sortOk ts) (fun t ht => good t (p.mem_iff.mp ht))
  have q : ys.Perm (contents ts) := (complete h).trans (p.map Tree.items).flatten
  have u := ((p.map Tree.items).flatten.map Msg.key).nodup_iff.mpr uniq
  have o := strict h u
  refine ⟨ys,h,q,o,?_⟩
  rw [← importsPerm q,walkIff c ys (fun m hm => law m (q.mem_iff.mp hm)) o extra,q.all_eq]

#print axioms sortOk
#print axioms lower
#print axioms augOK
#print axioms sortedSize
#print axioms hasTrace
#print axioms allRoots

-- The zero sentinel, an exact hit, surplus and underflow, and a same-time tie.
#guard walk ⟨0, 0⟩ [] 0
#guard walk ⟨1, 2⟩ [⟨⟨1, 2⟩, false, true, true⟩] 1
#guard !(walk ⟨1, 2⟩ [⟨⟨1, 2⟩, false, true, true⟩] 2)
#guard !(walk ⟨1, 2⟩ [⟨⟨1, 2⟩, false, true, true⟩] 0)
#guard walk ⟨1, 2⟩ [⟨⟨1, 3⟩, false, false, false⟩] 0
#guard !(walk ⟨1, 2⟩ [⟨⟨1, 1⟩, false, false, false⟩] 0)

end NeighborQueue
