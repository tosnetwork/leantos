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


def requested (xs : List Msg) := (xs.filter Msg.got).map (fun m => m.key.hash)

theorem sizeRequested (xs : List Msg) : (requested xs).length = imports xs := by
  induction xs with
  | nil => rfl
  | cons m xs ih =>
    unfold requested at *
    cases h : m.got <;> simp [h,imports] at * <;> omega

theorem injectiveKeys (xs : List Msg) (ord : xs.Pairwise earlier)
    (timeOf : Nat → Nat)
    (bound : ∀ m ∈ xs, m.got = true → m.key.time = timeOf m.key.hash) :
    (requested xs).Nodup := by
  unfold requested
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply (ord.filter Msg.got).imp_of_mem
  intro a b ha hb ab eq
  obtain ⟨ma,ga⟩ := List.mem_filter.mp ha
  obtain ⟨mb,gb⟩ := List.mem_filter.mp hb
  apply ab
  exact Or.inr ⟨by rw [bound a ma ga,bound b mb gb,eq], by omega⟩

theorem partitionImports (want actual : List Nat) (uniq : want.Nodup)
    (present : ∀ k ∈ want, k ∈ actual) :
    ∃ rest, actual.Perm (want ++ rest) := by
  induction want generalizing actual with
  | nil => exact ⟨actual,List.Perm.refl _⟩
  | cons k ks ih =>
    rw [List.nodup_cons] at uniq
    have mem := present k (by simp)
    obtain ⟨rest,p⟩ := ih (actual.erase k) uniq.2 (by
      intro j hj
      have ne : j ≠ k := by intro eq; subst j; exact uniq.1 hj
      exact (List.mem_erase_of_ne ne).mpr (present j (by simp [hj])))
    exact ⟨rest,(List.perm_cons_erase mem).trans (p.cons k)⟩

theorem countedWalk (c : Place) (xs : List Msg) (actual : List Nat)
    (law : ∀ m ∈ xs, legal c m) (ord : xs.Pairwise earlier)
    (timeOf : Nat → Nat)
    (bound : ∀ m ∈ xs, m.got = true → m.key.time = timeOf m.key.hash)
    (present : ∀ k ∈ requested xs, k ∈ actual) :
    walk c xs actual.length = true ↔
      actual.Perm (requested xs) ∧ xs.all (right c) = true := by
  obtain ⟨rest,p⟩ := partitionImports _ _ (injectiveKeys xs ord timeOf bound) present
  have size := p.length_eq
  rw [List.length_append,sizeRequested] at size
  rw [size,walkIff c xs law ord rest.length]
  constructor
  · rintro ⟨empty,ok⟩
    have e := List.length_eq_zero_iff.mp empty
    exact ⟨by simpa [e] using p,ok⟩
  · rintro ⟨same,ok⟩
    have eq := same.length_eq
    rw [sizeRequested] at eq
    exact ⟨by omega,ok⟩

#print axioms sizeRequested
#print axioms injectiveKeys
#print axioms partitionImports
#print axioms countedWalk

structure Entry where
  key : Nat
  envelope : Nat
  counted : Bool

def countedKeys (records : List Entry) :=
  (records.filter Entry.counted).map Entry.key

theorem lookupWalk (c : Place) (xs : List Msg) (records : List Entry)
    (law : ∀ m ∈ xs, legal c m) (ord : xs.Pairwise earlier)
    (env : Msg → Nat) (time : Nat → Nat) (lookup : Nat → Entry)
    (same : ∀ m ∈ xs, m.got = true → m.key.time = time (env m))
    (found : ∀ m ∈ xs, m.got = true →
      let e := lookup m.key.hash
      e ∈ records ∧ e.key = m.key.hash ∧ e.counted = true ∧ e.envelope = env m) :
    walk c xs (countedKeys records).length = true ↔
      (countedKeys records).Perm (requested xs) ∧ xs.all (right c) = true := by
  apply countedWalk c xs _ law ord (fun k => time (lookup k).envelope)
  · intro m hm got
    rw [same m hm got,(found m hm got).2.2.2]
  · intro k hk
    obtain ⟨m,h,rfl⟩ := List.mem_map.mp hk
    obtain ⟨mem,g⟩ := List.mem_filter.mp h
    obtain ⟨present,key,yes,_⟩ := found m mem g
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨present,yes⟩,key⟩

#print axioms lookupWalk

def fresh (m : Msg) := m.now && !m.old
def due (xs : List Msg) := (xs.filter fresh).map (fun m => m.key.hash)

def Paid (c : Place) (xs : List Msg) (k : Nat) : Prop :=
  k = (due xs).length ∧ ∀ m ∈ xs, reached c m = true → m.now = true ∧ checked c m = true

theorem noneDue (c : Place) (xs : List Msg) (law : ∀ m ∈ xs, legal c m)
    (far : ∀ m ∈ xs, reached c m = false) : Paid c xs 0 := by
  constructor
  · unfold due
    induction xs with
    | nil => rfl
    | cons m ms ih =>
      simp only [List.mem_cons,forall_eq_or_imp] at law far
      have h := law.1
      simp [legal,far.1] at h
      have n : fresh m = false := by
        unfold fresh
        rw [Bool.eq_iff_iff.mpr ⟨h.2,h.1⟩]
        simp
      simpa [n] using ih law.2 far.2
  · intro m hm; simp [far m hm]

theorem scanPaid (c : Place) (xs : List Msg) (law : ∀ m ∈ xs, legal c m)
    (ord : xs.Pairwise earlier) (k : Nat) (accept : scan c xs k = true) : Paid c xs k := by
  induction xs generalizing k with
  | nil => simp [scan] at accept; simp [Paid,due,accept]
  | cons m ms ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at law
    rw [List.pairwise_cons] at ord
    rw [scan] at accept
    simp only at accept
    split at accept
    · contradiction
    next ok =>
      simp at ok
      have take := (countEq c m ((status c m law.1) ▸ ok)).2
      split at accept
      · contradiction
      next enough =>
        let rest := if fresh m then k-1 else k
        change (if rest == 0 && m.key == c then true else if !m.now then rest == 0 else scan c ms rest) = true at accept
        have tail : Paid c ms rest := by
          split at accept
          · rename_i hit
            simp only [Bool.and_eq_true,beq_iff_eq] at hit
            have z : rest = 0 := hit.1
            rw [z]
            exact noneDue c ms law.2 (fun y hy => later c m y (ord.1 y hy) (Or.inl hit.2))
          · split at accept
            · rename_i done
              have z : rest = 0 := beq_iff_eq.mp accept
              rw [z]
              exact noneDue c ms law.2 (fun y hy =>
                later c m y (ord.1 y hy) (Or.inr (take (by simpa using done))))
            · exact ih law.2 ord.2 rest accept
        constructor
        · have e := tail.1
          change ¬(fresh m && k == 0) = true at enough
          unfold due at e ⊢
          cases h : fresh m <;> simp [rest,h] at e enough ⊢ <;> omega
        · simp only [List.mem_cons,forall_eq_or_imp]
          refine ⟨fun r => ⟨?_,ok⟩,tail.2⟩
          cases h : m.now
          · rw [take h] at r; contradiction
          · rfl

theorem walkPaid (c : Place) (xs : List Msg) (law : ∀ m ∈ xs, legal c m)
    (ord : xs.Pairwise earlier) (k : Nat) (accept : walk c xs k = true) : Paid c xs k := by
  unfold walk at accept
  split at accept
  · rename_i init
    simp at init
    rw [init.1]
    exact noneDue c xs law (fun m _ => by simp [reached,init.2])
  · exact scanPaid c xs law ord k accept

theorem paidFresh (c : Place) (xs : List Msg) (law : ∀ m ∈ xs, legal c m)
    (k : Nat) (paid : Paid c xs k) (m : Msg) (hm : m ∈ xs) (f : fresh m = true) :
    reached c m = true ∧ checked c m = true ∧ m.got = true := by
  simp [fresh] at f
  have r := ((law m hm).2 f.1).resolve_left (by simp [f.2])
  have ok := (paid.2 m hm r).2
  exact ⟨r,ok,by simpa [checked,f.1,f.2,r] using ok⟩

theorem exactPaid (c : Place) (xs : List Msg) (actual : List Nat)
    (law : ∀ m ∈ xs, legal c m) (ord : xs.Pairwise earlier)
    (accepted : walk c xs actual.length = true)
    (timeOf : Nat → Nat)
    (localMatch : ∀ m ∈ xs, reached c m = true → checked c m = true → m.got = true →
       m.key.hash ∈ actual ∧ m.key.time = timeOf m.key.hash) :
    actual.Perm (due xs) := by
  have paid := walkPaid c xs law ord actual.length accepted
  have found : ∀ m ∈ xs.filter fresh,
      m.key.hash ∈ actual ∧ m.key.time = timeOf m.key.hash := by
    intro m h
    obtain ⟨hm,f⟩ := List.mem_filter.mp h
    obtain ⟨r,ok,g⟩ := paidFresh c xs law _ paid m hm f
    exact localMatch m hm r ok g
  have unique : (due xs).Nodup := by
    unfold due
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (ord.filter fresh).imp_of_mem
    intro a b ha hb ab eq
    apply ab
    exact Or.inr ⟨by rw [(found a ha).2,(found b hb).2,eq],by omega⟩
  have subset : ∀ j ∈ due xs, j ∈ actual := by
    intro j hj
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hj
    exact (found m hm).1
  obtain ⟨rest,p⟩ := partitionImports _ _ unique subset
  have size := p.length_eq
  rw [List.length_append,paid.1] at size
  have empty : rest = [] := List.length_eq_zero_iff.mp (by omega)
  simpa [empty] using p

#print axioms noneDue
#print axioms scanPaid
#print axioms walkPaid
#print axioms paidFresh
#print axioms exactPaid

def examined (c : Place) : List Msg → Nat → List Msg
  | [], _ => []
  | m::ms, k =>
    m :: (if !checked c m then [] else
      if fresh m && k == 0 then [] else
      let rest := if fresh m then k-1 else k
      if rest == 0 && m.key == c then []
      else if !m.now then []
      else examined c ms rest)

def visits (c : Place) (xs : List Msg) (k : Nat) :=
  if k == 0 && c.time == 0 then [] else examined c xs k

theorem scanSeen (c : Place) (xs : List Msg)
    (ord : xs.Pairwise earlier) (k : Nat) (accept : scan c xs k = true)
    (y : Msg) (mem : y ∈ xs) (hit : reached c y = true) : y ∈ examined c xs k := by
  induction xs generalizing k with
  | nil => contradiction
  | cons m ms ih =>
    rw [examined,List.mem_cons]
    rcases List.mem_cons.mp mem with same | hy
    · exact Or.inl same
    right
    rw [List.pairwise_cons] at ord
    have no : ¬ (m.key = c ∨ reached c m = false) := by
      intro stop
      rw [later c m y (ord.1 y hy) stop] at hit
      contradiction
    have diff : m.key ≠ c := fun e => no (Or.inl e)
    have r : reached c m = true := by
      cases e : reached c m
      · exact (no (Or.inr e)).elim
      · rfl
    have ok : checked c m = true := by
      cases h : checked c m
      · simp [scan,h] at accept
      · rfl
    have n : m.now = true := by
      cases h : m.now
      · simp [checked,h,r] at ok
      · rfl
    have safe : (fresh m && k == 0) = false := by
      cases h : fresh m && k == 0
      · rfl
      · unfold fresh at h
        simp only [scan,ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,h] at accept
    have d : (m.key == c) = false := by simp [diff]
    unfold fresh at safe ⊢
    simp only [scan,ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,safe,d,Bool.and_false] at accept
    simp only [ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,safe,d,Bool.and_false]
    simp only [n,Bool.not_true,Bool.false_eq_true,↓reduceIte] at accept ⊢
    exact ih ord.2 _ accept hy

theorem visited (c : Place) (xs : List Msg) (ord : xs.Pairwise earlier) (k : Nat)
    (accept : walk c xs k = true) (y : Msg) (mem : y ∈ xs) (hit : reached c y = true) :
    y ∈ visits c xs k := by
  unfold walk at accept
  unfold visits
  split at accept
  · rename_i stop
    simp at stop
    simp [reached,stop.2] at hit
  · rename_i running
    rw [ite_eq_right running]
    exact scanSeen _ _ ord _ accept _ mem hit

#print axioms scanSeen
#print axioms visited

theorem visitedPaid (c : Place) (xs : List Msg) (actual : List Nat)
    (law : ∀ m ∈ xs, legal c m) (ord : xs.Pairwise earlier)
    (accepted : walk c xs actual.length = true)
    (timeOf : Nat → Nat)
    (seenMatch : ∀ m ∈ visits c xs actual.length, checked c m = true → m.got = true →
       m.key.hash ∈ actual ∧ m.key.time = timeOf m.key.hash) :
    actual.Perm (due xs) := by
  apply exactPaid c xs actual law ord accepted timeOf
  intro m mem hit
  exact seenMatch m (visited c xs ord actual.length accepted m mem hit)

#print axioms visitedPaid

-- A partial traversal leaves a frontier. Only the remaining frontier
-- needs to admit a continuation in order to reason about unvisited leaves.
inductive PartialTrace : List Tree → List Msg → List Tree → Prop where
  | stop {ts} : PartialTrace ts [] ts
  | expand {k l r ts next ys rest} (inserted : next.Perm (l::r::ts))
      (tail : PartialTrace next ys rest) : PartialTrace (.fork k l r::ts) ys rest
  | emit {m ts ys rest} (first : ∀ t ∈ ts, ahead m t)
      (aug : ∀ t ∈ ts, Floor t) (tail : PartialTrace ts ys rest) :
      PartialTrace (.leaf m::ts) (m::ys) rest

theorem resume {ts seen rest tail} (p : PartialTrace ts seen rest)
    (h : Trace rest tail) : Trace ts (seen ++ tail) := by
  induction p with
  | stop => exact h
  | expand ins _ ih => exact .expand ins (ih h)
  | emit first aug _ ih => exact .emit first aug (ih h)

-- Reaching the end of the supplied prefix is insufficient for early
-- success. The last message must trigger a real exit with zero balance.
def exits (c : Place) : List Msg → Nat → Bool
  | [], _ => false
  | m::ms, k =>
    if !checked c m || (fresh m && k == 0) then false else
    let rest := if fresh m then k-1 else k
    if (rest == 0 && m.key == c) || !m.now then ms.isEmpty && rest == 0
    else exits c ms rest

theorem exitsSound (c : Place) (seen tail : List Msg) (k : Nat)
    (h : exits c seen k = true) :
    scan c (seen ++ tail) k = true ∧ examined c (seen ++ tail) k = seen := by
  induction seen generalizing k with
  | nil => contradiction
  | cons m ms ih =>
    rw [exits] at h
    split at h
    · contradiction
    rename_i ok
    rw [List.cons_append, scan, examined]
    simp only [fresh] at *
    have step := ih (if (m.now && !m.old) = true then k - 1 else k)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at *
    grind

def early (c : Place) (seen : List Msg) (k : Nat) :=
  if k == 0 && c.time == 0 then seen.isEmpty else exits c seen k

theorem earlySound (c : Place) (seen tail : List Msg) (k : Nat)
    (h : early c seen k = true) :
    walk c (seen ++ tail) k = true ∧ visits c (seen ++ tail) k = seen := by
  unfold early at h
  unfold walk visits
  split at h
  · rename_i init
    simp [init] at h ⊢
    exact h
  · rename_i run
    rw [ite_eq_right run, ite_eq_right run]
    exact exitsSound c seen tail k h

-- Only lookups for messages actually read are needed. No flag on an
-- unvisited message is assumed to have been computed by the validator.
theorem earlyImports {ts seen rest} (p : PartialTrace ts seen rest)
    (sorted : Sorted rest) (good : ∀ t ∈ rest, Good t)
    (unique : ((contents ts).map Msg.key).Nodup) (c : Place)
    (law : ∀ m ∈ contents ts, legal c m) (records : List Entry)
    (accepted : early c seen (countedKeys records).length = true)
    (time : Nat → Nat) (lookup : Nat → Entry)
    (found : ∀ m ∈ seen, checked c m = true → m.got = true →
      let e := lookup m.key.hash
      e ∈ records ∧ e.key = m.key.hash ∧ e.counted = true ∧ m.key.time = time e.envelope) :
    (countedKeys records).Perm (due (contents ts)) := by
  obtain ⟨tail,h⟩ := hasTrace rest sorted good
  have full := resume p h
  have perm := complete full
  obtain ⟨ok,read⟩ := earlySound c seen tail _ accepted
  apply List.Perm.trans _ ((perm.filter fresh).map (fun m => m.key.hash))
  apply visitedPaid c _ _ (fun m hm => law m (perm.mem_iff.mp hm))
    (strict full unique) ok (fun k => time (lookup k).envelope)
  rw [read]
  intro m hm check got
  obtain ⟨mem,key,counted,atTime⟩ := found m hm check got
  exact ⟨List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,counted⟩,key⟩,atTime⟩

#print axioms resume
#print axioms exitsSound
#print axioms earlySound
#print axioms earlyImports

#guard early ⟨0, 0⟩ [] 0
#guard !(early ⟨1, 2⟩ [] 0)
#guard early ⟨1, 2⟩ [⟨⟨1, 2⟩, false, true, true⟩] 1
#guard !(early ⟨1, 2⟩ [⟨⟨1, 1⟩, false, true, true⟩] 1)
#guard early ⟨1, 2⟩ [⟨⟨1, 3⟩, false, false, false⟩] 0
#guard !(early ⟨1, 2⟩ [⟨⟨1, 2⟩, false, true, true⟩, ⟨⟨1, 3⟩, false, false, false⟩] 1)

theorem exitsComplete (c : Place) (xs : List Msg) (k : Nat)
    (accepted : scan c xs k = true) (short : (examined c xs k).length < xs.length) :
    exits c (examined c xs k) k = true := by
  induction xs generalizing k with
  | nil => contradiction
  | cons m ms ih =>
    rw [scan] at accepted
    rw [examined] at short ⊢
    rw [exits]
    have step := ih (if fresh m then k - 1 else k)
    simp only [fresh, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.length_cons] at *
    grind

theorem earlyComplete (c : Place) (xs : List Msg) (k : Nat)
    (accepted : walk c xs k = true) (short : (visits c xs k).length < xs.length) :
    early c (visits c xs k) k = true := by
  unfold visits at short ⊢
  unfold walk at accepted
  unfold early
  split at accepted
  · rename_i init
    simp [init]
  · rename_i run
    simp only [ite_eq_right run] at short ⊢
    exact exitsComplete c xs k accepted short

#print axioms exitsComplete
#print axioms earlyComplete

end NeighborQueue
