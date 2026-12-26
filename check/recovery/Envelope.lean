/- Single immutable envelope, processed in order. A checkpoint persists the
   exact stage together with all earlier credits. No storage or network axiom. -/
namespace Recovery.Envelope
namespace Flow
structure Edge where
  put : Nat
  take : Nat
  ack : Nat
  drop : Nat
  amount : Nat
  fee : Nat
  order : put ≤ take ∧ take ≤ ack ∧ ack ≤ drop

def physical (e : Edge) (n : Nat) := decide (e.put ≤ n ∧ n < e.drop)
def seen (e : Edge) (n : Nat) := decide (e.take ≤ n)
def marked (e : Edge) (n : Nat) := decide (e.ack ≤ n)
def cost (e : Edge) := e.amount + e.fee
def debit (e : Edge) (n : Nat) := if e.put ≤ n then cost e else 0
def pending (e : Edge) (n : Nat) := if physical e n && !seen e n then cost e else 0
def paid (e : Edge) (n : Nat) := if seen e n then e.amount else 0
def feePaid (e : Edge) (n : Nat) := if seen e n then e.fee else 0
def settle (e : Edge) (a b : Nat) := if a < e.take ∧ e.take ≤ b then cost e else 0

theorem charge (e : Edge) (n : Nat) :
    debit e n = pending e n + paid e n + feePaid e n := by
  have h := e.order
  simp [debit,pending,paid,feePaid,physical,seen,cost]
  repeat' split
  all_goals omega

theorem retained (e : Edge) (n : Nat) (s : e.take ≤ n) (d : n < e.drop) :
    physical e n = true ∧ pending e n = 0 ∧ paid e n + feePaid e n = cost e := by
  have p := Nat.le_trans e.order.1 s
  simp [pending,physical,seen,paid,feePaid,cost,p,s,d]

theorem acknowledged (e : Edge) (n : Nat) (h : marked e n) :
    seen e n ∧ pending e n = 0 := by
  have t := e.order
  simp [marked] at h
  simp [pending,seen,show e.take ≤ n by omega]

theorem noDouble (e : Edge) (a b : Nat) (done : seen e a) : settle e a b = 0 := by
  simp [seen] at done
  simp [settle,Nat.not_lt.mpr done]

theorem compose (e : Edge) (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) :
    settle e a b + settle e b c = settle e a c := by
  unfold settle
  repeat' split
  all_goals omega

theorem cumulative (e : Edge) (a b : Nat) (ab : a ≤ b) :
    paid e a + feePaid e a + settle e a b = paid e b + feePaid e b := by
  simp [paid,feePaid,seen,settle,cost]
  repeat' split
  all_goals omega

theorem batch (es : List Edge) (n : Nat) :
    (es.map (debit · n)).sum =
    (es.map (pending · n)).sum + (es.map (paid · n)).sum + (es.map (feePaid · n)).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,ih,charge e n]
    omega
end Flow
#print axioms Flow.charge
#print axioms Flow.retained
#print axioms Flow.acknowledged
#print axioms Flow.noDouble
#print axioms Flow.compose
#print axioms Flow.cumulative
#print axioms Flow.batch

namespace Dynamic
open Flow

-- rank 0 = absent, 1 = queued, 2 = delivered, 3 = referenced, 4 = removed.
structure Events where
  put : Bool
  take : Bool
  ack : Bool
  drop : Bool
deriving DecidableEq, Repr

def delta (i s t : Nat) := decide (s < i ∧ i ≤ t)
def diff (s t : Nat) : Events := ⟨delta 1 s t,delta 2 s t,delta 3 s t,delta 4 s t⟩
def advance (s : Nat) (x : Events) : Option Nat :=
  let t := if x.drop then 4 else if x.ack then 3 else if x.take then 2 else if x.put then 1 else s
  if s ≤ t ∧ t ≤ 4 ∧ x = diff s t then some t else none

theorem accepted (s t : Nat) (x : Events) :
    advance s x = some t ↔ s ≤ t ∧ t ≤ 4 ∧ x = diff s t := by
  constructor
  · intro h
    unfold advance at h
    simp only at h
    generalize (if x.drop then 4 else if x.ack then 3 else if x.take then 2 else if x.put then 1 else s) = u at h
    split at h
    · cases h; assumption
    · contradiction
  · rintro ⟨h,k,rfl⟩
    have e : (if (diff s t).drop then 4 else if (diff s t).ack then 3 else
        if (diff s t).take then 2 else if (diff s t).put then 1 else s) = t := by
      simp [diff,delta]
      repeat' split
      all_goals omega
    simp [advance,e,h,k]

def rank (e : Edge) (n : Nat) : Nat :=
  if n < e.put then 0 else if n < e.take then 1 else if n < e.ack then 2 else if n < e.drop then 3 else 4

theorem cuts (e : Edge) (n : Nat) :
    rank e n ≤ 4 ∧ (1 ≤ rank e n ↔ e.put ≤ n) ∧ (2 ≤ rank e n ↔ e.take ≤ n) ∧
    (3 ≤ rank e n ↔ e.ack ≤ n) ∧ (4 ≤ rank e n ↔ e.drop ≤ n) := by
  have := e.order
  unfold rank
  repeat' split
  all_goals omega

def arrivals (e : Edge) (n : Nat) : Events :=
  ⟨decide (e.put = n),decide (e.take = n),decide (e.ack = n),decide (e.drop = n)⟩

def prior (e : Edge) (n : Nat) := if n = 0 then 0 else rank e (n-1)

theorem step (e : Edge) (n : Nat) :
    advance (prior e n) (arrivals e n) = some (rank e n) := by
  have hn := cuts e n
  have hp := cuts e (n-1)
  rw [accepted]
  unfold prior
  split <;> simp only [arrivals,diff,delta, Events.mk.injEq,decide_eq_decide] <;> omega

def fold (e : Edge) : Nat → Option Nat
  | 0 => some 0
  | n+1 => (fold e n).bind fun s => advance s (arrivals e n)

theorem reaches (e : Edge) (n : Nat) : fold e (n+1) = some (rank e n) := by
  induction n with
  | zero => exact step e 0
  | succ n ih =>
    rw [fold,ih]
    exact step e (n+1)

theorem projection (e : Edge) (n : Nat) (s : Nat) (h : fold e (n+1) = some s) :
    physical e n = decide (1 ≤ s ∧ s < 4) ∧ seen e n = decide (2 ≤ s) ∧
    marked e n = decide (3 ≤ s) ∧ pending e n = (if s = 1 then cost e else 0) := by
  rw [reaches] at h
  cases h
  have hn := cuts e n
  simp only [pending,physical,seen,marked,decide_eq_decide]
  have h1 : (e.put ≤ n ∧ n < e.drop) ↔ (1 ≤ rank e n ∧ rank e n < 4) := by omega
  refine ⟨h1,by omega,by omega,?_⟩
  simp
  repeat' split
  all_goals omega

theorem immediate (e : Edge) (n : Nat) (_p : e.put = n) (t : e.take = n) :
    advance (prior e n) (arrivals e n) = some (rank e n) ∧ pending e n = 0 ∧
    paid e n + feePaid e n = cost e := by
  exact ⟨step e n,by simp [pending,seen,t],by simp [paid,feePaid,seen,t,cost]⟩

theorem uniqueTake (s t u : Nat) (x y : Events)
    (h : advance s x = some t) (k : advance t y = some u) (hx : x.take = true) :
    y.take = false := by
  obtain ⟨_,_,rfl⟩ := (accepted _ _ _).mp h
  obtain ⟨_,_,rfl⟩ := (accepted _ _ _).mp k
  simp [diff,delta] at hx ⊢
  omega
end Dynamic
#print axioms Dynamic.accepted
#print axioms Dynamic.cuts
#print axioms Dynamic.step
#print axioms Dynamic.reaches
#print axioms Dynamic.projection
#print axioms Dynamic.immediate
#print axioms Dynamic.uniqueTake

namespace Resume
open Recovery.Envelope.Dynamic

def run (s : Nat) : List Events → Option Nat
  | [] => some s
  | x :: xs => (advance s x).bind fun t => run t xs

def takes (xs : List Events) := (xs.map fun x => x.take.toNat).sum
def settled (s : Nat) := (decide (2 ≤ s)).toNat

theorem join (s : Nat) (xs ys : List Events) :
    run s (xs ++ ys) = (run s xs).bind (fun t => run t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,run]
    cases advance s x <;> simp [ih]

theorem checkpoint (s t : Nat) (xs ys : List Events) :
    run s (xs ++ ys) = some t ↔ ∃ u, run s xs = some u ∧ run u ys = some t := by
  rw [join]
  cases run s xs <;> simp

theorem single {s t : Nat} {x : Events} (h : advance s x = some t) :
    s ≤ t ∧ settled s + x.take.toNat = settled t := by
  obtain ⟨le,_,rfl⟩ := (accepted _ _ _).mp h
  refine ⟨le,?_⟩
  simp only [settled,diff,delta,Bool.toNat]
  by_cases ht : 2 ≤ t
  · by_cases hs : 2 ≤ s
    · simp [ht,hs,show ¬ s < 2 by omega]
    · simp [ht,hs,show s < 2 by omega]
  · simp [ht,show ¬ 2 ≤ s by omega]

theorem conservation {s t : Nat} {xs : List Events} (h : run s xs = some t) :
    s ≤ t ∧ settled s + takes xs = settled t := by
  induction xs generalizing s with
  | nil =>
    cases h
    simp [takes]
  | cons x xs ih =>
    rw [run] at h
    cases hx : advance s x with
    | none => simp [hx] at h
    | some u =>
      simp only [hx,Option.bind_some] at h
      obtain ⟨hs,he⟩ := single hx
      obtain ⟨hu,hf⟩ := ih h
      have e : takes (x::xs) = x.take.toNat + takes xs := by simp [takes]
      omega

theorem bound {s t : Nat} {xs : List Events} (h : run s xs = some t) : takes xs ≤ 1 := by
  have := (conservation h).2
  have ht : settled t ≤ 1 := by unfold settled; cases decide (2 ≤ t) <;> decide
  omega

theorem once {xs : List Events} (h : run 0 xs = some 4) : takes xs = 1 := by
  have he := (conservation h).2
  change 0 + takes xs = 1 at he
  omega

theorem irreversible {s t : Nat} {xs : List Events} (hs : 2 ≤ s) (h : run s xs = some t) :
    takes xs = 0 := by
  obtain ⟨hle,he⟩ := conservation h
  have ht := Nat.le_trans hs hle
  simp [settled,hs,ht] at he
  exact he

theorem rejectDuplicate {s u : Nat} {xs : List Events} (h : run s xs = some u) (hs : takes xs = 1)
    (mid tail : List Events) : run u (mid ++ xs ++ tail) = none := by
  cases ha : run u (mid ++ xs ++ tail) with
  | none => rfl
  | some t =>
    have hb := bound (s:=s) (t:=t) (xs:=xs ++ (mid ++ xs ++ tail)) (by rw [join,h];exact ha)
    simp only [takes,List.map_append,List.sum_append] at hb hs
    omega
end Resume
#print axioms Resume.join
#print axioms Resume.checkpoint
#print axioms Resume.single
#print axioms Resume.conservation
#print axioms Resume.bound
#print axioms Resume.once
#print axioms Resume.irreversible
#print axioms Resume.rejectDuplicate
namespace Resume
open Recovery.Envelope.Dynamic
theorem splitAtHeight {xs : List Events} (h : run 0 xs = some 4) (n : Nat) :
    ∃ u, run 0 (xs.take n) = some u ∧ run u (xs.drop n) = some 4 ∧
      takes (xs.take n) = settled u ∧ settled u + takes (xs.drop n) = 1 := by
  obtain ⟨u,pre,post⟩ := (checkpoint 0 4 (xs.take n) (xs.drop n)).mp (by simpa using h)
  have a := (conservation pre).2
  have b := (conservation post).2
  change 0 + takes (xs.take n) = settled u at a
  exact ⟨u,pre,post,by omega,b⟩

theorem restartMoney {xs : List Events} {u : Nat} (n amount fee : Nat)
    (pre : run 0 (xs.take n) = some u) (post : run u (xs.drop n) = some 4) :
    (takes (xs.take n) * amount + takes (xs.drop n) * amount = amount) ∧
    (takes (xs.take n) * fee + takes (xs.drop n) * fee = fee) := by
  have h := once (xs:=xs.take n ++ xs.drop n) (by rw [join,pre];exact post)
  have h' : takes (xs.take n) + takes (xs.drop n) = 1 := by
    simp only [takes,List.map_append,List.sum_append] at h ⊢
    exact h
  rw [← Nat.add_mul,← Nat.add_mul,h',Nat.one_mul,Nat.one_mul]
  exact ⟨rfl,rfl⟩

theorem exampleTrace : run 0 [diff 0 1,diff 1 1,diff 1 2,diff 2 4] = some 4 ∧
    run 2 [diff 2 2,diff 1 2,diff 2 4] = none := by decide
end Resume
#print axioms Resume.splitAtHeight
#print axioms Resume.restartMoney
#print axioms Resume.exampleTrace


namespace Resume
open Recovery.Envelope.Dynamic Flow
-- State already covers heights strictly below next. Overlap is allowed
-- only after the caller supplies the identical canonical observation.
def consume (expected : Nat → Events) (next s i : Nat) (x : Events) : Option (Nat × Nat) :=
  if x ≠ expected i then none else
  if i < next then some (next,s) else
  if i = next then (advance s x).map fun t => (next+1,t) else none

theorem advanceAt (e : Edge) (n i : Nat) (h : i ≤ n) :
    consume (arrivals e) n (prior e n) i (arrivals e i) =
      some (max n (i+1),prior e (max n (i+1))) := by
  by_cases b : i < n
  · simp [consume,b,Nat.max_eq_left (show i+1 ≤ n by omega)]
  · have eq : i = n := by omega
    subst i
    simp [consume,step,Nat.max_eq_right (show n ≤ n+1 by omega)]
    simp [prior]

def replay (e : Edge) (start : Nat) (s : Nat × Nat) : Nat → Option (Nat × Nat)
 | 0 => some s
 | k+1 => (replay e start s k).bind fun z =>
      consume (arrivals e) z.1 z.2 (start+k) (arrivals e (start+k))

theorem suffix (e : Edge) (n start len : Nat) (h : start ≤ n) :
    replay e start (n,prior e n) len =
      some (max n (start+len),prior e (max n (start+len))) := by
  induction len with
  | zero => simp [replay,Nat.max_eq_left h]
  | succ k ih =>
    rw [replay,ih]
    simp only [Option.bind]
    rw [advanceAt e _ _ (by omega)]
    have bound : max (max n (start+k)) (start+k+1) = max n (start+k+1) := by omega
    rw [bound]
    rfl

theorem mismatch (f : Nat → Events) (n s i : Nat) (x : Events) (h : x ≠ f i) :
    consume f n s i x = none := by simp [consume,h]
theorem hole (f : Nat → Events) (n s i : Nat) (x : Events) (h : n < i) :
    consume f n s i x = none := by simp [consume,show ¬ i < n by omega,show i ≠ n by omega]
end Resume
#print axioms Resume.advanceAt
#print axioms Resume.suffix
#print axioms Resume.mismatch
#print axioms Resume.hole

namespace Cut
-- top h is the shard height required by master block h, with genesis covered.
-- All blocks up to the two local cursors are assumed available on one fork.
def cut (top : Nat → Nat) (wc : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let c := cut top wc n
    if c = n ∧ top (n+1) ≤ wc then n+1 else c

def Complete (top : Nat → Nat) (wc mc h : Nat) :=
  h ≤ mc ∧ ∀ j, j ≤ h → top j ≤ wc

variable {top : Nat → Nat} {wc mc h : Nat}

theorem below (top : Nat → Nat) (wc mc : Nat) : cut top wc mc ≤ mc := by
  induction mc with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [cut];simp only;split <;> omega

theorem exactCut (gen : top 0 = 0) : h ≤ cut top wc mc ↔ Complete top wc mc h := by
  induction mc generalizing h with
  | zero =>
    unfold Complete
    rw [cut]
    exact ⟨fun le => ⟨le,fun j hj => by rw [show j = 0 by omega,gen];omega⟩,And.left⟩
  | succ n ih =>
    have bound := below top wc n
    rw [cut]
    simp only
    split
    · rename_i ok
      have prev := (ih (h:=n)).mp (by omega)
      refine ⟨fun le => ⟨le,fun j hj => ?_⟩,And.left⟩
      by_cases e : j = n+1
      · rw [e];exact ok.2
      exact prev.2 j (by omega)
    · rename_i stop
      rw [ih]
      constructor
      · exact fun a => ⟨Nat.le.step a.1,a.2⟩
      · intro a
        by_cases e : h ≤ n
        · exact ⟨e,a.2⟩
        have full := (ih (h:=n)).mpr ⟨Nat.le_refl _,fun j hj => a.2 j (by omega)⟩
        exact False.elim (stop ⟨by omega,a.2 _ (by omega)⟩)

theorem complete (gen : top 0 = 0) (wc mc : Nat) :
    Complete top wc mc (cut top wc mc) := (exactCut gen).mp (Nat.le_refl _)

theorem monotone (gen : top 0 = 0) {wc' mc' : Nat} (w : wc ≤ wc') (m : mc ≤ mc') :
    cut top wc mc ≤ cut top wc' mc' := by
  have a := complete gen wc mc
  exact (exactCut gen).mpr ⟨Nat.le_trans a.1 m,fun j hj => Nat.le_trans (a.2 j hj) w⟩

theorem blocked (gen : top 0 = 0) (incomplete : cut top wc mc < mc) :
    wc < top (cut top wc mc + 1) := by
  have a := complete gen wc mc
  apply Nat.lt_of_not_ge
  intro le
  have h : cut top wc mc + 1 ≤ cut top wc mc := by
    apply (exactCut gen).mpr
    refine ⟨incomplete,fun j hj => ?_⟩
    by_cases e : j = cut top wc mc + 1
    · rw [e];exact le
    exact a.2 j (by omega)
  omega

theorem resumeFrom (gen : top 0 = 0) (e : Flow.Edge) {wc' mc' start : Nat}
    (w : wc ≤ wc') (m : mc ≤ mc') (overlap : start ≤ cut top wc mc + 1) :
    Resume.replay e start (cut top wc mc + 1,Dynamic.prior e (cut top wc mc + 1))
      (cut top wc' mc' + 1 - start) =
    some (cut top wc' mc' + 1, Dynamic.rank e (cut top wc' mc')) := by
  have le := monotone gen w m
  rw [Resume.suffix _ _ _ _ overlap]
  have eq : max (cut top wc mc + 1) (start + (cut top wc' mc' + 1 - start)) =
      cut top wc' mc' + 1 := by omega
  rw [eq]
  rfl

theorem hole : cut (fun i => if i = 1 then 9 else 0) 8 2 = 0 := by decide

theorem account (gen : top 0 = 0) (e : Flow.Edge) {wc' mc' : Nat}
    (w : wc ≤ wc') (m : mc ≤ mc') :
    let a := cut top wc mc
    let b := cut top wc' mc'
    Flow.paid e a + Flow.feePaid e a + Flow.settle e a b =
      Flow.paid e b + Flow.feePaid e b ∧
    (Flow.seen e a → Flow.settle e a b = 0) := by
  exact ⟨Flow.cumulative e _ _ (monotone gen w m),Flow.noDouble e _ _⟩
theorem cursorExample :
    let deps := fun i : Nat => if i < 17 then 0 else if i = 17 then 36 else if i = 18 then 42 else 45
    cut deps 41 19 = 17 ∧ cut deps 42 19 = 18 := by decide

theorem overlapExample :
    let e : Flow.Edge := ⟨1,2,3,4,100,5,by decide⟩
    let f := Dynamic.arrivals e
    Resume.consume f 3 2 2 (f 2) = some (3,2) ∧
    Resume.consume f 3 2 2 (f 1) = none ∧
    Resume.consume f 3 2 4 (f 4) = none ∧
    Resume.replay e 2 (3,2) 3 = some (5,4) := by decide

end Cut
#print axioms Cut.cursorExample
#print axioms Cut.overlapExample
#print axioms Cut.below
#print axioms Cut.exactCut
#print axioms Cut.complete
#print axioms Cut.monotone
#print axioms Cut.blocked
#print axioms Cut.resumeFrom
#print axioms Cut.hole
#print axioms Cut.account

-- Each chain has its own cursor. Input order is supplied by the caller.
namespace Ledger
structure Tx where
  master : Bool
  height : Nat
  id : String
  fee : Nat
deriving DecidableEq

def view (m w : Nat) (xs : List Tx) :=
  xs.filter (fun t => decide (t.height ≤ if t.master then m else w))

def outside (m w : Nat) (xs : List Tx) :=
  xs.filter (fun t => decide ((if t.master then m else w) < t.height))

def value (price : Tx → Nat) (xs : List Tx) := (xs.map price).sum

theorem partition (m w : Nat) (xs : List Tx) (p : Tx → Nat) :
    value p (view m w xs) + value p (outside m w xs) = value p xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    unfold view outside value at *
    by_cases h : t.height ≤ if t.master then m else w
    · simp [h,Nat.not_lt.mpr h]
      omega
    · simp [h,Nat.lt_of_not_ge h]
      omega

theorem disjoint (m w : Nat) (xs : List Tx) (t : Tx) (hit : t ∈ view m w xs) :
    t ∉ outside m w xs := by
  simp [view] at hit
  simp [outside,Nat.not_lt.mpr hit.2]

theorem nested {m n w z : Nat} (hm : m ≤ n) (hw : w ≤ z) (xs : List Tx) :
    view m w (view n z xs) = view m w xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    have le : (if t.master then m else w) ≤ (if t.master then n else z) := by split <;> assumption
    unfold view at *
    by_cases h : t.height ≤ if t.master then n else z
    · by_cases b : t.height ≤ if t.master then m else w <;> simp [h,b,ih]
    · simp [h,show ¬ t.height ≤ (if t.master then m else w) by omega,ih]

def aligned (top : Nat → Nat) (wc mc : Nat) (xs : List Tx) :=
  let h := Cut.cut top wc mc
  view h (top h) xs

theorem split (top : Nat → Nat) (gen : top 0 = 0) (wc mc : Nat)
    (xs : List Tx) (p : Tx → Nat) :
    let h := Cut.cut top wc mc
    value p (aligned top wc mc xs) +
      value p (outside h (top h) (view mc wc xs)) = value p (view mc wc xs) := by
  have a := Cut.complete gen wc mc
  have k := partition (Cut.cut top wc mc) (top (Cut.cut top wc mc)) (view mc wc xs) p
  rw [nested a.1 (a.2 _ (Nat.le_refl _))] at k
  exact k

theorem progress (top : Nat → Nat) (gen : top 0 = 0)
    (ordered : ∀ i j, i ≤ j → top i ≤ top j)
    {w z m n : Nat} (hw : w ≤ z) (hm : m ≤ n) (xs : List Tx) :
    aligned top w m (aligned top z n xs) = aligned top w m xs := by
  have le := Cut.monotone gen hw hm
  exact nested le (ordered _ _ le) xs
end Ledger
#print axioms Ledger.partition
#print axioms Ledger.disjoint
#print axioms Ledger.nested
#print axioms Ledger.split
#print axioms Ledger.progress

namespace Ledger

theorem exactPrefix (top : Nat → Nat) (gen : top 0 = 0) (w m : Nat) (xs : List Tx) :
    aligned top w m (view m w xs) = aligned top w m xs := by
  have c := Cut.complete gen w m
  exact nested c.1 (c.2 _ (Nat.le_refl _)) xs

theorem forward (top : Nat → Nat) (gen : top 0 = 0)
    (ordered : ∀ i j, i ≤ j → top i ≤ top j)
    {w z m n : Nat} (hw : w ≤ z) (hm : m ≤ n) (xs : List Tx) (p : Tx → Nat) :
    let h := Cut.cut top w m
    value p (aligned top w m xs) +
      value p (outside h (top h) (aligned top z n xs)) = value p (aligned top z n xs) := by
  have a := partition (Cut.cut top w m) (top (Cut.cut top w m)) (aligned top z n xs) p
  have b := progress top gen ordered hw hm xs
  unfold aligned at *
  rw [b] at a
  exact a

theorem stableIds (xs : List Tx) (uniq : (xs.map Tx.id).Nodup) (m w : Nat) :
    ((view m w xs).map Tx.id).Nodup ∧ ((outside m w xs).map Tx.id).Nodup := by
  exact ⟨uniq.sublist ((List.filter_sublist).map _),uniq.sublist ((List.filter_sublist).map _)⟩

theorem separateIds (xs : List Tx) (uniq : (xs.map Tx.id).Nodup) (m w : Nat)
    (k : String) (first : k ∈ (view m w xs).map Tx.id) :
    k ∉ (outside m w xs).map Tx.id := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp first
  intro second
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp second
  have inj : ∀ x ∈ xs, ∀ y ∈ xs, Tx.id x = Tx.id y → x = y := by
    clear ha hb first second eq
    induction xs with
    | nil => simp
    | cons t ts ih =>
      rw [List.map_cons,List.nodup_cons] at uniq
      intro x hx y hy same
      rcases List.mem_cons.mp hx with rfl|h
      · rcases List.mem_cons.mp hy with rfl|k
        · rfl
        · exact False.elim (uniq.1 (List.mem_map.mpr ⟨y,k,same.symm⟩))
      · rcases List.mem_cons.mp hy with rfl|k
        · exact False.elim (uniq.1 (List.mem_map.mpr ⟨x,h,same⟩))
        · exact ih uniq.2 x h y k same
  have same : b = a := inj b (List.mem_filter.mp hb).1 a (List.mem_filter.mp ha).1 eq
  exact disjoint m w xs a ha (same ▸ hb)
end Ledger
#print axioms Ledger.exactPrefix
#print axioms Ledger.forward
#print axioms Ledger.stableIds
#print axioms Ledger.separateIds

namespace Ledger
theorem duplicateWitness :
    let xs : List Tx := [⟨true,1,"x",3⟩,⟨false,2,"x",4⟩]
    ¬ (xs.map Tx.id).Nodup ∧ "x" ∈ (view 1 1 xs).map Tx.id ∧
    "x" ∈ (outside 1 1 xs).map Tx.id := by decide
end Ledger
#print axioms Ledger.duplicateWitness

namespace Ledger

-- A true bit consumes one covered row, a false bit consumes an outside row.
-- Reject both excess and missing rows.
def weave : List Bool → List Tx → List Tx → Option (List Tx)
  | [], [], [] => some []
  | true :: bs, x :: xs, ys => (weave bs xs ys).map (x :: ·)
  | false :: bs, xs, y :: ys => (weave bs xs ys).map (y :: ·)
  | _, _, _ => none

def mask (m w : Nat) (xs : List Tx) :=
  xs.map (fun t => decide (t.height ≤ if t.master then m else w))

theorem reconstruct (m w : Nat) (xs : List Tx) :
    weave (mask m w xs) (view m w xs) (outside m w xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    unfold mask view outside at *
    by_cases h : t.height ≤ if t.master then m else w
    · simp [h,Nat.not_lt.mpr h,weave,ih]
    · simp [h,Nat.lt_of_not_ge h,weave,ih]

theorem restore (top : Nat → Nat) (gen : top 0 = 0) (w m : Nat) (xs : List Tx) :
    let h := Cut.cut top w m
    let raw := view m w xs
    weave (mask h (top h) raw) (aligned top w m xs) (outside h (top h) raw) = some raw := by
  have h := reconstruct (Cut.cut top w m) (top (Cut.cut top w m)) (view m w xs)
  have eq := exactPrefix top gen w m xs
  unfold aligned at eq
  rw [eq] at h
  exact h

theorem orderWitness :
    let a : Tx := ⟨true,2,"later",7⟩
    let b : Tx := ⟨false,1,"covered",3⟩
    let xs := [a,b]
    view 1 1 xs ++ outside 1 1 xs ≠ xs ∧
    weave (mask 1 1 xs) [b] [a] = some xs ∧
    weave (mask 1 1 xs) [] [a] = none ∧
    weave (mask 1 1 xs) [b,b] [a] = none := by decide
end Ledger
#print axioms Ledger.reconstruct
#print axioms Ledger.restore
#print axioms Ledger.orderWitness
end Recovery.Envelope
