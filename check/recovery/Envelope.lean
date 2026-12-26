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

end Recovery.Envelope
