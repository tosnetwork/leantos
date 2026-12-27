-- Appended after the checked pool decisions by decision_map.py.
open Payments
open DecisionMap (common_allowed common_delta common_fresh common_leaves common_movePayment
  common_reserve common_spend eligible poolApply poolPayment)
namespace Pay
abbrev Account := Nat × Nat × Nat × Nat
def view (s : Pool.State) : Account := (s.debt,s.leaves,s.index,s.held)
def clean (s : Book) := ∀ k, s.phase k = 0 → 2*k ∉ s.pool.spent ∧ 2*k+1 ∉ s.pool.spent
def input (e : Notice) : Pool.Event :=
  ⟨e.op,e.amount,e.fee,e.backing,true,2*e.key,2*e.key+1⟩
def atPhase (s : Book) (e : Notice) := {s.pool with stage := s.phase e.key}
theorem splitPost (s : Book) (e : Notice) :
    post s e =
    match edge (s.phase e.key) e.op with
    | none => (false,s)
    | some q =>
      let r := Pool.step (atPhase s e) (input e)
      if r.1 then
        (true, ⟨r.2,fun k => if k = e.key then q else s.phase k⟩)
      else (false,s) := by rfl

theorem edgeBound (p op q : Nat) (h : edge p op = some q) :
    p ≤ 2 ∧ 1 ≤ op ∧ op ≤ 6 ∧ 0 < q ∧ q < 5 ∧
      ((op = 2 ∨ op = 3) → p = 0) := by
  unfold edge at h
  split at h <;> simp_all <;> omega

theorem newSpent (s : Pool.State) (e : Pool.Event) (k : Nat)
    (h : k ∈ (Pool.step s e).2.spent) :
    k ∈ s.spent ∨ k = e.a ∨ k = e.b := by
  unfold Pool.step at h
  split at h
  · exact Or.inl h
  · split at h
    · simp only at h
      split at h <;> simp_all <;> grind
    · exact Or.inl h

theorem keepClean (s : Book) (e : Notice) (g : clean s) :
    clean (post s e).2 := by
  rw [splitPost]
  split
  · exact g
  · rename_i q h
    have hq := edgeBound _ _ _ h
    dsimp only
    split
    · intro k hk
      simp only at hk
      have ne : k ≠ e.key := by intro eq; rw [ite_eq_left eq] at hk;omega
      rw [ite_eq_right ne] at hk
      have old := g _ hk
      constructor <;> intro bad <;>
        have r := newSpent (atPhase s e) (input e) _ bad <;>
        simp only [input,atPhase] at r <;> rcases r with a|a|a <;> first | omega | grind
    · exact g

def calculate (a : Account) (e : Notice) (p : Nat) : Nat × Account :=
  let dest := common_movePayment p e.op
  let phase := if p < 3 then p else 0
  let ok := common_allowed e.op a.1 a.2.1 a.2.2.1 a.2.2.2 phase e.amount e.fee e.backing
    (decide (dest ≠ 5))
  (ok,if ok = 1 then
     (common_delta e.op a.1 e.amount e.fee,
      a.2.1 + common_leaves e.op e.amount e.fee,
      a.2.2.1 + common_spend e.op,common_reserve e.op a.2.2.2)
    else a)

theorem eligibleEq (s : Book) (e : Notice) (g : clean s) (q : Nat)
    (h : edge (s.phase e.key) e.op = some q) :
    eligible (atPhase s e) (input e) = true := by
  simp only [eligible,input,atPhase,Bool.true_and,Bool.or_eq_true,Bool.not_eq_true',
    Pool.spends]
  by_cases spend : e.op = 2 ∨ e.op = 3
  · have fresh := g _ ((edgeBound _ _ _ h).2.2.2.2.2 spend)
    simp [common_fresh,fresh]
  · exact Or.inl (by simp [spend])

def project (x : Nat × Nat × Nat × Nat × Nat × Nat) : Nat × Account :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1)

theorem calcEq (s : Book) (e : Notice) (g : clean s) :
    calculate (view s.pool) e (s.phase e.key) =
      ((post s e).1.toNat,view (post s e).2.pool) := by
  rw [splitPost]
  unfold calculate
  rw [poolPayment]
  cases h : edge (s.phase e.key) e.op with
  | none => simp [common_allowed,Bool.toNat]
  | some q =>
    obtain ⟨hp,lo,hi,_,top,_⟩ := edgeBound _ _ _ h
    have a := poolApply (atPhase s e) (input e) hp lo hi
    dsimp only at a
    rw [eligibleEq s e g q h] at a
    simp only [Option.getD_some,ite_eq_left (show s.phase e.key < 3 by omega),
      decide_eq_true (show q ≠ 5 by omega)]
    have b := congrArg Prod.fst a
    dsimp only at b
    cases yes : (Pool.step (atPhase s e) (input e)).1 with
    | false =>
      rw [yes] at b
      rw [yes,Pool.atomic _ _ yes] at a
      rw [b] at a
      simp only [Bool.toNat_false] at b
      simp only [view,atPhase,input] at b ⊢
      simp [b]
    | true =>
      rw [yes] at b
      rw [yes] at a
      rw [b] at a
      simp only [Bool.toNat_true,ite_true] at a b
      simp only [view,atPhase,input] at b ⊢
      simp only [b,ite_true, Bool.toNat_true]
      exact congrArg project a
end Pay

namespace Pay
abbrev History := List (Nat × Nat)
structure State where
  account : Account
  history : History

def lookup (h : History) (k : Nat) :=
  h.foldl (fun p r => if k = r.1 then r.2 else p) 0

def represents (t : State) (s : Book) :=
  t.account = view s.pool ∧ (∀ k, lookup t.history k = s.phase k) ∧ clean s

def update (t : State) (e : Notice) : Nat × State :=
  let p := lookup t.history e.key
  let r := calculate t.account e p
  let target := common_movePayment p e.op
  let h := if r.1 = 1 then t.history ++ [(e.key,target)] else t.history
  (r.1,⟨r.2,h⟩)

theorem last (h : History) (key p k : Nat) :
    lookup (h ++ [(key,p)]) k = if k = key then p else lookup h k := by
  simp [lookup,List.foldl_append]

theorem phaseEq (s : Book) (e : Notice) (k : Nat) :
    (post s e).2.phase k =
    if (post s e).1.toNat = 1 then
      if k = e.key then common_movePayment (s.phase e.key) e.op else s.phase k
    else s.phase k := by
  rw [splitPost,poolPayment]
  cases h : edge (s.phase e.key) e.op with
  | none => rfl
  | some q =>
    simp only [Option.getD_some]
    split <;> simp [Bool.toNat]

theorem simulation (t : State) (s : Book) (e : Notice) (g : represents t s) :
    (update t e).1 = (post s e).1.toNat ∧ represents (update t e).2 (post s e).2 := by
  dsimp only [update]
  rw [g.1,g.2.1,calcEq s e g.2.2]
  refine ⟨rfl,rfl,?_,keepClean s e g.2.2⟩
  intro k
  rw [phaseEq]
  dsimp only
  split <;> simp [last,g.2.1]

def advance (t : State) (xs : List Notice) := xs.foldl (fun a e => (update a e).2) t

theorem sequence (t : State) (s : Book) (g : represents t s) (xs : List Notice) :
    represents (advance t xs) (trace s xs) := by
  induction xs generalizing s t with
  | nil => exact g
  | cons x xs ih => exact ih _ _ (simulation t s x g).2

theorem terminalReplay (t : State) (s : Book) (g : represents t s) (xs : List Notice)
    (e : Notice) (h : 3 ≤ lookup t.history e.key) :
    update (advance t xs) e = (0,advance t xs) := by
  rw [g.2.1] at h
  have endPhase := retained s xs e.key h
  have u := simulation _ _ e (sequence t s g xs)
  rw [terminal _ _ (by omega)] at u
  have a := u.2.1.trans (sequence t s g xs).1.symm
  have z := u.1
  change (update (advance t xs) e).1 = 0 at z
  apply Prod.ext z
  change (update (advance t xs) e).2 = advance t xs
  generalize advance t xs = w at *
  cases w
  simp [update] at z a ⊢
  exact ⟨a,by simp [z]⟩

theorem resume (t : State) (xs ys : List Notice) :
    advance (advance t xs) ys = advance t (xs ++ ys) := by simp [advance]

def key (hi lo : Nat) := hi * 2^128 + lo
theorem bothHalves (h l x y : Nat) (a : l < 2^128) (b : y < 2^128) :
    key h l = key x y ↔ h = x ∧ l = y := by
  unfold key
  omega
end Pay
#print axioms Pay.splitPost
#print axioms Pay.edgeBound
#print axioms Pay.newSpent
#print axioms Pay.keepClean
#print axioms Pay.eligibleEq
#print axioms Pay.calcEq
#print axioms Pay.last
#print axioms Pay.phaseEq
#print axioms Pay.simulation
#print axioms Pay.sequence
#print axioms Pay.terminalReplay
#print axioms Pay.resume
#print axioms Pay.bothHalves

open Payments
namespace Pay
abbrev Words := List Nat
abbrev Reply := Bool × List Words
structure E where
  hi : Nat
  lo : Nat
  op : Nat
  amount : Nat
  fee : Nat
  backing : Nat
  old : Nat
  credit : Nat
  paid : Nat
  out : Nat
  carry : Nat
def notice (e : E) : Notice := ⟨key e.hi e.lo,e.op,e.amount,e.fee,e.backing⟩
def enc (e : E) : Words :=
  [e.hi,e.lo,e.op,e.amount,e.fee,e.backing,e.old,e.credit,e.paid,e.out,e.carry]
def coin : Nat := 1329227995784915872903807060280344576
def cap : Nat := 4294967296

def check (a : Account) (e : E) := decide
  (e.paid < coin ∧ e.out < coin ∧ e.carry < coin ∧ e.old < coin ∧ e.credit < coin ∧
    e.paid + e.out + e.carry ≤ e.old + e.credit ∧
    3 ≤ e.op ∧ e.op ≤ 6 ∧ a.1 < coin ∧ e.amount < coin ∧ e.fee < coin ∧
    a.2.1 ≤ cap ∧ a.2.2.2 ≤ cap ∧ a.2.1 + a.2.2.2 ≤ cap ∧ a.2.2.1 ≤ cap)

def balance (e : E) := e.old + e.credit - e.paid - e.out - e.carry

theorem bounds (a : Account) (e : E) (h : check a e) :
    e.old + e.credit < 2^121 ∧ e.amount + e.fee < 2^121 ∧
    e.paid + e.out + e.carry ≤ e.old + e.credit ∧
    balance e + e.paid + e.out + e.carry = e.old + e.credit ∧
    a.2.1 + a.2.2.2 + 4 < 2^64 ∧ a.2.2.1 + 2 < 2^64 := by
  unfold check at h
  have guard := of_decide_eq_true h
  unfold coin cap at guard
  unfold balance
  omega

def line (i : Nat) (t : State) (e : E) :=
  let r := update t (notice e)
  let a := r.2.account
  let p := lookup r.2.history (notice e).key
  [i,r.1,a.1,a.2.1,a.2.2.1,a.2.2.2,p,balance e]

def expected (i : Nat) (s : Book) (e : E) :=
  let r := post s (notice e)
  let t := r.2.pool
  [i,r.1.toNat,t.debt,t.leaves,t.index,t.held,r.2.phase (notice e).key,
    e.old + e.credit - (e.paid + e.out + e.carry)]

theorem row (i : Nat) (t : State) (s : Book) (g : represents t s) (e : E) :
    line i t e = expected i s e := by
  have u := simulation t s (notice e) g
  simp [line,expected,u.1,u.2.1,u.2.2.1,view,balance,Nat.sub_sub]

def loop : Nat → Nat → State → Words → Reply
  | 0,_,_,_ => (true,[])
  | c+1,i,t,hi::lo::op::amount::fee::backing::old::credit::paid::out::carry::xs =>
    let e : E := ⟨hi,lo,op,amount,fee,backing,old,credit,paid,out,carry⟩
    if check t.account e then
      let next := loop c (i+1) (update t (notice e)).2 xs
      (next.1,line i t e :: next.2)
    else (false,[])
  | _+1,_,_,_ => (false,[])

def drive : Words → Reply
  | debt::n::u::held::count::xs => loop count 0 ⟨(debt,n,u,held),[]⟩ xs
  | _ => (false,[])

def running (s : Book) : List E → Bool
  | [] => true
  | e::xs => check (view s.pool) e && running (post s (notice e)).2 xs

def rows (s : Book) (i : Nat) : List E → List Words
  | [] => []
  | e::xs => expected i s e :: rows (post s (notice e)).2 (i+1) xs

theorem one (t : State) (i c : Nat) (e : E) (tail : Words) :
    loop (c+1) i t (enc e ++ tail) =
      if check t.account e then
        let r := loop c (i+1) (update t (notice e)).2 tail
        (r.1,line i t e :: r.2)
      else (false,[]) := by rfl

theorem stream (t : State) (s : Book) (g : represents t s)
    (i c : Nat) (xs : List E) (h : running s xs) (tail : Words) :
    loop (c+xs.length) i t (xs.flatMap enc ++ tail) =
      let r := loop c (i+xs.length) (advance t (xs.map notice)) tail
      (r.1,rows s i xs ++ r.2) := by
  induction xs generalizing i s t with
  | nil => simp [advance,rows]
  | cons e xs ih =>
    rw [running,Bool.and_eq_true] at h
    rw [List.length_cons,← Nat.add_assoc,List.flatMap_cons,List.append_assoc,one,g.1,
      ite_eq_left h.1,row _ _ _ g]
    simp only [ih _ _ (simulation _ _ _ g).2 _ h.2,rows,advance,List.map_cons,List.foldl_cons,
      List.cons_append,show i + 1 + xs.length = i + (xs.length+1) by omega]

def init (a : Account) : Book :=
  ⟨⟨a.1,a.2.1,a.2.2.1,a.2.2.2,0,[]⟩,fun _ => 0⟩

def head (a : Account) (count : Nat) := [a.1,a.2.1,a.2.2.1,a.2.2.2,count]

theorem beginState (a : Account) : represents ⟨a,[]⟩ (init a) :=
  ⟨rfl,fun _ => rfl,by simp [clean,init]⟩

theorem complete (a : Account) (xs : List E) (h : running (init a) xs) (tail : Words) :
    drive (head a xs.length ++ (xs.flatMap enc ++ tail)) = (true,rows (init a) 0 xs) := by
  have z := stream _ _ (beginState a) 0 0 xs h tail
  rw [Nat.zero_add] at z
  simpa [loop,drive,head] using z

theorem reject (t : State) (i c : Nat) (e : E) (h : check t.account e = false) (tail : Words) :
    loop (c+1) i t (enc e ++ tail) = (false,[]) := by simp [one,h]

theorem short (t : State) (i c : Nat) (tail : Words) (h : tail.length < 11) :
    loop (c+1) i t tail = (false,[]) := by
  match tail with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_]
  | [_,_,_,_,_,_,_] | [_,_,_,_,_,_,_,_] | [_,_,_,_,_,_,_,_,_] | [_,_,_,_,_,_,_,_,_,_] => rfl
  | _::_::_::_::_::_::_::_::_::_::_::_ => simp at h;omega

theorem stop (a : Account) (xs : List E) (h : running (init a) xs) (c : Nat) (tail : Words)
    (fail : loop c xs.length (advance ⟨a,[]⟩ (xs.map notice)) tail = (false,[])) :
    drive (head a (c+xs.length) ++ (xs.flatMap enc ++ tail)) = (false,rows (init a) 0 xs) := by
  have z := stream _ _ (beginState a) 0 c xs h tail
  rw [Nat.zero_add,fail] at z
  simpa [head,drive] using z
end Pay

namespace Pay
theorem exactGuard (a : Account) (e : E) :
    check a e = true ↔
    e.paid < 2^120 ∧ e.out < 2^120 ∧ e.carry < 2^120 ∧
    e.old < 2^120 ∧ e.credit < 2^120 ∧
    e.paid + e.out + e.carry ≤ e.old + e.credit ∧
    3 ≤ e.op ∧ e.op ≤ 6 ∧ a.1 < 2^120 ∧ e.amount < 2^120 ∧ e.fee < 2^120 ∧
    a.2.1 ≤ 2^32 ∧ a.2.2.2 ≤ 2^32 ∧ a.2.1 + a.2.2.2 ≤ 2^32 ∧ a.2.2.1 ≤ 2^32 := by
  exact decide_eq_true_iff
end Pay
#print axioms Pay.bounds
#print axioms Pay.row
#print axioms Pay.one
#print axioms Pay.stream
#print axioms Pay.beginState
#print axioms Pay.complete
#print axioms Pay.reject
#print axioms Pay.short
#print axioms Pay.stop
#print axioms Pay.exactGuard
