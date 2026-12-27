import BurnAccounts
namespace BurnFlow.Flow.Blackhole.Accounts.Links

open Source (Address)
open Settlement (Receipt amounts incoming)

structure Window where
  start : Nat
  finish : Nat
  now : Nat

structure Cursor where
  time : Nat
  span : Nat
  label : Nat
  state : Nat
deriving BEq, Repr

structure Row where
  owner : Address
  time : Nat
  now : Nat
  prior : Nat
  priorLabel : Nat
  before : Nat
  after : Nat
  label : Nat
  messages : Nat

structure Boundary where
  prior : Nat
  label : Nat
  initial : Nat
  last : Option (Nat × Nat)
  final : Nat

def next (r : Row) : Cursor := ⟨r.time,r.messages + 1,r.label,r.after⟩

-- The two width checks bound the domain of the translated additions.
def advance (w : Window) (id : Address) (c : Cursor) (t : Nat) (r : Row) : Option Cursor :=
  if r.owner = id ∧ r.time = t ∧ r.now = w.now ∧ r.priorLabel = c.label ∧
      r.prior = c.time ∧ c.time + c.span < 2^64 ∧ c.time + c.span ≤ t ∧
      w.start < t ∧ t + (r.messages + 1) < 2^64 ∧ t + (r.messages + 1) ≤ w.finish ∧
      r.before = c.state then some (next r) else none

variable (w : Window) (rows : Key → Row) (id : Address)

def scan (c : Cursor) (ts : List Nat) : Option Cursor :=
  ts.foldlM (fun p t => advance w id p t (rows (id,t))) c

theorem step {c out : Cursor} {t : Nat} {r : Row} :
    advance w id c t r = some out ↔
    r.owner = id ∧ r.time = t ∧ r.now = w.now ∧ r.priorLabel = c.label ∧
    r.prior = c.time ∧ c.time + c.span < 2^64 ∧ c.time + c.span ≤ t ∧
    w.start < t ∧ t + (r.messages + 1) < 2^64 ∧ t + (r.messages + 1) ≤ w.finish ∧
    r.before = c.state ∧ next r = out := by
  unfold advance
  split <;> simp_all

theorem first {c out : Cursor} {t : Nat} {ts : List Nat}
    (ok : scan w rows id c (t::ts) = some out) :
    advance w id c t (rows (id,t)) = some (next (rows (id,t))) ∧
    scan w rows id (next (rows (id,t))) ts = some out := by
  unfold scan at *
  cases h : advance w id c t (rows (id,t)) with
  | none => simp [List.foldlM_cons,h] at ok
  | some p =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := (step w id).mp h
    exact ⟨rfl, by simpa [List.foldlM_cons,h] using ok⟩

theorem intervals {c out : Cursor} {ts : List Nat}
    (ok : scan w rows id c ts = some out) :
    ts.Pairwise (· < ·) ∧ ∀ t ∈ ts, c.time + c.span ≤ t ∧ w.start < t ∧
      t + ((rows (id,t)).messages + 1) ≤ w.finish := by
  induction ts generalizing c with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨h,k⟩ := first w rows id ok
    obtain ⟨_,eq,_,_,_,_,gap,lo,_,hi,_,_⟩ := (step w id).mp h
    obtain ⟨ord,rest⟩ := ih k
    have later : ∀ u ∈ ts, t < u := by
      intro u m
      have p := (rest u m).1
      simp only [next,eq] at p
      omega
    refine ⟨List.pairwise_cons.mpr ⟨later,ord⟩,?_⟩
    intro u m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨gap,lo,hi⟩
    · exact ⟨Nat.le_trans gap (Nat.le_of_lt (later u m)),(rest u m).2⟩

theorem adjacent {c out : Cursor} (front suffix : List Nat) (t u : Nat)
    (ok : scan w rows id c (front ++ t::u::suffix) = some out) :
    let r := rows (id,t)
    let s := rows (id,u)
    s.prior = t ∧ s.priorLabel = r.label ∧ s.before = r.after ∧
      t + (r.messages + 1) ≤ u := by
  induction front generalizing c with
  | cons x xs ih => exact ih (first w rows id ok).2
  | nil =>
    obtain ⟨a,b⟩ := first w rows id ok
    obtain ⟨_,eq,_⟩ := (step w id).mp a
    obtain ⟨_,_,_,lab,lt,_,gap,_,_,_,st,_⟩ := (step w id).mp (first w rows id b).1
    exact ⟨lt.trans eq,lab,st,by simpa only [next,eq] using gap⟩

def initial (b : Boundary) : Cursor := ⟨b.prior,1,b.label,b.initial⟩

def terminal (b : Boundary) (c : Cursor) : Bool :=
  c.state == b.final && (b.last == none || b.last == some (c.time,c.label))

def valid (b : Boundary) (a : Account) : Bool :=
  !a.times.isEmpty && ((scan w rows a.owner (initial b) a.times).any (terminal b))

variable (bounds : Address → Boundary)

def linked (as : List Account) : Bool :=
  decide (as.map Account.owner).Nodup && as.all (fun a => valid w rows (bounds a.owner) a)

theorem endpoints {a : Account} {b : Boundary} :
    valid w rows b a = true ↔ a.times ≠ [] ∧
    ∃ c, scan w rows a.owner (initial b) a.times = some c ∧ c.state = b.final ∧
      (b.last = none ∨ b.last = some (c.time,c.label)) := by
  cases h : scan w rows a.owner (initial b) a.times <;> simp [valid,h,terminal]

theorem orderedOfLinked {as : List Account} (ok : linked w rows bounds as = true) :
    ordered as = true := by
  simp only [linked,ordered,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at *
  refine ⟨ok.1,fun a m => ?_⟩
  obtain ⟨_,_,h,_⟩ := (endpoints w rows).mp (ok.2 a m)
  exact (intervals w rows a.owner h).1

variable (v : Nat) (target : Option Address) (book : Key → Receipt)

theorem block (as : List Account) (xs ys : List Key)
    (ok : linked w rows bounds as = true) (buildVisit : visits as xs = true)
    (checkVisit : visits as ys = true) (allReady : ∀ a ∈ as, ready v target book a)
    (n d : BitVec 32) (b f c reward : Coin)
    (pos : 0 < d.toNat) (half : 2*n.toNat ≤ d.toNat) (small : n.toNat ≤ 256)
    (gross : fees book (events as) + f.toNat + reward.toNat + b.toNat < 2^120)
    (sub : c.toNat ≤ f.toNat)
    (room : feeLoss n d (amount (fees book (events as))) b f c +
      total (((events as).map book).map Receipt.burned) < 2^120) :
    let tx := (events as).map book
    let burns := (xs.map book).map Receipt.burned
    let observed := Source.credits v (some target) ((ys.map book).map Receipt.message)
    xs.Nodup ∧ ys.Nodup ∧ fees book xs = fees book ys ∧
    ∃ loss keep,
      builder n d (amount (fees book xs)) b f c reward burns = some (loss,keep) ∧
      validator n d (amount (fees book ys)) b f c reward observed = some (loss,keep) ∧
      loss < 2^120 ∧ keep < 2^120 ∧
      states Account.initial as + amounts incoming tx + f.toNat + reward.toNat + b.toNat =
        states Account.final as + amounts Receipt.exported tx + keep + loss := by
  exact Accounts.block v target book as xs ys (orderedOfLinked w rows bounds ok)
    buildVisit checkVisit allReady n d b f c reward pos half small gross sub room

private def sample (k : Key) : Row :=
  if k.2 = 11 then ⟨k.1,11,9,10,30,40,41,31,2⟩ else ⟨k.1,14,9,11,31,41,42,32,0⟩

private def demo (finish := 15) (start := 10)
    (last : Option (Nat × Nat) := some (14,32)) (state := 42)
    (rs := sample) (ts := [11,14]) : Bool :=
  linked ⟨start,finish,9⟩ rs (fun _ => ⟨10,30,40,last,state⟩)
    [⟨7,ts,0,0⟩,⟨8,ts,0,0⟩]

#guard demo 15
#guard demo 15 (last := none)
#guard !demo 14
#guard !demo 15 11
#guard !demo 15 (last := some (14,31))
#guard !demo 15 (last := none) (state := 41)
#guard !demo 15 (ts := [])
#guard !demo 15 (ts := [14,11])
#guard !demo 15 (rs := fun k => {sample k with messages := 3})
#guard !demo 15 (rs := fun k => {sample k with priorLabel := 30})
#guard !demo 15 (rs := fun k => {sample k with before := 40})

end BurnFlow.Flow.Blackhole.Accounts.Links

#print axioms BurnFlow.Flow.Blackhole.Accounts.Links.step
#print axioms BurnFlow.Flow.Blackhole.Accounts.Links.first
#print axioms BurnFlow.Flow.Blackhole.Accounts.Links.intervals
#print axioms BurnFlow.Flow.Blackhole.Accounts.Links.adjacent
#print axioms BurnFlow.Flow.Blackhole.Accounts.Links.endpoints
#print axioms BurnFlow.Flow.Blackhole.Accounts.Links.orderedOfLinked
#print axioms BurnFlow.Flow.Blackhole.Accounts.Links.block
