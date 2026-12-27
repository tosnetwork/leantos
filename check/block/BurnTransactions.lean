import BurnLinks

namespace BurnFlow.Flow.Blackhole.Accounts.Transactions

open Source (Address Message)
open Settlement (Receipt amounts incoming)
open Links (Row Boundary Window Cursor)

structure Outgoing where
  value : Coin
  forwarding : Coin

-- A decoded transaction and its external identifier, with internal messages only.
structure Decoded where
  owner : Address
  time : Nat
  now : Nat
  prior : Nat
  priorLabel : Nat
  before : Nat
  after : Nat
  label : Nat
  message : Message
  fee : Coin
  count : Nat
  outgoing : List Outgoing

def exported (t : Decoded) :=
  (t.outgoing.map (fun m => m.value.toNat + m.forwarding.toNat)).sum

def row (t : Decoded) : Row :=
  ⟨t.owner,t.time,t.now,t.prior,t.priorLabel,t.before,t.after,t.label,t.count⟩

variable (v : Nat) (target : Option Address) (balance : Nat → Coin)

-- Reconstruct the execution-only burn from the decoded inbound message.
def receipt (t : Decoded) : Receipt :=
  ⟨t.message,balance t.after,amount (exported t),t.fee,
    (Source.pair v (some target) t.message).1⟩

def localCheck (t : Decoded) : Bool :=
  decide (t.count = t.outgoing.length ∧ t.count < 2^15 ∧ exported t < 2^120) &&
    Settlement.step v target t.owner (balance t.before) (receipt v target balance t)
      == some (balance t.after)

theorem localIff (t : Decoded) :
    localCheck v target balance t = true ↔
      (t.count = t.outgoing.length ∧ t.count < 2^15 ∧ exported t < 2^120) ∧
      Settlement.step v target t.owner (balance t.before) (receipt v target balance t)
        = some (balance t.after) := by
  simp [localCheck]

theorem source {t : Decoded} (ok : localCheck v target balance t = true) :
    let r := receipt v target balance t
    (row t).messages = t.outgoing.length ∧ r.message = t.message ∧ r.fee = t.fee ∧
    r.exported.toNat = exported t ∧
    (balance t.before).toNat + t.message.value.toNat =
      (balance t.after).toNat + exported t + t.fee.toNat + r.burned.toNat := by
  obtain ⟨⟨ct,_,small⟩,step⟩ := (localIff v target balance t).mp ok
  have h : (amount (exported t)).toNat = exported t :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt small)
  refine ⟨ct,rfl,rfl,h,?_⟩
  have eq := (Settlement.accepted v target t.owner step).2.1
  simpa only [Settlement.funds,Settlement.debits,incoming,receipt,h] using eq

variable (w : Window) (db : Key → Decoded)

def rows (k : Key) := row (db k)
def book (k : Key) := receipt v target balance (db k)

theorem transition (id : Address) {c out : Cursor} {t : Nat}
    (link : Links.advance w id c t (rows db (id,t)) = some out)
    (ok : localCheck v target balance (db (id,t)) = true) :
    Settlement.step v target id (balance c.state) (book v target balance db (id,t))
      = some (balance out.state) := by
  obtain ⟨own,_,_,_,_,_,_,_,_,_,st,rfl⟩ := (Links.step w id).mp link
  have h := ((localIff v target balance _).mp ok).2
  simp only [rows,row] at own st
  rw [own,st] at h
  exact h

theorem path (id : Address) {c out : Cursor} {ts : List Nat}
    (link : Links.scan w (rows db) id c ts = some out)
    (ok : ∀ t ∈ ts, localCheck v target balance (db (id,t)) = true) :
    Settlement.run v target id (balance c.state)
      (ts.map (fun t => book v target balance db (id,t))) = some (balance out.state) := by
  induction ts generalizing c with
  | nil =>
    simp [Links.scan] at link
    rw [link]
    rfl
  | cons t ts ih =>
    obtain ⟨step,rest⟩ := Links.first w (rows db) id link
    have h := transition v target balance w db id step (ok t (by simp))
    have k := ih rest (fun u m => ok u (by simp [m]))
    simpa only [Settlement.run,List.map_cons,List.foldlM_cons,h,Option.bind_eq_bind,
      Option.bind_some] using k

variable (bounds : Address → Boundary)

def checked (a : Account) : Bool :=
  a.initial == balance (bounds a.owner).initial &&
  a.final == balance (bounds a.owner).final &&
  a.times.all (fun t => localCheck v target balance (db (a.owner,t)))

theorem readyOfChecks (a : Account)
    (link : Links.valid w (rows db) (bounds a.owner) a = true)
    (ok : checked v target balance db bounds a = true) :
    ready v target (book v target balance db) a := by
  obtain ⟨_,c,h,st,_⟩ := (Links.endpoints w (rows db)).mp link
  simp only [checked,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  have p := path v target balance w db a.owner h ok.2
  rw [st] at p
  unfold ready keys
  rw [ok.1.1,ok.1.2,List.map_map]
  exact p

theorem allReady {as : List Account}
    (link : Links.linked w (rows db) bounds as = true)
    (ok : as.all (checked v target balance db bounds) = true) :
    ∀ a ∈ as, ready v target (book v target balance db) a := by
  simp only [Links.linked,Bool.and_eq_true,List.all_eq_true] at link ok
  exact fun a m => readyOfChecks v target balance w db bounds a (link.2 a m) (ok a m)

theorem block (as : List Account) (xs ys : List Key)
    (ok : Links.linked w (rows db) bounds as = true) (buildVisit : visits as xs = true)
    (checkVisit : visits as ys = true)
    (okTx : as.all (checked v target balance db bounds) = true)
    (n d : BitVec 32) (b f c reward : Coin)
    (pos : 0 < d.toNat) (half : 2*n.toNat ≤ d.toNat) (small : n.toNat ≤ 256)
    (gross : fees (book v target balance db) (events as) + f.toNat + reward.toNat + b.toNat < 2^120)
    (sub : c.toNat ≤ f.toNat)
    (room : feeLoss n d (amount (fees (book v target balance db) (events as))) b f c +
      total (((events as).map (book v target balance db)).map Receipt.burned) < 2^120) :
    let tx := (events as).map (book v target balance db)
    let burns := (xs.map (book v target balance db)).map Receipt.burned
    let observed := Source.credits v (some target) ((ys.map (book v target balance db)).map Receipt.message)
    xs.Nodup ∧ ys.Nodup ∧ fees (book v target balance db) xs = fees (book v target balance db) ys ∧
    ∃ loss keep,
      builder n d (amount (fees (book v target balance db) xs)) b f c reward burns = some (loss,keep) ∧
      validator n d (amount (fees (book v target balance db) ys)) b f c reward observed = some (loss,keep) ∧
      loss < 2^120 ∧ keep < 2^120 ∧
      states Account.initial as + amounts incoming tx + f.toNat + reward.toNat + b.toNat =
        states Account.final as + amounts Receipt.exported tx + keep + loss := by
  exact Links.block w (rows db) bounds v target (book v target balance db) as xs ys ok
    buildVisit checkVisit (allReady v target balance w db bounds ok okTx)
    n d b f c reward pos half small gross sub room

private def demo : Decoded :=
  ⟨7,11,9,10,30,40,41,31,⟨-1,7,30,0⟩,3,2,[⟨4,1⟩,⟨6,2⟩]⟩

private def test (t : Decoded) (dest : Nat := 84) (owner : Address := 7) : Bool :=
  let balance := fun tag => if tag = 40 then amount 100 else amount dest
  let a : Account := ⟨7,[11],100,amount dest⟩
  let bounds := fun _ => (⟨10,30,40,some (11,31),41⟩ : Boundary)
  let db := fun _ => t
  Links.linked ⟨10,14,9⟩ (rows db) bounds [a] &&
    checked 12 (some owner) balance db bounds a

#guard test demo
#guard test demo 114 8
#guard !test demo 84 8
#guard !test {demo with count := 1}
#guard !test {demo with fee := 4}
#guard !test {demo with after := 42}
#guard !test {demo with priorLabel := 29}
#guard !test {demo with message := ⟨-1,8,30,0⟩}
#guard !test {demo with outgoing := [⟨4,1⟩,⟨6,0⟩]}
#guard !test {demo with outgoing := [⟨4,1⟩,⟨amount (2^120-1),2⟩]}

end BurnFlow.Flow.Blackhole.Accounts.Transactions

#print axioms BurnFlow.Flow.Blackhole.Accounts.Transactions.localIff
#print axioms BurnFlow.Flow.Blackhole.Accounts.Transactions.source
#print axioms BurnFlow.Flow.Blackhole.Accounts.Transactions.transition
#print axioms BurnFlow.Flow.Blackhole.Accounts.Transactions.path
#print axioms BurnFlow.Flow.Blackhole.Accounts.Transactions.readyOfChecks
#print axioms BurnFlow.Flow.Blackhole.Accounts.Transactions.allReady
#print axioms BurnFlow.Flow.Blackhole.Accounts.Transactions.block
