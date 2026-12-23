import Transfer.Rules
import Cells
import Block
import Recovery

namespace Successor
open Recovery

-- Transactions, roots and a boundary verdict come from the authenticated
-- block projection. A segment starts at an independently supplied pre-state.
deriving instance DecidableEq for Block.Tx

structure Candidate where
  first : Bool
  old : Nat
  post : Nat
  reason : Nat
  txs : List Block.Tx
  deriving DecidableEq

def evaluate (b : Candidate) := b.txs.foldl Block.step (Block.empty b.reason)
def messages (b : Candidate) := b.txs.flatMap Block.Tx.outputs
def charge (b : Candidate) := (b.txs.map Block.Tx.fee).sum
def ids (b : Candidate) := b.txs.map Block.Tx.hash

structure Ledger where
  root : Nat
  fees : Nat
  applied : List Nat
  deriving DecidableEq

def extend (s : Ledger) (b : Candidate) : Ledger :=
  ⟨b.post,s.fees + charge b,s.applied ++ ids b⟩

def publish (s : Ledger) (b : Candidate) : Ledger :=
  let t := evaluate b
  let (root,paid,_,_) := Block.publish s.root b.post t
  ⟨root,s.fees + paid,if t.code = 0 then s.applied ++ ids b else s.applied⟩

theorem boundary (b : Candidate) (h : b.reason ≠ 0) :
    (evaluate b).code = b.reason := by
  unfold evaluate
  rw [Block.stopped _ _ h]
  rfl

theorem rejected (s : Ledger) (b : Candidate) (h : (evaluate b).code ≠ 0) :
    publish s b = s := by
  simp [publish,Block.rollback _ _ _ h,h]

theorem accepted (s : Ledger) (b : Candidate) (h : (evaluate b).code = 0) :
    publish s b = extend s b ∧ (evaluate b).sent = messages b := by
  have ⟨fee,out⟩ := Block.ordered (Block.empty b.reason) b.txs h
  simp only [Block.empty,Nat.zero_add,List.nil_append] at fee out
  change (evaluate b).fees = charge b at fee
  exact ⟨by simp [publish,Block.publish,h,extend,fee],out⟩

structure State where
  ledger : Ledger
  q : Joint.State
  deriving DecidableEq

inductive Action where
  | block (pos : Nat) (b : Candidate) (durable : Bool)
  | ack (pos msg : Nat) (durable : Bool)

def initial (root : Nat) : State := ⟨⟨root,0,[]⟩,Joint.empty⟩

variable (chain : List Candidate)

def link (s : State) (p : Nat) (b : Candidate) : Bool :=
  decide ((evaluate b).code = 0 ∧ chain[p]? = some b ∧ (b.first ∨ s.ledger.root = b.old))

def project (s : State) : Action → Joint.Action
  | .block p b d => .block ⟨p,link chain s p b,d⟩
  | .ack p m d => .ack p m d

def next (s : State) (a : Action) := Joint.step chain messages s.q (project chain s a)

def step (s : State) (a : Action) : State :=
  let q := next chain s a
  match a with
  | .block _ b _ => ⟨if q.done = s.q.done then s.ledger else publish s.ledger b,q⟩
  | .ack _ _ _ => ⟨s.ledger,q⟩

def finish (s : State) (xs : List Action) := xs.foldl (step chain) s

def valid (root : Nat) (s : State) :=
  Joint.valid chain messages s.q ∧
  s.ledger = (chain.take s.q.done).foldl extend (initial root).ledger

theorem unchanged (s : State) (p : Nat) (b : Candidate) (d : Bool)
    (h : (next chain s (.block p b d)).done = s.q.done) :
    step chain s (.block p b d) = s := by
  change advance chain.length s.q.done ⟨p,link chain s p b,d⟩ = s.q.done at h
  simp [step,next,Joint.step,project,h,emission,update]

theorem installed (s : State) (p : Nat) (b : Candidate) (d : Bool)
    (h : (next chain s (.block p b d)).done ≠ s.q.done) :
    (next chain s (.block p b d)).done = s.q.done + 1 ∧ p = s.q.done ∧
      (evaluate b).code = 0 ∧ chain[s.q.done]? = some b ∧
      (b.first ∨ s.ledger.root = b.old) ∧ d := by
  simp only [next,project,Joint.step,advance,link,decide_eq_true_eq] at h ⊢
  split at h <;> grind

theorem reject (s : State) (p : Nat) (b : Candidate) (d : Bool)
    (h : (evaluate b).code ≠ 0 ∨ chain[p]? ≠ some b ∨
      (¬b.first ∧ s.ledger.root ≠ b.old) ∨ p ≠ s.q.done ∨ ¬d) :
    step chain s (.block p b d) = s := by
  apply unchanged
  apply Classical.byContradiction
  intro hn
  have := installed chain s p b d hn
  grind

theorem ack (s : State) (p m : Nat) (d : Bool) :
    (step chain s (.ack p m d)).ledger = s.ledger ∧
    (step chain s (.ack p m d)).q.done = s.q.done := ⟨rfl,rfl⟩

theorem refusedAck (s : State) (p m : Nat) (d : Bool)
    (h : p ≠ s.q.box.claimed.length ∨ s.q.box.published[p]? ≠ some m ∨ ¬d) :
    step chain s (.ack p m d) = s := by
  have eq : consume s.q.box p m d = s.q.box.claimed.length := by
    apply Classical.byContradiction
    intro changed
    have := (claim s.q.box p m d).mp changed
    grind
  simp [step,next,project,Joint.step,update,eq]

theorem committed (s : State) (p : Nat) (b : Candidate) (d : Bool)
    (ok : s.q.box.valid) (changed : step chain s (.block p b d) ≠ s) :
    let t := step chain s (.block p b d)
    t.ledger = extend s.ledger b ∧ t.q.box.claimed = s.q.box.claimed ∧
      t.q.box.pending = s.q.box.pending ++ (evaluate b).sent := by
  have ne := fun h => changed (unchanged chain s p b d h)
  obtain ⟨_,_,good,atPos,_⟩ := installed chain s p b d ne
  obtain ⟨effect,sent⟩ := accepted s.ledger b good
  simp only [step,ite_eq_right ne,effect,sent]
  change advance chain.length s.q.done ⟨p,link chain s p b,d⟩ ≠ s.q.done at ne
  simp [next,project,Joint.step,emission,ne,atPos,update]
  exact enqueued ok _

theorem safeStep (root : Nat) (s : State) (h : valid chain root s) (a : Action) :
    valid chain root (step chain s a) := by
  have q := Joint.safeStep chain messages s.q h.1 (project chain s a)
  cases a with
  | ack p m d => exact ⟨q,h.2⟩
  | block p b d =>
    by_cases same : (next chain s (.block p b d)).done = s.q.done
    · rwa [unchanged chain s p b d same]
    obtain ⟨inc,_,good,atPos,_⟩ := installed chain s p b d same
    refine ⟨q,?_⟩
    simp only [step,ite_eq_right same,(accepted s.ledger b good).1]
    simp only [h.2,inc,
      List.take_add_one,atPos,List.foldl_append,Option.toList_some,List.foldl_cons,List.foldl_nil]

theorem safe (root : Nat) (s : State) (ok : valid chain root s) (xs : List Action) :
    valid chain root (finish chain s xs) := by
  induction xs generalizing s with
  | nil => exact ok
  | cons a xs ih => exact ih _ (safeStep chain root s ok a)

theorem start (root : Nat) (xs : List Action) :
    valid chain root (finish chain (initial root) xs) :=
  safe chain root _ (by simp [valid,initial,Joint.valid,Joint.empty,Outbox.valid,Outbox.pending]) xs

theorem checkpoint (s : State) (xs ys : List Action) :
    finish chain s (xs ++ ys) = finish chain (finish chain s xs) ys := List.foldl_append

theorem progress (s : State) (xs : List Action) :
    s.q.done ≤ (finish chain s xs).q.done := by
  induction xs generalizing s with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    refine Nat.le_trans ?_ (ih (step chain s a))
    cases a with
    | ack => exact Nat.le_refl _
    | block p b d =>
      change s.q.done ≤ (next chain s (.block p b d)).done
      by_cases h : (next chain s (.block p b d)).done = s.q.done
      · exact Nat.le_of_eq h.symm
      · rw [(installed chain s p b d h).1]
        omega

theorem noRepeat (s : State) (p : Nat) (b c : Candidate) (d e : Bool)
    (xs : List Action) (changed : step chain s (.block p b d) ≠ s) :
    let t := finish chain (step chain s (.block p b d)) xs
    step chain t (.block p c e) = t := by
  have ⟨inc,atPos,_⟩ := installed chain s p b d (fun h => changed (unchanged chain s p b d h))
  have h := progress chain (step chain s (.block p b d)) xs
  change (next chain s (.block p b d)).done ≤ _ at h
  apply reject
  exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))

theorem effects (s : Ledger) (bs : List Candidate) :
    (bs.foldl extend s).fees = s.fees + (bs.map charge).sum ∧
    (bs.foldl extend s).applied = s.applied ++ bs.flatMap ids := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨a,h⟩ := ih (extend s b)
    simp only [List.foldl_cons,a,h]
    simp [extend,Nat.add_assoc]

theorem totals (root : Nat) (xs : List Action) :
    let s := finish chain (initial root) xs
    s.ledger.fees + ((chain.drop s.q.done).map charge).sum = (chain.map charge).sum ∧
      s.ledger.applied ++ (chain.drop s.q.done).flatMap ids = chain.flatMap ids ∧
      s.q.box.claimed ++ s.q.box.pending ++ (chain.drop s.q.done).flatMap messages =
        chain.flatMap messages := by
  let s := finish chain (initial root) xs
  have ok := start chain root xs
  have ⟨a,b⟩ := effects (initial root).ledger (chain.take s.q.done)
  change valid chain root s at ok
  dsimp only
  rw [ok.2,a,b,ok.1.2.1,ok.1.2.2]
  simp [s,initial,← List.sum_append,← List.flatMap_append]

def restore (root n sent : Nat) : State :=
  let blocks := chain.take n
  let outputs := blocks.flatMap messages
  ⟨blocks.foldl extend (initial root).ledger,⟨n,⟨outputs,outputs.take sent⟩⟩⟩

theorem restored (root : Nat) (s : State) (h : valid chain root s) :
    restore chain root s.q.done s.q.box.claimed.length = s := by
  have pr : s.q.box.published.take s.q.box.claimed.length = s.q.box.claimed := by
    rw [← h.1.2.1]
    simp
  simp only [restore,← h.2,← h.1.2.2,pr]

theorem restart (root : Nat) (xs ys : List Action) :
    let s := finish chain (initial root) xs
    finish chain (restore chain root s.q.done s.q.box.claimed.length) ys =
      finish chain (initial root) (xs ++ ys) := by
  dsimp only
  rw [restored chain _ _ (start chain root xs),checkpoint]

theorem unique (root : Nat) (xs : List Action) (u : (chain.flatMap ids).Nodup) :
    let s := finish chain (initial root) xs
    s.ledger.applied.Nodup ∧ ∀ t ∈ s.ledger.applied, t ∉ (chain.drop s.q.done).flatMap ids := by
  rw [← (totals chain root xs).2.1,List.nodup_append] at u
  exact ⟨u.1,fun t ht hp => u.2.2 t ht t hp rfl⟩

end Successor
#print axioms Successor.boundary
#print axioms Successor.rejected
#print axioms Successor.accepted
#print axioms Successor.unchanged
#print axioms Successor.installed
#print axioms Successor.reject
#print axioms Successor.ack
#print axioms Successor.safeStep
#print axioms Successor.safe
#print axioms Successor.start
#print axioms Successor.checkpoint
#print axioms Successor.progress
#print axioms Successor.noRepeat
#print axioms Successor.effects
#print axioms Successor.totals
#print axioms Successor.unique
#print axioms Successor.restored
#print axioms Successor.restart
#print axioms Successor.refusedAck
#print axioms Successor.committed

namespace RootUpdate

-- The decoder sees the payload of a type-4 Merkle update cell. Each
-- digest is the level-zero hash supplied by the child observation.
structure Root where
  hash : Nat
  depth : Nat
  deriving DecidableEq

structure Pair where
  old : Root
  post : Root
  deriving DecidableEq

open Cells.Wide

def fits (p : Pair) :=
  p.old.hash < 256^32 ∧ p.post.hash < 256^32 ∧ p.old.depth < 256^2 ∧ p.post.depth < 256^2

def encode (p : Pair) : List Nat :=
  4 :: (emit 32 p.old.hash ++ (emit 32 p.post.hash ++ (emit 2 p.old.depth ++ emit 2 p.post.depth)))

def read : List Nat → Option Pair
  | 4 :: rest => do
    let (x,bs) ← consume 32 rest
    let (y,bs) ← consume 32 bs
    let (d,bs) ← consume 2 bs
    let (e,tail) ← consume 2 bs
    if tail.isEmpty then some ⟨⟨x,d⟩,⟨y,e⟩⟩ else none
  | _ => none

theorem size (p : Pair) : (encode p).length = 69 := by
  simp [encode,Cells.Frame.emitLength]

theorem bytes (p : Pair) : Cells.Inverse.Bytes (encode p) := by
  simp [Cells.Inverse.Bytes,encode]
  intro a ha
  rcases ha with h|h|h|h <;> exact Cells.Wide.bytes _ _ a h

theorem decoded (p : Pair) (ok : fits p) : read (encode p) = some p := by
  obtain ⟨x,y,d,e⟩ := ok
  have last := word 2 _ e []
  rw [List.append_nil] at last
  rw [encode,read]
  refine Option.bind_eq_some_iff.mpr ⟨_,word 32 _ x _,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,word 32 _ y _,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,word 2 _ d _,?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,last,rfl⟩

theorem reencoded {bs : List Nat} {p : Pair} (data : Cells.Inverse.Bytes bs)
    (ok : read bs = some p) : fits p ∧ bs = encode p := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    have tag : b = 4 := by
      by_cases h : b = 4
      · exact h
      · simp [read,h] at ok
    subst b
    rw [read] at ok
    obtain ⟨⟨x,t⟩,hx,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨y,u⟩,hy,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨d,v⟩,hd,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨e,w⟩,he,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases w with
    | cons => contradiction
    | nil =>
      simp at ok
      subst p
      have rest : Cells.Inverse.Bytes bs := Cells.Inverse.dropBytes data 1
      obtain ⟨a,ha,i⟩ := Cells.Inverse.wordRead rest hx
      obtain ⟨b,hb,j⟩ := Cells.Inverse.wordRead i hy
      obtain ⟨c,hc,k⟩ := Cells.Inverse.wordRead j hd
      obtain ⟨f,hf,_⟩ := Cells.Inverse.wordRead k he
      exact ⟨⟨a,b,c,f⟩,by simp [encode,ha,hb,hc,hf]⟩

theorem exact (bs : List Nat) (data : Cells.Inverse.Bytes bs) (p : Pair) :
    read bs = some p ↔ fits p ∧ bs = encode p :=
  ⟨reencoded data,fun ⟨ok,eq⟩ => eq.symm ▸ decoded p ok⟩

theorem injective (p q : Pair) (a : fits p) (b : fits q) (h : encode p = encode q) :
    p = q := by
  have := decoded p a
  rw [h,decoded q b] at this
  exact Option.some.inj this.symm

open Successor

structure Evidence where
  data : List Nat
  prev : Root
  children : Pair

def guard (b : Candidate) (e : Evidence) : Bool :=
  decide (read e.data = some e.children ∧ e.prev = e.children.old ∧
    b.old = e.prev.hash ∧ b.post = e.children.post.hash)

def submit (chain : List Candidate) (s : State) (p : Nat)
    (b : Candidate) (e : Evidence) (durable : Bool) : State :=
  if guard b e then step chain s (.block p b durable) else s

variable (chain : List Candidate) (s : State) (p : Nat) (b : Candidate) (e : Evidence) (d : Bool)

theorem checked (data : Cells.Inverse.Bytes e.data) :
    guard b e ↔ fits e.children ∧ e.data = encode e.children ∧ e.prev = e.children.old ∧
      b.old = e.prev.hash ∧ b.post = e.children.post.hash := by
  simp only [guard,decide_eq_true_eq,exact _ data,and_assoc]

theorem refused (bad : ¬guard b e) : submit chain s p b e d = s := by
  simp [submit,bad]

theorem preserved (root : Nat) (ok : valid chain root s) :
    valid chain root (submit chain s p b e d) := by
  unfold submit
  split
  · exact safeStep _ _ _ ok _
  · exact ok

theorem installed (data : Cells.Inverse.Bytes e.data)
    (changed : submit chain s p b e d ≠ s) :
    e.data = encode e.children ∧ e.prev = e.children.old ∧
      (b.first ∨ s.ledger.root = e.children.old.hash) ∧
      (submit chain s p b e d).ledger.root = e.children.post.hash := by
  have h : guard b e := by
    apply Classical.byContradiction
    intro h
    exact changed (refused chain s p b e d h)
  obtain ⟨_,encoded,prev,old,post⟩ := (checked b e data).mp h
  simp only [submit,h,ite_true] at changed ⊢
  have ne := fun x => changed (unchanged chain s p b d x)
  obtain ⟨_,_,good,_,link,_⟩ := Successor.installed chain s p b d ne
  rw [old,prev] at link
  exact ⟨encoded,prev,link,by simp only [step,ite_eq_right ne,(accepted s.ledger b good).1,extend,post]⟩

end RootUpdate
#print axioms RootUpdate.size
#print axioms RootUpdate.bytes
#print axioms RootUpdate.decoded
#print axioms RootUpdate.reencoded
#print axioms RootUpdate.exact
#print axioms RootUpdate.injective
#print axioms RootUpdate.checked
#print axioms RootUpdate.refused
#print axioms RootUpdate.preserved
#print axioms RootUpdate.installed

namespace Causal

-- Each input uses a local ID for the authenticated message cell.
-- Kinds 0, 1 and 2 mean no input, internal and external respectively.
structure Event where
  tx : Block.Tx
  previousLT : Nat
  kind : Nat
  src : Nat
  dest : Nat
  created : Nat
  deriving DecidableEq

def previous (p : Option Block.Tx) (e : Event) :=
  match p with
  | none => true
  | some t => t.lt == e.previousLT

def apply (s : Block.State) (e : Event) : Block.State :=
  if s.code ≠ 0 then s
  else if previous (s.last e.tx.account) e then Block.step s e.tx
  else {s with code := 8}

def run (s : Block.State) (xs : List Event) := xs.foldl apply s

def remember (a : Nat) (p : Option Block.Tx) (e : Event) :=
  if e.tx.account = a then some e.tx else p

def latest (a : Nat) (p : Option Block.Tx) (xs : List Event) := xs.foldl (remember a) p

variable (s : Block.State) (e : Event) (xs ys : List Event)

theorem stopped (bad : s.code ≠ 0) : run s xs = s := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    change run (apply s e) xs = s
    simpa [apply,bad] using ih

theorem goodStep (ok : (apply s e).code = 0) :
    s.code = 0 ∧ previous (s.last e.tx.account) e ∧ apply s e = Block.step s e.tx := by
  unfold apply at *
  split <;> simp_all
  split at ok <;> simp_all

theorem goodPrefix (ok : (run s (xs ++ ys)).code = 0) : (run s xs).code = 0 := by
  have eq : run s (xs ++ ys) = run (run s xs) ys := List.foldl_append
  by_cases h : (run s xs).code = 0
  · exact h
  · rwa [eq,stopped _ _ h] at ok

theorem latestStep (a : Nat) (ok : (apply s e).code = 0) :
    (apply s e).last a = remember a (s.last a) e := by
  obtain ⟨_,_,h⟩ := goodStep s e ok
  rw [h] at ok ⊢
  obtain ⟨code,link,_⟩ := Block.applied s e.tx ok
  simp [Block.step,code,link,remember,eq_comm]

theorem history (a : Nat) (ok : (run s xs).code = 0) :
    (run s xs).last a = latest a (s.last a) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons t xs ih =>
    have good : (apply s t).code = 0 := goodPrefix s [t] xs ok
    change (run (apply s t) xs).last a = _
    rw [ih _ ok,latestStep s t a good]
    rfl

theorem predecessor (t : Block.Tx) (ok : (run s (xs ++ e :: ys)).code = 0)
    (seen : latest e.tx.account (s.last e.tx.account) xs = some t) :
    t.after = e.tx.before ∧ t.hash = e.tx.prior ∧ t.lt = e.previousLT ∧ t.lt < e.tx.lt := by
  have good : (apply (run s xs) e).code = 0 := by
    rw [show run s (xs ++ e :: ys) = run (run s xs) (e :: ys) from List.foldl_append] at ok
    exact goodPrefix (run s xs) [e] ys ok
  have eq := (history s xs e.tx.account (goodPrefix s xs (e::ys) ok)).trans seen
  obtain ⟨_,lt,step⟩ := goodStep _ _ good
  rw [step] at good
  have link := (Block.applied _ _ good).2.1
  simp [eq,previous,Block.linked] at lt link
  exact ⟨link.1.1.symm,link.1.2.symm,lt,link.2⟩

theorem sameFold (ok : (run s xs).code = 0) :
    run s xs = (xs.map Event.tx).foldl Block.step s := by
  induction xs generalizing s with
  | nil => rfl
  | cons t xs ih =>
    have good : (apply s t).code = 0 := goodPrefix s [t] xs ok
    change run (apply s t) xs = _
    rw [ih _ ok,(goodStep s t good).2.2]
    rfl

def sends (xs : List Event) := xs.flatMap (fun t => t.tx.outputs)
def receives (xs : List Event) := (xs.map (·.tx.input)).filter (· != 0)
def matched (m : Nat) (a b : Event) : Bool :=
  decide (m ≠ 0 ∧ b.tx.input = m ∧ b.kind = 1 ∧ b.src = a.tx.account ∧
    b.dest = b.tx.account ∧ a.tx.lt < b.created ∧ b.created < b.tx.lt)

def delivered (xs : List Event) : Bool :=
  decide ((sends xs).Nodup ∧ (receives xs).Nodup) &&
  xs.all fun a => a.tx.outputs.all fun m => xs.any fun b => matched m a b

theorem receiver (ok : delivered xs) (src : e ∈ xs) (m : Nat) (sent : m ∈ e.tx.outputs) :
    ∃ b ∈ xs, matched m e b := by
  simp only [delivered,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at ok
  exact ok.2 _ src _ sent

theorem distinct (ok : delivered xs) :
    (sends xs).Nodup ∧ (receives xs).Nodup := by
  simpa only [decide_eq_true_eq] using (Bool.and_eq_true _ _).mp ok |>.1

theorem oneByKey (a b : Event) (key : Event → Nat)
    (ok : (xs.map key).Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (eq : key a = key b) : a = b := by
  induction xs with
  | nil => contradiction
  | cons c cs ih =>
    simp only [List.map_cons,List.nodup_cons,List.mem_map,List.mem_cons] at ok ha hb
    grind

theorem uniqueReceiver (ok : delivered xs) (a b : Event) (m : Nat) (ha : a ∈ xs)
    (hb : b ∈ xs) (x : matched m e a) (y : b.tx.input = m) : a = b := by
  have nd := (distinct xs ok).2
  simp only [matched,decide_eq_true_eq] at x
  have eq : receives xs = (xs.filter (fun t => t.tx.input != 0)).map (·.tx.input) := by
    simp [receives,List.filter_map,Function.comp_def]
  rw [eq] at nd
  exact oneByKey _ a b _ nd (by simp [ha,x.2.1,x.1]) (by simp [hb,y,x.1]) (x.2.1.trans y.symm)

inductive Path (xs : List Event) : Event → Event → Prop
  | edge (a b : Event) (m : Nat) (src : a ∈ xs) (dst : b ∈ xs)
      (out : m ∈ a.tx.outputs) (ok : matched m a b) : Path xs a b
  | trans {a b c : Event} (left : Path xs a b) (right : Path xs b c) : Path xs a c

theorem required (ok : delivered xs) (a b : Event) (src : a ∈ xs) (dst : b ∈ xs)
    (out : b.tx.input ∈ a.tx.outputs) :
    Path xs a b ∧ b.kind = 1 ∧ b.src = a.tx.account ∧ b.dest = b.tx.account ∧
      a.tx.lt < b.created ∧ b.created < b.tx.lt := by
  obtain ⟨r,hr,matchR⟩ := receiver a xs ok src _ out
  have eq := uniqueReceiver a xs ok r b _ hr dst matchR rfl
  subst r
  exact ⟨.edge a b _ src dst out matchR, (of_decide_eq_true matchR).2.2⟩

theorem increasing (a b : Event) (h : Path xs a b) : a.tx.lt < b.tx.lt := by
  induction h with
  | edge a b m _ _ _ ok =>
    simp only [matched,decide_eq_true_eq] at ok
    exact Nat.lt_trans ok.2.2.2.2.2.1 ok.2.2.2.2.2.2
  | trans _ _ left right => exact Nat.lt_trans left right

theorem acyclic : ¬ Path xs e e := fun h => Nat.lt_irrefl _ (increasing xs e e h)

theorem reorderPath (a b : Event) (h : Path xs a b) (perm : xs.Perm ys) : Path ys a b := by
  induction h with
  | edge a b m src dst out ok => exact .edge a b m (perm.mem_iff.mp src) (perm.mem_iff.mp dst) out ok
  | trans _ _ left right => exact .trans left right

end Causal
#print axioms Causal.stopped
#print axioms Causal.goodStep
#print axioms Causal.goodPrefix
#print axioms Causal.latestStep
#print axioms Causal.history
#print axioms Causal.predecessor
#print axioms Causal.sameFold
#print axioms Causal.receiver
#print axioms Causal.distinct
#print axioms Causal.oneByKey
#print axioms Causal.uniqueReceiver
#print axioms Causal.required
#print axioms Causal.increasing
#print axioms Causal.acyclic
#print axioms Causal.reorderPath

namespace BalanceFlow

-- Original nine-field ValueFlow, native currency only. Imported fees
-- and value imported by messages are distinct inputs.
structure Balance where
  accounts : Nat
  validators : Nat
  deriving DecidableEq

def total (b : Balance) := b.accounts + b.validators

structure Record where
  old : Balance
  post : Balance
  fromPrev : Nat
  toNext : Nat
  imported : Nat
  exported : Nat
  collected : Nat
  importedFees : Nat
  recovered : Nat
  created : Nat
  minted : Nat
  returned : Nat
  forwarded : Nat
  block : Successor.Candidate

def charges (r : Record) := Successor.charge r.block + r.forwarded

def incoming (r : Record) := r.imported + r.importedFees + r.created + r.minted

def balanced (r : Record) :=
  r.fromPrev + incoming r + r.recovered = r.toNext + r.exported + r.collected

def checked (r : Record) : Bool :=
  decide (r.old.accounts = r.fromPrev ∧ r.post.accounts = r.toNext ∧
    r.fromPrev + incoming r + r.recovered = r.toNext + r.exported + r.collected ∧
    r.post.validators + r.recovered = r.old.validators + r.collected ∧
    r.collected = r.importedFees + r.created + charges r ∧
    r.returned = r.recovered)

def step (s : Option Balance) (r : Record) : Option Balance :=
  if s = some r.old ∧ checked r then some r.post else none

def run (s : Option Balance) (xs : List Record) := xs.foldl step s

variable (r : Record) (s t : Balance) (xs ys : List Record)

theorem accounting (ok : checked r) :
    balanced r ∧ r.returned = r.recovered ∧
    r.post.validators + r.returned = r.old.validators + r.collected ∧
    r.collected = r.importedFees + r.created + charges r := by
  simp only [checked,decide_eq_true_eq] at ok
  unfold balanced
  omega

theorem conserved (ok : checked r) :
    total r.post + r.exported = total r.old + incoming r := by
  simp only [checked,decide_eq_true_eq] at ok
  unfold total
  omega

theorem accounts (ok : checked r) :
    r.post.accounts + r.exported + charges r =
      r.old.accounts + r.imported + r.minted + r.returned := by
  simp only [checked,decide_eq_true_eq] at ok
  unfold incoming at ok
  omega

theorem validators (ok : checked r) :
    r.post.validators + r.returned =
      r.old.validators + r.importedFees + r.created + charges r := by
  simp only [checked,decide_eq_true_eq] at ok
  omega

theorem published (ok : checked r) (ledger : Successor.Ledger)
    (accepted : (Successor.evaluate r.block).code = 0) :
    ledger.fees + r.collected =
      (Successor.publish ledger r.block).fees + r.forwarded + r.created + r.importedFees := by
  rw [(Successor.accepted ledger r.block accepted).1]
  have h := (accounting r ok).2.2.2
  simp only [Successor.extend]
  unfold charges at h
  omega

theorem succeeds (start : Option Balance) :
    step start r = some t ↔ start = some r.old ∧ checked r ∧ r.post = t := by
  unfold step
  split <;> simp_all

theorem refused (h : ¬checked r ∨ r.old ≠ s) : step (some s) r = none := by
  simp only [step,Option.some.injEq]
  split <;> grind

theorem stopped : run none xs = none := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    change run (step none r) xs = _
    simpa [step] using ih

theorem checkpoint (start : Option Balance) :
    run start (xs ++ ys) = run (run start xs) ys := List.foldl_append

theorem consecutive (ok : run (some s) (xs ++ r :: ys) = some t) :
    run (some s) xs = some r.old ∧ checked r ∧ run (some r.post) ys = some t := by
  rw [checkpoint] at ok
  change run (step (run (some s) xs) r) ys = some t at ok
  cases h : step (run (some s) xs) r with
  | none => rw [h,stopped] at ok; contradiction
  | some b =>
    obtain ⟨before,valid,after⟩ := (succeeds r b _).mp h
    rw [h,← after] at ok
    exact ⟨before,valid,ok⟩

theorem linked (q : Record) (ok : run (some s) (xs ++ q :: r :: ys) = some t) :
    q.post = r.old := by
  have rest := (consecutive q s t xs (r::ys) ok).2.2
  exact Option.some.inj (consecutive r q.post t [] ys rest).1

theorem segment (ok : run (some s) xs = some t) :
    total t + (xs.map Record.exported).sum = total s + (xs.map incoming).sum ∧
    t.accounts + (xs.map Record.exported).sum + (xs.map charges).sum =
      s.accounts + (xs.map Record.imported).sum + (xs.map Record.minted).sum +
        (xs.map Record.returned).sum := by
  induction xs generalizing s with
  | nil =>
    simp [run] at ok
    simp [ok]
  | cons r xs ih =>
    obtain ⟨start,valid,rest⟩ := consecutive r s t [] xs ok
    have eq : s = r.old := Option.some.inj start
    have := conserved r valid
    have := accounts r valid
    have := ih _ rest
    simp only [List.map_cons,List.sum_cons,eq]
    omega

end BalanceFlow
#print axioms BalanceFlow.accounting
#print axioms BalanceFlow.conserved
#print axioms BalanceFlow.accounts
#print axioms BalanceFlow.validators
#print axioms BalanceFlow.published
#print axioms BalanceFlow.succeeds
#print axioms BalanceFlow.refused
#print axioms BalanceFlow.stopped
#print axioms BalanceFlow.checkpoint
#print axioms BalanceFlow.consecutive
#print axioms BalanceFlow.linked
#print axioms BalanceFlow.segment

namespace Refund
open Transfer

-- One bounceable internal message, a failed computation and the terminal
-- delivery of its refund. Only the recipient of the first message fails.
structure Case where
  origin : Block.Tx
  failed : Block.Tx
  receipt : Block.Tx
  input : Msg Nat
  refund : Msg Nat
  created : Nat
  sent : Nat
  old : Nat
  post : Nat
  rent : Nat
  used : Nat
  gas : Nat
  retained : Nat
  route : MsgPrices
  gasRate : GasPrices
  size : Size

def prices (r : Case) : Prices Nat := ⟨r.route,fun _ => r.route,r.gasRate⟩
def observed (r : Case) : Observed Nat := ⟨r.rent,.failed r.used,r.size⟩
def fee (r : Case) := r.route.forward r.size

def path (r : Case) := decide (
  r.origin.outputs = [r.failed.input] ∧ r.failed.input ≠ 0 ∧
  r.failed.outputs = [r.receipt.input] ∧ r.receipt.input ≠ 0 ∧
  r.failed.input ≠ r.receipt.input ∧ r.receipt.outputs = [] ∧
  r.origin.account = r.receipt.account ∧ r.origin.account ≠ r.failed.account ∧
  r.receipt.prior = r.origin.hash ∧ r.receipt.before = r.origin.after ∧
  r.origin.lt < r.created ∧ r.created < r.failed.lt ∧
  r.failed.lt < r.sent ∧ r.sent < r.receipt.lt)

def events (r : Case) := decide (
  r.origin.aborted = 0 ∧ r.failed.aborted = 1 ∧ r.receipt.aborted = 0 ∧
  r.failed.exit ≠ 0 ∧ r.failed.bounce = 0 ∧ r.receipt.bounce = 1 ∧
  r.input.bounce = true ∧ r.input.bounced = false ∧
  r.input.src = r.origin.account ∧ r.input.dst = r.failed.account)

def amounts (r : Case) := decide (
  r.post + r.rent = r.old ∧ r.gas = r.gasRate.fee r.used ∧
  r.failed.fee = r.rent + r.gas + r.retained ∧
  r.retained = r.route.first (fee r) ∧
  r.retained + r.refund.fwdFee = fee r ∧
  r.input.value = r.refund.value + r.gas + fee r)

def check (r : Case) := path r && events r && amounts r && decide (
  r.refund = ⟨r.failed.account,r.input.src,r.refund.value,r.refund.fwdFee,false,true⟩)

variable {r : Case}

theorem valid (h : check r) : path r ∧ events r ∧ amounts r := by
  simp only [check,Bool.and_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2⟩

theorem order (h : check r) : r.origin.lt < r.failed.lt ∧ r.failed.lt < r.receipt.lt := by
  have p := (valid h).1
  simp only [path,decide_eq_true_eq] at p
  omega

theorem link (h : check r) : Block.linked r.receipt (some r.origin) := by
  have p := (valid h).1
  simp only [path,decide_eq_true_eq] at p
  simp only [Block.linked,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨by omega,by omega⟩,by omega⟩

theorem terminal (h : check r) : r.failed.outputs = [r.receipt.input] ∧
    r.receipt.outputs = [] ∧ r.receipt.bounce = 1 ∧ r.receipt.aborted = 0 := by
  have ⟨p,e,_⟩ := valid h
  simp only [path,events,decide_eq_true_eq] at p e
  exact ⟨p.2.2.1,p.2.2.2.2.2.1,e.2.2.2.2.2.1,e.2.2.1⟩

theorem reversed (h : check r) : r.refund.src = r.failed.account ∧
    r.refund.dst = r.origin.account ∧ r.refund.bounce = false ∧ r.refund.bounced = true := by
  have e := (valid h).2.1
  simp only [events,decide_eq_true_eq] at e
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have src : r.input.src = r.origin.account := e.2.2.2.2.2.2.2.2.1
  exact ⟨congrArg Msg.src h.2,(congrArg Msg.dst h.2).trans src,
    congrArg Msg.bounce h.2,congrArg Msg.bounced h.2⟩

theorem rentOnly (h : check r) : r.post = r.old - r.rent ∧ r.rent ≤ r.old := by
  have a := (valid h).2.2
  simp only [amounts,decide_eq_true_eq] at a
  omega

theorem value (h : check r) : r.input.value = r.refund.held + r.gas + r.retained := by
  have a := (valid h).2.2
  simp only [amounts,decide_eq_true_eq] at a
  unfold Msg.held
  omega

theorem conserved (h : check r) :
    r.old + r.input.value = r.post + r.refund.held + r.failed.fee := by
  have a := (valid h).2.2
  have v := value h
  simp only [amounts,decide_eq_true_eq] at a
  omega

theorem funded (h : check r) :
    fund (prices r) r.old r.rent (.internal r.input) =
      some ⟨r.post + r.input.value,0,0,r.rent,r.input.value⟩ := by
  have e := (valid h).2.1
  simp only [events,decide_eq_true_eq] at e
  have b : r.input.bounce = true := e.2.2.2.2.2.2.1
  have ⟨post,enough⟩ := rentOnly h
  simp [fund,b,Nat.min_eq_left enough,post]

theorem sent (h : check r) :
    sendBack (prices r) r.failed.account (r.post + r.input.value - r.gas)
      r.input.value r.gas r.input r.size = (r.post,r.retained,.sent,some r.refund) := by
  have a := (valid h).2.2
  simp only [amounts,decide_eq_true_eq] at a
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have enough : ¬r.input.value < r.gas + fee r := by omega
  have keep : r.route.first (fee r) = r.retained := a.2.2.2.1.symm
  have left : r.post + r.input.value - r.gas - (r.input.value - r.gas) = r.post := by omega
  have coins : r.input.value - r.gas - fee r = r.refund.value := by omega
  have rest : fee r - r.retained = r.refund.fwdFee := by omega
  unfold fee at *
  simp only [sendBack,prices,enough,ite_false,left,keep,coins,rest]
  exact congrArg (fun m => (r.post,r.retained,Bounce.sent,some m)) h.2.symm

theorem execute (h : check r) :
    run (prices r) r.failed.account r.old (.internal r.input) (observed r) =
      some ⟨r.post,0,0,r.rent,r.gas,r.retained,.none,.sent,some r.refund⟩ := by
  have ⟨_,e,a⟩ := valid h
  have v := value h
  simp only [events,amounts,decide_eq_true_eq] at e a
  have b : r.input.bounce = true := e.2.2.2.2.2.2.1
  have g : (prices r).gas.fee r.used = r.gas := a.2.1.symm
  have enough : ¬r.post + r.input.value < r.gas := by omega
  simp only [run,observed,funded h,g,enough,ite_false,b,ite_true,sent h]

end Refund
#print axioms Refund.valid
#print axioms Refund.order
#print axioms Refund.link
#print axioms Refund.terminal
#print axioms Refund.reversed
#print axioms Refund.rentOnly
#print axioms Refund.value
#print axioms Refund.conserved
#print axioms Refund.funded
#print axioms Refund.sent
#print axioms Refund.execute

namespace AccountPath

-- A cursor is the selected ShardAccount and its native currency balance.
structure Cursor where
  hash : Nat
  prior : Nat
  lt : Nat
  funds : Nat
  deriving DecidableEq

structure Entry where
  tx : Block.Tx
  priorLT : Nat
  credit : Nat
  sent : Nat

def owed (e : Entry) := e.sent + e.tx.fee
def next (s : Cursor) (e : Entry) : Cursor :=
  ⟨e.tx.after,e.tx.hash,e.tx.lt,s.funds + e.credit - owed e⟩

def permitted (key : Nat) (s : Cursor) (e : Entry) := decide (
  e.tx.account = key ∧ e.tx.before = s.hash ∧ e.tx.prior = s.prior ∧
  e.priorLT = s.lt ∧ s.lt < e.tx.lt ∧ owed e ≤ s.funds + e.credit)

def walk (key : Nat) (s : Cursor) : List Entry → Option Cursor
  | [] => some s
  | e::es => if permitted key s e then walk key (next s e) es else none

def inputs (es : List Entry) := (es.map Entry.credit).sum
def outputs (es : List Entry) := (es.map Entry.sent).sum
def fees (es : List Entry) := (es.map (fun e => e.tx.fee)).sum

variable {k : Nat} {s t : Cursor} {e f : Entry} {es xs ys : List Entry}

theorem first (h : walk k s (e::es) = some t) :
    permitted k s e ∧ walk k (next s e) es = some t := by
  rw [walk] at h
  split at h
  · exact ⟨by assumption,h⟩
  · contradiction

theorem bind (k : Nat) (s : Cursor) (xs ys : List Entry) :
    walk k s (xs++ys) = (walk k s xs).bind (fun u => walk k u ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    rw [List.cons_append,walk,walk]
    split
    · exact ih _
    · rfl

theorem cut (h : walk k s (xs++ys) = some t) :
    ∃ u, walk k s xs = some u ∧ walk k u ys = some t := by
  rw [bind] at h
  cases p : walk k s xs with
  | none => simp [p] at h
  | some u => exact ⟨u,rfl,by simpa [p] using h⟩

theorem stopped (h : walk k s xs = none) : walk k s (xs++ys) = none := by
  rw [bind,h]
  rfl

theorem stepFunds (h : permitted k s e) :
    (next s e).funds + e.sent + e.tx.fee = s.funds + e.credit := by
  simp only [permitted,decide_eq_true_eq] at h
  unfold owed at h
  simp only [next,owed]
  omega

theorem conserved (h : walk k s es = some t) :
    t.funds + outputs es + fees es = s.funds + inputs es := by
  induction es generalizing s with
  | nil =>
    simp only [walk,Option.some.injEq] at h
    simp [h,outputs,fees,inputs]
  | cons e es ih =>
    have ⟨p,q⟩ := first h
    have a := stepFunds p
    have b := ih q
    simp only [outputs,fees,inputs,List.map_cons,List.sum_cons] at b ⊢
    omega

theorem solvent (h : walk k s (xs++ys) = some t) :
    outputs xs + fees xs ≤ s.funds + inputs xs := by
  obtain ⟨u,p,_⟩ := cut h
  have a := conserved p
  omega

theorem monotone (h : walk k s es = some t) : s.lt ≤ t.lt := by
  induction es generalizing s with
  | nil => simp [walk] at h; simp [h]
  | cons e es ih =>
    have ⟨safe,rest⟩ := first h
    simp only [permitted,decide_eq_true_eq] at safe
    exact Nat.le_trans (Nat.le_of_lt safe.2.2.2.2.1) (ih rest)

theorem member (h : walk k s es = some t) (m : e ∈ es) :
    e.tx.account = k ∧ s.lt < e.tx.lt ∧ e.tx.lt ≤ t.lt := by
  induction es generalizing s with
  | nil => contradiction
  | cons f fs ih =>
    have ⟨p,q⟩ := first h
    simp only [permitted,decide_eq_true_eq] at p
    rcases List.mem_cons.mp m with rfl|tail
    · refine ⟨p.1,p.2.2.2.2.1,?_⟩
      exact monotone q
    · have ⟨acc,lt,le⟩ := ih q tail
      exact ⟨acc,Nat.lt_trans p.2.2.2.2.1 lt,le⟩

theorem consecutive (h : walk k s (xs++e::f::ys) = some t) :
    Block.linked f.tx (some e.tx) ∧ f.priorLT = e.tx.lt := by
  obtain ⟨_,_,p⟩ := cut h
  have q := (first (first p).2).1
  simp only [permitted,decide_eq_true_eq] at q
  simp only [next] at q
  simp only [Block.linked,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨q.2.1,q.2.2.1⟩,q.2.2.2.2.1⟩,q.2.2.2.1⟩

theorem ending (h : walk k s (xs++[e]) = some t) :
    t.hash = e.tx.after ∧ t.prior = e.tx.hash ∧ t.lt = e.tx.lt := by
  obtain ⟨u,_,p⟩ := cut h
  have q := (first p).2
  simp only [walk,Option.some.injEq] at q
  rw [← q]
  exact ⟨rfl,rfl,rfl⟩

theorem applied (h : walk k s es = some t) (a : Block.State) (ok : a.code = 0)
    (priorOk : ∀ b, a.last k = some b → b.after = s.hash ∧ b.hash = s.prior ∧ b.lt = s.lt) :
    ((es.map Entry.tx).foldl Block.step a).code = 0 := by
  induction es generalizing s a with
  | nil => exact ok
  | cons e es ih =>
    have ⟨p,q⟩ := first h
    simp only [permitted,decide_eq_true_eq] at p
    have link : Block.linked e.tx (a.last e.tx.account) := by
      rw [p.1]
      cases r : a.last k with
      | none => rfl
      | some b =>
        obtain ⟨one,two,three⟩ := priorOk b r
        simp [Block.linked,one,two,three,p.2.1,p.2.2.1,p.2.2.2.2.1]
    rw [List.map_cons,List.foldl_cons]
    apply ih q
    · simp [Block.step,ok,link]
    · intro b eq
      simp only [Block.step,ok,ne_eq,not_true_eq_false,ite_false,link,ite_true] at eq
      simp [p.1] at eq
      simp [← eq,next]

theorem publication (h : walk k s es = some t) :
    let final := (es.map Entry.tx).foldl Block.step (Block.empty 0)
    final.code = 0 ∧ t.funds + outputs es + final.fees = s.funds + inputs es := by
  have ok := applied h (Block.empty 0) rfl (by simp [Block.empty])
  have p := (Block.ordered (Block.empty 0) _ ok).1
  simp only [Block.empty,Nat.zero_add,List.map_map] at p
  exact ⟨ok,by unfold Block.empty; rw [p]; exact conserved h⟩

end AccountPath
#print axioms AccountPath.first
#print axioms AccountPath.bind
#print axioms AccountPath.cut
#print axioms AccountPath.stopped
#print axioms AccountPath.stepFunds
#print axioms AccountPath.conserved
#print axioms AccountPath.solvent
#print axioms AccountPath.monotone
#print axioms AccountPath.member
#print axioms AccountPath.consecutive
#print axioms AccountPath.ending
#print axioms AccountPath.applied
#print axioms AccountPath.publication

namespace Settlement

-- Internal messages carry value plus the unpaid forwarding remainder.
structure Wire where
  id : Nat
  value : Nat
  fee : Nat
  deriving DecidableEq

def amount (ms : List Wire) := (ms.map Wire.value).sum
def forwarding (ms : List Wire) := (ms.map Wire.fee).sum

structure Item where
  tx : Block.Tx
  previousLT : Nat
  received : List Wire
  sent : List Wire

def posting (i : Item) : AccountPath.Entry :=
  ⟨i.tx,i.previousLT,amount i.received,amount i.sent + forwarding i.sent⟩

def binds (i : Item) := decide (
  (i.received = [] ∨ i.received.map Wire.id = [i.tx.input]) ∧
  i.sent.map Wire.id = i.tx.outputs)

structure Batch where
  key : Nat
  old : AccountPath.Cursor
  post : AccountPath.Cursor
  items : List Item

def ready (g : Batch) := g.items.all binds && decide (g.items ≠ [] ∧
  AccountPath.walk g.key g.old (g.items.map posting) = some g.post)

def before (gs : List Batch) := (gs.map (fun g => g.old.funds)).sum
def after (gs : List Batch) := (gs.map (fun g => g.post.funds)).sum
def items (gs : List Batch) := gs.flatMap Batch.items
def inbox (gs : List Batch) := (items gs).flatMap Item.received
def outbox (gs : List Batch) := (items gs).flatMap Item.sent
def paid (is : List Item) := (is.map (fun i => i.tx.fee)).sum

structure BlockCase where
  flow : BalanceFlow.Record
  accounts : List Batch
  special : List Wire

def paths (b : BlockCase) :=
  b.accounts.all ready && decide (
    (b.accounts.map Batch.key).Nodup ∧ before b.accounts ≤ b.flow.old.accounts ∧
    ((items b.accounts).map Item.tx).Perm b.flow.block.txs)

def closed (b : BlockCase) := decide (
  b.special.length ≤ 1 ∧ amount b.special = b.flow.returned ∧ forwarding b.special = 0 ∧
  ((inbox b.accounts).map Wire.id).Nodup ∧
  (inbox b.accounts).Perm (outbox b.accounts ++ b.special) ∧
  forwarding (inbox b.accounts) = b.flow.forwarded)

def accepted (b : BlockCase) :=
  paths b && closed b && BalanceFlow.checked b.flow && decide (
    b.flow.imported = 0 ∧ b.flow.exported = 0 ∧ b.flow.minted = 0)

theorem sumPerm (f : α → Nat) {xs ys : List α} (p : xs.Perm ys) :
    (xs.map f).sum = (ys.map f).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem credits (is : List Item) :
    AccountPath.inputs (is.map posting) = amount (is.flatMap Item.received) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [AccountPath.inputs,amount,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.map_append,List.sum_append,posting] at ih ⊢
    exact congrArg (_ + ·) ih

theorem debits (is : List Item) :
    AccountPath.outputs (is.map posting) =
      amount (is.flatMap Item.sent) + forwarding (is.flatMap Item.sent) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [AccountPath.outputs,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.map_append,List.sum_append,posting,amount,forwarding] at ih ⊢
    omega

theorem batch {g : Batch} (h : ready g) :
    g.post.funds + amount (g.items.flatMap Item.sent) + forwarding (g.items.flatMap Item.sent) +
      paid g.items = g.old.funds + amount (g.items.flatMap Item.received) := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at h
  have q := AccountPath.conserved h.2.2
  rw [credits,debits,← Nat.add_assoc] at q
  simpa only [AccountPath.fees,List.map_map,Function.comp_def,posting,paid] using q

theorem joined (gs : List Batch) (h : gs.all ready) :
    after gs + amount (outbox gs) + forwarding (outbox gs) + paid (items gs) =
      before gs + amount (inbox gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have ⟨x,y⟩ := h
    have a := batch x
    have b := ih y
    simp only [after,before,outbox,inbox,items,paid,amount,forwarding,List.map_cons,
      List.sum_cons,List.flatMap_cons,List.flatMap_append,List.map_append,List.sum_append] at a b ⊢
    omega

variable {b : BlockCase}

theorem delivered (h : closed b) :
    amount (inbox b.accounts) = amount (outbox b.accounts) + b.flow.returned ∧
    forwarding (outbox b.accounts) = b.flow.forwarded := by
  simp only [closed,decide_eq_true_eq] at h
  obtain ⟨_,v,f,_,p,q⟩ := h
  have a := sumPerm Wire.value p
  have z := sumPerm Wire.fee p
  simp only [amount,forwarding,List.map_append,List.sum_append] at v f q a z ⊢
  omega

theorem identity (h : closed b) (m : Wire) :
    m ∈ inbox b.accounts ↔ m ∈ outbox b.accounts ∨ m ∈ b.special := by
  simp only [closed,decide_eq_true_eq] at h
  rw [h.2.2.2.2.1.mem_iff,List.mem_append]

theorem disjoint (h : closed b) {x y : Wire}
    (s : x ∈ outbox b.accounts) (r : y ∈ b.special) : x.id ≠ y.id := by
  simp only [closed,decide_eq_true_eq] at h
  obtain ⟨_,_,_,nd,p,_⟩ := h
  have distinct := (p.map Wire.id).nodup_iff.mp nd
  rw [List.map_append,List.nodup_append] at distinct
  exact distinct.2.2 _ (List.mem_map_of_mem s) _ (List.mem_map_of_mem r)

theorem charges (h : paths b) :
    paid (items b.accounts) = Successor.charge b.flow.block := by
  simp only [paths,Bool.and_eq_true,decide_eq_true_eq] at h
  simpa only [paid,Successor.charge,List.map_map,Function.comp_def] using
    sumPerm Block.Tx.fee h.2.2.2

theorem touched (h : paths b) (c : closed b) :
    after b.accounts + BalanceFlow.charges b.flow = before b.accounts + b.flow.returned := by
  have a := charges h
  have ⟨x,y⟩ := delivered c
  simp only [paths,Bool.and_eq_true] at h
  have q := joined b.accounts h.1
  unfold BalanceFlow.charges
  omega

theorem residue (ok : accepted b) :
    before b.accounts ≤ b.flow.old.accounts ∧ after b.accounts ≤ b.flow.post.accounts ∧
      b.flow.old.accounts - before b.accounts = b.flow.post.accounts - after b.accounts := by
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨p,c⟩,valid⟩,i,e,m⟩ := ok
  have a := touched p c
  have q := BalanceFlow.accounts b.flow valid
  simp only [paths,Bool.and_eq_true,decide_eq_true_eq] at p
  omega

theorem validators (ok : accepted b) :
    after b.accounts + b.flow.post.validators =
      before b.accounts + b.flow.old.validators + b.flow.created + b.flow.importedFees := by
  simp only [accepted,Bool.and_eq_true] at ok
  have a := touched ok.1.1.1 ok.1.1.2
  obtain ⟨_,_,z,q⟩ := BalanceFlow.accounting b.flow ok.1.2
  omega

theorem coverage (h : paths b) (t : Block.Tx) :
    t ∈ b.flow.block.txs ↔ ∃ g ∈ b.accounts, ∃ i ∈ g.items, i.tx = t := by
  simp only [paths,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← h.2.2.2.mem_iff]
  simp only [items,List.mem_map,List.mem_flatMap]
  constructor
  · rintro ⟨i,⟨g,hg,hi⟩,eq⟩
    exact ⟨g,hg,i,hi,eq⟩
  · rintro ⟨g,hg,i,hi,eq⟩
    exact ⟨i,⟨g,hg,hi⟩,eq⟩

theorem links (h : paths b) {g : Batch} (hg : g ∈ b.accounts) {i : Item} (hi : i ∈ g.items) :
    i.tx.account = g.key ∧ g.old.lt < i.tx.lt ∧ i.tx.lt ≤ g.post.lt ∧
      i.sent.map Wire.id = i.tx.outputs ∧
      (i.received = [] ∨ i.received.map Wire.id = [i.tx.input]) := by
  simp only [paths,Bool.and_eq_true] at h
  have batchOk := List.all_eq_true.mp h.1 g hg
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at batchOk
  have entry := List.all_eq_true.mp batchOk.1 i hi
  simp only [binds,decide_eq_true_eq] at entry
  have a := AccountPath.member batchOk.2.2 (List.mem_map_of_mem hi)
  exact ⟨a.1,a.2.1,a.2.2,entry.2,entry.1⟩

end Settlement
#print axioms Settlement.sumPerm
#print axioms Settlement.credits
#print axioms Settlement.debits
#print axioms Settlement.batch
#print axioms Settlement.joined
#print axioms Settlement.delivered
#print axioms Settlement.identity
#print axioms Settlement.disjoint
#print axioms Settlement.charges
#print axioms Settlement.touched
#print axioms Settlement.residue
#print axioms Settlement.validators
#print axioms Settlement.coverage
#print axioms Settlement.links

namespace Footprint
open AccountPath RootUpdate

abbrev Key := List Bool
abbrev Change := Option Cursor × Cursor

-- A pair of commitments covers an opaque subtree. The interpretation
-- function below is shared by both sides and may depend on the suffix.
inductive Tree where
  | opaqueNode (a b : Root)
  | leaf (change : Change)
  | fork (left right : Tree)
  | edge (bits : Key) (child : Tree)

def agreed : Tree → Bool
  | .opaqueNode a b => decide (a = b)
  | .leaf _ => true
  | .fork l r => agreed l && agreed r
  | .edge _ t => agreed t

def keys : Tree → List Key
  | .opaqueNode _ _ => []
  | .leaf _ => [[]]
  | .fork l r => (keys l).map (false :: ·) ++ (keys r).map (true :: ·)
  | .edge bits t => (keys t).map (bits ++ ·)

def select (post : Bool) (d : Change) := if post then some d.2 else d.1

def lookup (resolve : Root → Key → Option Cursor) (post : Bool) : Tree → Key → Option Cursor
  | .opaqueNode a b, k => resolve (if post then b else a) k
  | .leaf d, k => if k = [] then select post d else none
  | .fork l r, k => match k with
    | [] => none
    | bit::tail => if bit then lookup resolve post r tail else lookup resolve post l tail
  | .edge bits t, k =>
    if k.take bits.length = bits then lookup resolve post t (k.drop bits.length) else none

def change : Tree → Key → Option Change
  | .opaqueNode _ _, _ => none
  | .leaf d, k => if k = [] then some d else none
  | .fork l r, k => match k with
    | [] => none
    | bit::tail => if bit then change r tail else change l tail
  | .edge bits t, k =>
    if k.take bits.length = bits then change t (k.drop bits.length) else none

variable (resolve : Root → Key → Option Cursor) (post : Bool)
variable {t : Tree} {k : Key} {d : Change}

theorem follows (bits k : Key) :
    k.take bits.length = bits ↔ ∃ tail, k = bits ++ tail := by
  constructor
  · intro h
    exact ⟨k.drop bits.length,by have x := List.take_append_drop bits.length k; rw [h] at x; exact x.symm⟩
  · rintro ⟨tail,rfl⟩
    simp

theorem located (bits k : Key) (ks : List Key) :
    k ∈ ks.map (bits ++ ·) ↔ k.take bits.length = bits ∧ k.drop bits.length ∈ ks := by
  constructor
  · intro h
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
    simpa using m
  · rintro ⟨h,m⟩
    exact List.mem_map.mpr ⟨_,m,by have x := List.take_append_drop bits.length k; rw [h] at x; exact x⟩

theorem coverage (t : Tree) (k : Key) : (change t k).isSome ↔ k ∈ keys t := by
  induction t generalizing k with
  | opaqueNode => simp [change,keys]
  | leaf => cases k <;> simp [change,keys]
  | fork l r a b =>
    cases k with
    | nil => simp [change,keys]
    | cons bit tail => cases bit <;> simp [change,keys,a,b]
  | edge bits t ih =>
    rw [keys,located,change]
    split <;> simp_all

theorem readChange (h : change t k = some d) :
    lookup resolve post t k = select post d := by
  induction t generalizing k with
  | opaqueNode => contradiction
  | leaf c =>
    cases k <;> simp [change] at h
    rw [h]
    rfl
  | fork l r a b =>
    cases k with
    | nil => contradiction
    | cons bit tail =>
      cases bit
      · exact a h
      · exact b h
  | edge bits t ih =>
    rw [change] at h
    rw [lookup]
    split at h
    · rename_i eq
      rw [ite_eq_left eq]
      exact ih h
    · contradiction

theorem outside (ok : agreed t) (h : k ∉ keys t) :
    lookup resolve false t k = lookup resolve true t k := by
  induction t generalizing k with
  | opaqueNode a b =>
    simp only [agreed,decide_eq_true_eq] at ok
    rw [ok]
    rfl
  | leaf d =>
    cases k <;> simp_all [lookup,keys]
  | fork l r a b =>
    simp only [agreed,Bool.and_eq_true] at ok
    cases k with
    | nil => rfl
    | cons bit tail =>
      cases bit
      · exact a ok.1 (by simp_all [keys])
      · exact b ok.2 (by simp_all [keys])
  | edge bits t ih =>
    rw [keys,located] at h
    simp only [lookup]
    split
    · exact ih ok (fun m => h ⟨by assumption,m⟩)
    · rfl

theorem observed (h : change t k = some d) :
    lookup resolve false t k = d.1 ∧ lookup resolve true t k = some d.2 :=
  ⟨readChange resolve false h,readChange resolve true h⟩

theorem necessary (ok : agreed t) (h : lookup resolve false t k ≠ lookup resolve true t k) :
    k ∈ keys t := by
  apply Classical.byContradiction
  intro no
  exact h (outside resolve ok no)

theorem route (bits tail : Key) (t : Tree) :
    lookup resolve post (.edge bits t) (bits ++ tail) = lookup resolve post t tail := by
  simp [lookup]

theorem extend (x y : Key) (t : Tree) (k : Key) :
    lookup resolve post (.edge (x++y) t) k = lookup resolve post (.edge x (.edge y t)) k := by
  by_cases hx : k.take x.length = x
  · obtain ⟨tail,rfl⟩ := (follows x k).mp hx
    rw [route]
    have a : x.length ≤ x.length + y.length := by omega
    simp [lookup,List.take_append,List.drop_append,List.take_of_length_le a,List.drop_eq_nil_of_le a]
  · have hxy : k.take (x++y).length ≠ x++y := by
      intro h
      obtain ⟨tail,rfl⟩ := (follows _ _).mp h
      exact hx ((follows _ _).mpr ⟨y++tail,List.append_assoc _ _ _⟩)
    simp only [lookup,hx,hxy,ite_false]

theorem insert (bits suffix fresh : Key) (right : Bool) (left : Tree) (new : Cursor) (k : Key) :
    let old := Tree.edge suffix left
    let added := Tree.edge fresh (.leaf (none,new))
    let split := if right then Tree.fork added old else Tree.fork old added
    lookup resolve false (.edge (bits ++ right::suffix) left) k =
      lookup resolve false (.edge bits split) k := by
  dsimp only
  rw [extend]
  simp only [lookup]
  split
  · generalize k.drop bits.length = tail
    cases tail with
    | nil => cases right <;> simp [lookup]
    | cons bit rest =>
      cases right <;> cases bit <;> simp [lookup,select]
  · rfl

abbrev Rows := List (Key × Change)

def accept (t : Tree) (rows : Rows) :=
  agreed t && decide ((keys t).Perm (rows.map Prod.fst) ∧ (rows.map Prod.fst).Nodup) &&
    rows.all (fun r => decide (r.1.length = 256 ∧ change t r.1 = some r.2))

variable {rows : Rows}

theorem complete (ok : accept t rows) :
    (keys t).Perm (rows.map Prod.fst) ∧ (keys t).Nodup := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.2.1,ok.1.2.1.nodup_iff.mpr ok.1.2.2⟩

theorem retained (ok : accept t rows) (unlisted : k ∉ rows.map Prod.fst) :
    lookup resolve false t k = lookup resolve true t k := by
  have p := (complete ok).1
  simp only [accept,Bool.and_eq_true] at ok
  exact outside resolve ok.1.1 (fun m => unlisted (p.mem_iff.mp m))

theorem selected (ok : accept t rows) (m : (k,d) ∈ rows) :
    k.length = 256 ∧ lookup resolve false t k = d.1 ∧ lookup resolve true t k = some d.2 := by
  simp only [accept,Bool.and_eq_true] at ok
  have a := List.all_eq_true.mp ok.2 (k,d) m
  simp only [decide_eq_true_eq] at a
  exact ⟨a.1,observed resolve a.2⟩

theorem introduced (ok : accept t rows) {c : Cursor} (m : (k,none,c) ∈ rows) :
    lookup resolve false t k = none ∧ lookup resolve true t k = some c :=
  (selected resolve ok m).2

end Footprint
#print axioms Footprint.follows
#print axioms Footprint.located
#print axioms Footprint.coverage
#print axioms Footprint.readChange
#print axioms Footprint.outside
#print axioms Footprint.observed
#print axioms Footprint.necessary
#print axioms Footprint.route
#print axioms Footprint.extend
#print axioms Footprint.insert
#print axioms Footprint.complete
#print axioms Footprint.retained
#print axioms Footprint.selected
#print axioms Footprint.introduced

namespace StateRoots
open RootUpdate Cells Cells.Roots Successor

abbrev Table := Array Observation
def observed (r : Root) : Observation := (r.depth,Wide.emit 32 r.hash)
abbrev sized (r : Root) := r.hash < 256^32 ∧ r.depth ≤ 1024

-- A mask-one pruned branch exposes one hash and depth at level zero.
def anchor (r : Root) := [1,1] ++ Wide.emit 32 r.hash ++ Wide.emit 2 r.depth

def valid (xs : Table) (c : Record) (r : Root) :=
  decide (sized r) &&
    if c.special then decide (c.odd = false ∧ c.refs = [] ∧ c.payload = anchor r)
    else c.refs.all (· < xs.size) && decide ((Admit.inputAt xs c).1 = r.depth)

def check (f : Hash) (xs : Table) (c : Record) (r : Root) :=
  valid xs c r && (c.special || decide (f (Admit.inputAt xs c).2 = Wide.emit 32 r.hash))

def build (f : Hash) (xs : Table) : List (Record × Root) → Option Table
  | [] => some xs
  | (c,r)::tail =>
    if check f xs c r then build f (xs.push (observed r)) tail else none

variable {f : Hash} {xs ys zs : Table} {c : Record} {r s : Root} {rows more : List (Record × Root)}

theorem fits (ok : valid xs c r) : sized r :=
  by
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1

theorem sparse (ok : valid xs c r) (kind : c.special = true) :
    c.odd = false ∧ c.refs = [] ∧ c.payload = anchor r := by
  simp only [valid,kind,ite_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.2

theorem earlier (ok : valid xs c r) (kind : c.special = false) :
    (∀ i ∈ c.refs, i < xs.size) ∧ (Admit.inputAt xs c).1 = r.depth := by
  simp only [valid,kind,Bool.false_eq_true,ite_false,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  simpa using ok.2

theorem ordinary (ok : check f xs c r) (kind : c.special = false) :
    observed r = combine f c (c.refs.map fun i => xs[i]?.getD (0,[])) := by
  simp only [check,Bool.and_eq_true] at ok
  have ⟨v,h⟩ := ok
  have q := (earlier v kind).2
  simp only [kind,Bool.false_or,decide_eq_true_eq] at h
  simp only [Admit.inputAt,Admit.ordinary _ _ kind] at h q
  exact Prod.ext q.symm h.symm

theorem hashUnique (r s : Root) (a : sized r) (b : sized s)
    (eq : Wide.emit 32 r.hash = Wide.emit 32 s.hash) : r.hash = s.hash := by
  have x := Wide.word 32 r.hash a.1 []
  rw [eq,Wide.word 32 s.hash b.1] at x
  exact (congrArg Prod.fst (Option.some.inj x)).symm

theorem anchorUnique (r s : Root) (a : sized r) (b : sized s)
    (eq : anchor r = anchor s) : r = s := by
  simp only [anchor,List.cons_append,List.nil_append,List.cons.injEq,true_and] at eq
  have x := Wide.word 32 r.hash a.1 (Wide.emit 2 r.depth)
  rw [eq,Wide.word 32 s.hash b.1] at x
  have u := Option.some.inj x
  have d := Wide.word 2 r.depth (by have := a.2;omega) []
  have depths : Wide.emit 2 s.depth = Wide.emit 2 r.depth := congrArg Prod.snd u
  rw [← depths] at d
  have e := Wide.word 2 s.depth (by have := b.2;omega) []
  have v : s.depth = r.depth := by simp_all
  cases r;cases s;simp_all

theorem same (ok : check f xs c r) (ok' : check f xs c s) : r = s := by
  have validRow : ∀ q, check f xs c q → valid xs c q := by
    intro q p
    simp only [check,Bool.and_eq_true] at p
    exact p.1
  have v := validRow r ok
  have w := validRow s ok'
  cases h : c.special with
  | true =>
    exact anchorUnique _ _ (fits v) (fits w) ((sparse v h).2.2.symm.trans (sparse w h).2.2)
  | false =>
    have eq : observed r = observed s := (ordinary ok h).trans (ordinary ok' h).symm
    simp only [observed,Prod.mk.injEq] at eq
    have a := hashUnique _ _ (fits v) (fits w) eq.2
    cases r;cases s;simp only [Root.mk.injEq];exact ⟨a,eq.1⟩

theorem append (f : Hash) (xs : Table) (rows more : List (Record × Root)) :
    build f xs (rows++more) = (build f xs rows).bind (fun t => build f t more) := by
  induction rows generalizing xs with
  | nil => rfl
  | cons row rs ih =>
    obtain ⟨c,r⟩ := row
    rw [List.cons_append,build,build]
    split
    · exact ih _
    · rfl

theorem head (ok : build f xs ((c,r)::rows) = some ys) :
    check f xs c r ∧ build f (xs.push (observed r)) rows = some ys := by
  rw [build] at ok
  split at ok
  · exact ⟨by assumption,ok⟩
  · contradiction

theorem unique (a : build f xs rows = some ys) (b : build f xs more = some zs)
    (records : rows.map Prod.fst = more.map Prod.fst) : rows = more ∧ ys = zs := by
  induction rows generalizing xs more with
  | nil =>
    have empty : more = [] := by simpa using records.symm
    simp [empty,build] at a b
    exact ⟨empty.symm,a.symm.trans b⟩
  | cons row rows ih =>
    obtain ⟨u,h⟩ := row
    cases more with
    | nil => contradiction
    | cons pair rest =>
      obtain ⟨v,k⟩ := pair
      simp only [List.map_cons,List.cons.injEq] at records
      obtain ⟨rfl,eq⟩ := records
      have ⟨p,q⟩ := head a
      have ⟨t,l⟩ := head b
      have := same p t
      subst k
      obtain ⟨rel,last⟩ := ih q l eq
      exact ⟨by rw [rel],last⟩

theorem result (ok : build f xs rows = some ys) :
    ys.toList = xs.toList ++ rows.map (fun p => observed p.2) := by
  induction rows generalizing xs with
  | nil => simp [build] at ok; simp [ok]
  | cons row rows ih =>
    obtain ⟨c,r⟩ := row
    simp [ih (head ok).2]

structure Slots where
  previous : Nat
  old : Nat
  post : Nat

def linked (xs : Table) (slots : Slots) (e : Evidence) :=
  decide (xs[slots.previous]? = some (observed e.prev) ∧
    xs[slots.old]? = some (observed e.children.old) ∧
    xs[slots.post]? = some (observed e.children.post))

def submit (xs : Table) (slots : Slots) (chain : List Candidate) (state : State)
    (pos : Nat) (b : Candidate) (e : Evidence) (durable : Bool) : State :=
  if linked xs slots e then RootUpdate.submit chain state pos b e durable else state

variable (indices : Slots) (chain : List Candidate) (st : State) (i : Nat) (b : Candidate) (e : Evidence) (d : Bool)

theorem rejected (bad : ¬linked xs indices e) : submit xs indices chain st i b e d = st := by
  simp [submit,bad]

theorem preserved (root : Nat) (ok : Successor.valid chain root st) :
    Successor.valid chain root (submit xs indices chain st i b e d) := by
  unfold submit
  split
  · exact RootUpdate.preserved _ _ _ _ _ _ _ ok
  · exact ok

theorem installed (data : Inverse.Bytes e.data)
    (changed : submit xs indices chain st i b e d ≠ st) :
    xs[indices.previous]? = xs[indices.old]? ∧
    xs[indices.post]? = some (e.children.post.depth,
      Wide.emit 32 (submit xs indices chain st i b e d).ledger.root) := by
  have h : linked xs indices e := by
    apply Classical.byContradiction
    exact fun no => changed (rejected _ _ _ _ _ _ _ no)
  simp only [submit,h,ite_true] at changed ⊢
  have ⟨_,prev,_,published⟩ := RootUpdate.installed chain st i b e d data changed
  simp only [linked,decide_eq_true_eq] at h
  rw [h.1,h.2.1,h.2.2,prev,published]
  exact ⟨rfl,rfl⟩

theorem published (run : build f #[] rows = some xs) (data : Inverse.Bytes e.data)
    (changed : submit xs indices chain st i b e d ≠ st) :
    (rows.map (fun p => observed p.2))[indices.post]? = some (e.children.post.depth,
      Wide.emit 32 (submit xs indices chain st i b e d).ledger.root) := by
  have eq := result run
  simp only [List.nil_append] at eq
  rw [← eq,Array.getElem?_toList]
  exact (installed _ _ _ _ _ _ _ data changed).2

end StateRoots
#print axioms StateRoots.fits
#print axioms StateRoots.sparse
#print axioms StateRoots.earlier
#print axioms StateRoots.ordinary
#print axioms StateRoots.hashUnique
#print axioms StateRoots.anchorUnique
#print axioms StateRoots.same
#print axioms StateRoots.append
#print axioms StateRoots.head
#print axioms StateRoots.unique
#print axioms StateRoots.result
#print axioms StateRoots.rejected
#print axioms StateRoots.preserved
#print axioms StateRoots.installed
#print axioms StateRoots.published

namespace Rebind

open RootUpdate Successor

inductive Tree where
  | anchor (observation : Root)
  | ordinary (observation : Root) (odd : Bool) (payload : List Nat) (children : List Tree)
  deriving BEq

def root : Tree → Root
  | .anchor r => r
  | .ordinary r _ _ _ => r

mutual
def bindOld : Tree → Tree → Option (List Tree)
  | p, .anchor r => if root p = r then some [p] else none
  | .ordinary r odd bytes xs, .ordinary s odd' bytes' ys =>
    if r = s ∧ odd = odd' ∧ bytes = bytes' then bindChildren xs ys else none
  | _,_ => none

def bindChildren : List Tree → List Tree → Option (List Tree)
  | [],[] => some []
  | x::xs,y::ys => do
    let a ← bindOld x y
    let b ← bindChildren xs ys
    return a++b
  | _,_ => none
end

def findOld (old : List Tree) (r : Root) := old.find? fun t => root t == r

def rebuild (old : List Tree) : Tree → Option Tree
  | .anchor r => findOld old r
  | .ordinary r odd bytes xs => do
    let ys ← xs.mapM (rebuild old)
    return .ordinary r odd bytes ys

def apply (p a b : Tree) := do
  let old ← bindOld p a
  rebuild old b

variable {p a b t u : Tree} {old : List Tree} {r : Root}

theorem before (ok : bindOld p a = some old) : root p = root a := by
  cases p <;> cases a <;> simp [bindOld,root] at ok ⊢ <;> grind

theorem chosen (ok : findOld old r = some t) : t ∈ old ∧ root t = r := by
  unfold findOld at ok
  have eq := List.find?_some ok
  exact ⟨List.mem_of_find?_eq_some ok,beq_iff_eq.mp eq⟩

theorem after (ok : rebuild old b = some t) : root t = root b := by
  cases b with
  | anchor r => rw [rebuild] at ok;exact (chosen ok).2
  | ordinary h o bs xs =>
    simp [rebuild,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,rfl⟩ := ok
    rfl

theorem both (ok : apply p a b = some t) :
    root p = root a ∧ root t = root b := by
  simp [apply,Option.bind_eq_some_iff] at ok
  obtain ⟨_,h,v⟩ := ok
  exact ⟨before h,after v⟩

mutual
def exposed : Tree → List Root
  | .anchor x => [x]
  | .ordinary _ _ _ xs => exposedAll xs

def exposedAll : List Tree → List Root
  | [] => []
  | x::xs => exposed x ++ exposedAll xs
end

mutual
theorem sources (p a : Tree) (old : List Tree) (ok : bindOld p a = some old) :
    old.map root = exposed a := by
  cases a with
  | anchor r =>
    simp [bindOld] at ok
    obtain ⟨eq,rfl⟩ := ok
    simp [exposed,eq]
  | ordinary s d l ys =>
    cases p with
    | anchor => contradiction
    | ordinary r o k xs =>
      simp [bindOld] at ok
      exact sourcesAll xs ys old ok.2

theorem sourcesAll (xs ys old : List Tree) (ok : bindChildren xs ys = some old) :
    old.map root = exposedAll ys := by
  cases xs <;> cases ys <;> simp [bindChildren,Option.bind_eq_some_iff] at ok
  · simp [exposedAll,←ok]
  · rename_i x xs y ys
    obtain ⟨u,h,v,k,rfl⟩ := ok
    simp [exposedAll,sources x y u h,sourcesAll xs ys v k]
end

theorem present (old : List Tree) (r : Root) :
    (findOld old r).isSome ↔ r ∈ old.map root := by
  simp [findOld,List.find?_isSome]

mutual
theorem complete (old : List Tree) (b : Tree) :
    (rebuild old b).isSome ↔ exposed b ⊆ old.map root := by
  cases b with
  | anchor x => simp [rebuild,present,exposed]
  | ordinary x d k xs =>
    rw [rebuild,exposed,← completeAll old xs]
    cases xs.mapM (rebuild old) <;> rfl

theorem completeAll (old : List Tree) (xs : List Tree) :
    (xs.mapM (rebuild old)).isSome ↔ exposedAll xs ⊆ old.map root := by
  cases xs with
  | nil => simp [exposedAll]
  | cons x xs =>
    rw [List.mapM_cons,exposedAll,List.append_subset,←complete old x,←completeAll old xs]
    cases rebuild old x <;> cases xs.mapM (rebuild old) <;> simp
end

theorem exactScope (ok : bindOld p a = some old) :
    (apply p a b).isSome ↔ exposed b ⊆ exposed a := by
  simp [apply,ok,complete,sources p a old ok]

theorem unknown (m : r ∈ exposed b) (absent : r ∉ exposed a) : apply p a b = none := by
  cases h : bindOld p a with
  | none => simp [apply,h]
  | some old =>
    cases k : apply p a b with
    | none => rfl
    | some t => exact False.elim (absent ((exactScope h).mp (by rw [k];rfl) m))

theorem mapped (xs ys : List Tree) (ok : xs.mapM (rebuild old) = some ys) :
    ys.map root = xs.map root := by
  induction xs generalizing ys with
  | nil => simp at ok; simp [ok]
  | cons x xs ih =>
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨a,u,b,v,rfl⟩ := ok
    simp [after u,ih _ v]

theorem ordinary (o : Bool) (bs : List Nat) (xs : List Tree)
    (ok : rebuild old (.ordinary r o bs xs) = some t) :
    ∃ ys, t = .ordinary r o bs ys ∧ ys.map root = xs.map root := by
  simp [rebuild,Option.bind_eq_some_iff] at ok
  obtain ⟨ys,k,rfl⟩ := ok
  exact ⟨ys,rfl,mapped xs ys k⟩

def follow : Tree → List Nat → Option Tree
  | t,[] => some t
  | .anchor _,_::_ => none
  | .ordinary _ _ _ xs,i::ds => xs[i]?.bind (fun x => follow x ds)

theorem child (xs ys : List Tree) (i : Nat) (h : xs[i]? = some t)
    (ok : xs.mapM (rebuild old) = some ys) : ∃ y, ys[i]? = some y ∧ rebuild old t = some y := by
  induction xs generalizing i ys with
  | nil => simp at h
  | cons x xs ih =>
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨a,u,b,v,rfl⟩ := ok
    cases i with
    | zero => simp at h;subst t;exact ⟨a,rfl,u⟩
    | succ j => exact ih b j h v

theorem route (ds : List Nat) (h : follow b ds = some u)
    (ok : rebuild old b = some t) : ∃ v, follow t ds = some v ∧ rebuild old u = some v := by
  induction ds generalizing b t with
  | nil => simp [follow] at h;subst u;exact ⟨t,rfl,ok⟩
  | cons i ds ih =>
    cases b with
    | anchor => contradiction
    | ordinary x d k xs =>
      simp [follow,Option.bind_eq_some_iff] at h
      simp [rebuild,Option.bind_eq_some_iff] at ok
      obtain ⟨j,e,v⟩ := h
      obtain ⟨ys,f,rfl⟩ := ok
      obtain ⟨y,g,w⟩ := child xs ys i e f
      simpa only [follow,g,Option.bind_some] using ih v w

mutual
theorem originating (p a : Tree) (old : List Tree) (ok : bindOld p a = some old)
    (m : t ∈ old) : ∃ ds, follow p ds = some t ∧ follow a ds = some (.anchor (root t)) := by
  cases a with
  | anchor r =>
    simp [bindOld] at ok
    obtain ⟨eq,rfl⟩ := ok
    simp at m
    subst t
    exact ⟨[],rfl,by simp [follow,eq]⟩
  | ordinary s d l ys =>
    cases p with
    | anchor => contradiction
    | ordinary r o k xs =>
      simp [bindOld] at ok
      obtain ⟨i,x,y,u,v,ds,h,j⟩ := originatingAll xs ys old ok.2 m
      exact ⟨i::ds,by simp [follow,u,h],by simp [follow,v,j]⟩

theorem originatingAll (xs ys old : List Tree) (ok : bindChildren xs ys = some old)
    (m : t ∈ old) : ∃ (i : Nat), ∃ x y, xs[i]? = some x ∧ ys[i]? = some y ∧
      ∃ ds, follow x ds = some t ∧ follow y ds = some (.anchor (root t)) := by
  cases xs <;> cases ys <;> simp [bindChildren,Option.bind_eq_some_iff] at ok
  · subst old;simp at m
  · rename_i x xs y ys
    obtain ⟨u,h,v,k,rfl⟩ := ok
    rcases List.mem_append.mp m with left|right
    · exact ⟨0,x,y,rfl,rfl,originating x y u h left⟩
    · obtain ⟨i,j,l,a,b,w⟩ := originatingAll xs ys v k right
      exact ⟨i+1,j,l,a,b,w⟩
end

theorem fromPrevious (ds : List Nat) (atPost : follow b ds = some (.anchor r))
    (ok : apply p a b = some t) :
    ∃ v path, follow t ds = some v ∧ root v = r ∧
      follow p path = some v ∧ follow a path = some (.anchor r) := by
  simp [apply,Option.bind_eq_some_iff] at ok
  obtain ⟨l,h,v⟩ := ok
  obtain ⟨sub,e,k⟩ := route ds atPost v
  rw [rebuild] at k
  obtain ⟨m,j⟩ := chosen k
  obtain ⟨path,w,f⟩ := originating p a l h m
  exact ⟨sub,path,e,j,w,j ▸ f⟩

theorem aligned (xs ys : List Tree) (ok : bindChildren xs ys = some old) :
    xs.map root = ys.map root := by
  induction xs generalizing ys old with
  | nil => cases ys <;> simp [bindChildren] at ok ⊢
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp [bindChildren,Option.bind_eq_some_iff] at ok
      obtain ⟨a,h,b,k,rfl⟩ := ok
      simp [before h,ih ys k]

theorem matched (o : Bool) (bs : List Nat) (xs : List Tree)
    (ok : bindOld p (.ordinary r o bs xs) = some old) :
    ∃ ys, p = .ordinary r o bs ys ∧ ys.map root = xs.map root := by
  cases p with
  | anchor => contradiction
  | ordinary s d k ys =>
    simp [bindOld] at ok
    obtain ⟨⟨rfl,rfl,rfl⟩,h⟩ := ok
    exact ⟨ys,rfl,aligned ys xs h⟩

-- Only the reference count enters the ordinary descriptor. The ordered
-- observations supply the actual depths and digests for all references.
def representation (f : Cells.Roots.Hash) (o : Bool) (bs : List Nat) (xs : List Tree) :=
  Cells.Roots.combine f ⟨false,o,bs,List.range xs.length⟩ ((xs.map root).map StateRoots.observed)

theorem unchanged (f : Cells.Roots.Hash) (o : Bool) (bs : List Nat) (xs ys : List Tree)
    (h : ys.map root = xs.map root) :
    representation f o bs ys = representation f o bs xs := by
  have n : ys.length = xs.length := by simpa using congrArg List.length h
  simp only [representation,h,n]

theorem anywhere (f : Cells.Roots.Hash) (ds : List Nat) (o : Bool) (bs : List Nat)
    (xs : List Tree) (visible : follow b ds = some (.ordinary r o bs xs))
    (ok : apply p a b = some t) :
    ∃ ys, follow t ds = some (.ordinary r o bs ys) ∧
      representation f o bs ys = representation f o bs xs := by
  simp [apply,Option.bind_eq_some_iff] at ok
  obtain ⟨l,_,v⟩ := ok
  obtain ⟨sub,e,k⟩ := route ds visible v
  obtain ⟨ys,rfl,h⟩ := ordinary o bs xs k
  exact ⟨ys,e,unchanged f o bs xs ys h⟩

def commit (p a b : Tree) (chain : List Candidate) (st : State) (i : Nat)
    (candidate : Candidate) (e : Evidence) (d : Bool) : State :=
  if root p = e.prev ∧ root a = e.children.old ∧ root b = e.children.post ∧ (apply p a b).isSome
  then RootUpdate.submit chain st i candidate e d else st

variable (p a b : Tree) (chain : List Candidate) (st : State) (i : Nat)
  (candidate : Candidate) (e : Evidence) (d : Bool)

theorem refused (bad : apply p a b = none) : commit p a b chain st i candidate e d = st := by
  simp [commit,bad]

theorem preserved (initial : Nat) (ok : Successor.valid chain initial st) :
    Successor.valid chain initial (commit p a b chain st i candidate e d) := by
  unfold commit
  split
  · exact RootUpdate.preserved _ _ _ _ _ _ _ ok
  · exact ok

theorem installed (data : Cells.Inverse.Bytes e.data)
    (change : commit p a b chain st i candidate e d ≠ st) :
    ∃ t, apply p a b = some t ∧ root p = root a ∧ root t = root b ∧
      (commit p a b chain st i candidate e d).ledger.root = (root t).hash := by
  unfold commit at change ⊢
  split
  · rename_i guard
    rw [ite_eq_left guard] at change
    obtain ⟨_,_,post,h⟩ := guard
    obtain ⟨t,k⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨x,y⟩ := both k
    obtain ⟨_,_,_,eq⟩ := RootUpdate.installed _ _ _ _ _ _ data change
    exact ⟨t,k,x,y,by rw [y,post,eq]⟩
  · rename_i falseGuard
    rw [ite_eq_right falseGuard] at change
    contradiction

end Rebind
#print axioms Rebind.before
#print axioms Rebind.chosen
#print axioms Rebind.after
#print axioms Rebind.both
#print axioms Rebind.sources
#print axioms Rebind.sourcesAll
#print axioms Rebind.present
#print axioms Rebind.complete
#print axioms Rebind.completeAll
#print axioms Rebind.exactScope
#print axioms Rebind.unknown
#print axioms Rebind.mapped
#print axioms Rebind.ordinary
#print axioms Rebind.child
#print axioms Rebind.route
#print axioms Rebind.originating
#print axioms Rebind.originatingAll
#print axioms Rebind.fromPrevious
#print axioms Rebind.aligned
#print axioms Rebind.matched
#print axioms Rebind.unchanged
#print axioms Rebind.anywhere
#print axioms Rebind.refused
#print axioms Rebind.preserved
#print axioms Rebind.installed

namespace History
open Successor Rebind

mutual
def same : Tree → Tree → Bool
  | .anchor r, .anchor s => r == s
  | .ordinary r o bs xs, .ordinary s d cs ys =>
    r == s && o == d && bs == cs && sameChildren xs ys
  | _, _ => false

def sameChildren : List Tree → List Tree → Bool
  | [],[] => true
  | x::xs,y::ys => same x y && sameChildren xs ys
  | _,_ => false
end

mutual
theorem identical (p t : Tree) : same p t ↔ p = t := by
  cases p <;> cases t <;> simp [same]
  rename_i r o bs xs s d cs ys
  rw [identicalChildren xs ys]
  grind

theorem identicalChildren (xs ys : List Tree) : sameChildren xs ys ↔ xs = ys := by
  cases xs <;> cases ys <;> simp [sameChildren]
  rename_i x xs y ys
  rw [identical x y,identicalChildren xs ys]
end

structure Entry where
  candidate : Candidate
  evidence : RootUpdate.Evidence
  previous : Tree
  before : Tree
  post : Tree

def build (e : Entry) := Rebind.apply e.previous e.before e.post

structure Image where
  store : State
  tree : Option Tree

def anchored (s : Image) (e : Entry) :=
  e.candidate.first || s.tree.any (same e.previous)

theorem connected (s : Image) (e : Entry) :
    anchored s e ↔ e.candidate.first ∨ s.tree = some e.previous := by
  unfold anchored
  cases s.tree <;> simp [identical]
  exact or_congr_right eq_comm

abbrev Plan := List Entry
def chain (plan : Plan) := plan.map Entry.candidate

def expected (plan : Plan) : Nat → Option Tree
  | 0 => none
  | n+1 => plan[n]?.bind build

def valid (plan : Plan) (origin : Nat) (s : Image) :=
  Successor.valid (chain plan) origin s.store ∧ s.tree = expected plan s.store.q.done

def attempt (plan : Plan) (s : Image) (i : Nat) (e : Entry) (d : Bool) :=
  commit e.previous e.before e.post (chain plan) s.store i e.candidate e.evidence d

def persist (plan : Plan) (s : Image) (i : Nat) (d : Bool) : Image :=
  match plan[i]? with
  | none => s
  | some e =>
    let u := attempt plan s i e d
    if anchored s e && u.q.done != s.store.q.done then ⟨u,build e⟩ else s

variable (plan : Plan) (s : Image) (i : Nat) (e : Entry) (d : Bool)

theorem entered (diff : (attempt plan s i e d).q.done ≠ s.store.q.done) :
    attempt plan s i e d = Successor.step (chain plan) s.store (.block i e.candidate d) ∧
      (build e).isSome := by
  unfold attempt commit RootUpdate.submit at diff ⊢
  split at diff
  · rename_i h
    split at diff
    · rename_i test
      simp only [h,test,ite_true,true_and];exact h.2.2.2
    · contradiction
  · contradiction

theorem position (diff : (attempt plan s i e d).q.done ≠ s.store.q.done) :
    (attempt plan s i e d).q.done = s.store.q.done+1 ∧ i = s.store.q.done ∧ d := by
  have eq := (entered plan s i e d diff).1
  rw [eq] at diff ⊢
  obtain ⟨inc,pos,_,_,_,durable⟩ := Successor.installed (chain plan) s.store i e.candidate d diff
  exact ⟨inc,pos,durable⟩

theorem changed (diff : persist plan s i d ≠ s) :
    ∃ row, plan[i]? = some row ∧ anchored s row ∧
      (attempt plan s i row d).q.done ≠ s.store.q.done ∧
      persist plan s i d = ⟨attempt plan s i row d,build row⟩ := by
  unfold persist at diff ⊢
  cases h : plan[i]? with
  | none => rw [h] at diff; contradiction
  | some row =>
    rw [h] at diff
    dsimp only at diff ⊢
    split at diff
    · rename_i hi
      rw [ite_eq_left hi]
      simp at hi
      exact ⟨row,rfl,hi.1,hi.2,rfl⟩
    · contradiction

theorem refused (reason : i ≠ s.store.q.done ∨ ¬d) : persist plan s i d = s := by
  apply Classical.byContradiction
  intro diff
  obtain ⟨row,_,_,ne,_⟩ := changed plan s i d diff
  have h := position plan s i row d ne
  grind

theorem broken (atPos : plan[i]? = some e) (cont : ¬e.candidate.first)
    (bad : s.tree ≠ some e.previous) : persist plan s i d = s := by
  have no : ¬anchored s e := fun h => bad (((connected s e).mp h).resolve_left cont)
  simp [persist,atPos,no]

theorem installed (atPos : plan[i]? = some e) (diff : persist plan s i d ≠ s)
    (data : Cells.Inverse.Bytes e.evidence.data) :
    (e.candidate.first ∨ s.tree = some e.previous) ∧
    ∃ t, (persist plan s i d).tree = some t ∧ build e = some t ∧
      (persist plan s i d).store.ledger.root = (root t).hash := by
  obtain ⟨row,k,a,ne,eq⟩ := changed plan s i d diff
  rw [atPos] at k
  obtain rfl := Option.some.inj k
  have h : attempt plan s i e d ≠ s.store := fun q => ne (congrArg (·.q.done) q)
  obtain ⟨t,b,_,_,pub⟩ := Rebind.installed _ _ _ _ _ _ _ _ _ data h
  rw [eq]
  exact ⟨(connected s e).mp a,t,b,b,pub⟩

theorem kept (origin : Nat) (ok : valid plan origin s) : valid plan origin (persist plan s i d) := by
  by_cases h : persist plan s i d = s
  · rwa [h]
  obtain ⟨row,k,_,ne,eq⟩ := changed plan s i d h
  obtain ⟨inc,pos,_⟩ := position plan s i row d ne
  rw [eq]
  refine ⟨Rebind.preserved _ _ _ _ _ _ _ _ _ origin ok.1,?_⟩
  dsimp only
  rw [inc,expected,←pos,k]
  rfl

theorem enqueued (atPos : plan[i]? = some e) (ok : s.store.q.box.valid)
    (diff : persist plan s i d ≠ s) :
    let u := (persist plan s i d).store
    u.ledger = extend s.store.ledger e.candidate ∧ u.q.box.claimed = s.store.q.box.claimed ∧
      u.q.box.pending = s.store.q.box.pending ++ (evaluate e.candidate).sent := by
  obtain ⟨row,k,_,ne,eq⟩ := changed plan s i d diff
  rw [atPos] at k
  obtain rfl := Option.some.inj k
  rw [eq,(entered plan s i e d ne).1]
  rw [(entered plan s i e d ne).1] at ne
  exact Successor.committed _ _ _ _ _ ok (fun h => ne (congrArg (·.q.done) h))

inductive Action where
  | store (i : Nat) (durable : Bool)
  | acknowledge (i message : Nat) (durable : Bool)

def update : Action → Image
  | .store p durable => persist plan s p durable
  | .acknowledge p msg durable =>
    ⟨Successor.step (chain plan) s.store (.ack p msg durable),s.tree⟩

def finish (xs : List Action) := xs.foldl (update plan) s
def empty (origin : Nat) : Image := ⟨initial origin,none⟩

theorem ack (msg : Nat) :
    let v := update plan s (.acknowledge i msg d)
    v.tree = s.tree ∧ v.store.ledger = s.store.ledger ∧ v.store.q.done = s.store.q.done :=
  ⟨rfl,rfl,rfl⟩

theorem unchanged (msg : Nat)
    (bad : i ≠ s.store.q.box.claimed.length ∨ s.store.q.box.published[i]? ≠ some msg ∨ ¬d) :
    update plan s (.acknowledge i msg d) = s := by
  simp [update,Successor.refusedAck _ _ _ _ _ bad]

theorem safe (origin : Nat) (ok : valid plan origin s) (xs : List Action) :
    valid plan origin (finish plan s xs) := by
  induction xs generalizing s with
  | nil => exact ok
  | cons a xs ih =>
    apply ih (update plan s a)
    cases a with
    | store j u => exact kept plan s j u origin ok
    | acknowledge j m u => exact ⟨Successor.safeStep _ _ _ ok.1 (.ack j m u),ok.2⟩

theorem start (origin : Nat) (xs : List Action) :
    valid plan origin (finish plan (empty origin) xs) :=
  safe plan _ origin ⟨Successor.start _ origin [],rfl⟩ xs

theorem progress (xs : List Action) :
    s.store.q.done ≤ (finish plan s xs).store.q.done := by
  induction xs generalizing s with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    refine Nat.le_trans ?_ (ih (update plan s a))
    cases a with
    | acknowledge => exact Nat.le_refl _
    | store j u =>
      rw [update]
      by_cases h : persist plan s j u = s
      · rw [h];exact Nat.le_refl _
      obtain ⟨row,_,_,ne,eq⟩ := changed plan s j u h
      rw [eq]
      dsimp only
      rw [(position plan s j row u ne).1]
      omega

theorem once (xs : List Action) (durable : Bool) (diff : persist plan s i d ≠ s) :
    let t := finish plan (persist plan s i d) xs
    persist plan t i durable = t := by
  obtain ⟨row,_,_,ne,eq⟩ := changed plan s i d diff
  obtain ⟨inc,pos,_⟩ := position plan s i row d ne
  have h := progress plan (persist plan s i d) xs
  have k : (persist plan s i d).store.q.done = s.store.q.done+1 := by rw [eq];exact inc
  exact refused _ _ _ _ (Or.inl (by omega))

def restore (origin count sent : Nat) : Image :=
  ⟨Successor.restore (chain plan) origin count sent,expected plan count⟩

theorem restored (origin : Nat) (ok : valid plan origin s) :
    restore plan origin s.store.q.done s.store.q.box.claimed.length = s := by
  simp [restore,Successor.restored _ _ _ ok.1,←ok.2]

theorem restart (origin : Nat) (xs ys : List Action) :
    let t := finish plan (empty origin) xs
    finish plan (restore plan origin t.store.q.done t.store.q.box.claimed.length) ys =
      finish plan (empty origin) (xs++ys) := by
  dsimp only
  rw [restored _ _ _ (start _ _ xs)]
  exact List.foldl_append.symm

theorem functional (origin : Nat) (xs ys : List Action)
    (blocks : (finish plan (empty origin) xs).store.q.done =
      (finish plan (empty origin) ys).store.q.done)
    (acks : (finish plan (empty origin) xs).store.q.box.claimed.length =
      (finish plan (empty origin) ys).store.q.box.claimed.length) :
    finish plan (empty origin) xs = finish plan (empty origin) ys := by
  exact (restored plan _ _ (start plan origin xs)).symm.trans
    (by rw [blocks,acks,restored plan _ _ (start plan origin ys)])

def bytes (plan : Plan) :=
  ∀ (j : Nat) (row : Entry), plan[j]? = some row → Cells.Inverse.Bytes row.evidence.data

def present (s : Image) :=
  (s.store.q.done = 0 ∧ s.tree = none) ∨
    (0 < s.store.q.done ∧ ∃ t, s.tree = some t ∧ s.store.ledger.root = (root t).hash)

theorem visible (ok : bytes plan) (h : present s) : present (persist plan s i d) := by
  by_cases diff : persist plan s i d = s
  · rwa [diff]
  obtain ⟨row,k,_,ne,eq⟩ := changed plan s i d diff
  obtain ⟨_,t,v,_,u⟩ := installed plan s i row d k diff (ok i row k)
  refine Or.inr ⟨?_,t,v,u⟩
  rw [eq]
  dsimp only
  rw [(position plan s i row d ne).1]
  omega

theorem exposedRoot (ok : bytes plan) (h : present s) (xs : List Action) :
    present (finish plan s xs) := by
  induction xs generalizing s with
  | nil => exact h
  | cons a xs ih =>
    apply ih (update plan s a)
    cases a with
    | store j u => exact visible _ _ _ _ ok h
    | acknowledge => exact h

theorem resumed (ok : bytes plan) (origin : Nat) (xs : List Action) :
    let s := finish plan (empty origin) xs
    present (restore plan origin s.store.q.done s.store.q.box.claimed.length) := by
  dsimp only
  rw [restored _ _ _ (start _ _ xs)]
  exact exposedRoot _ _ ok (Or.inl ⟨rfl,rfl⟩) xs

theorem partition (origin : Nat) (xs : List Action) :
    let t := (finish plan (empty origin) xs).store
    t.ledger.applied ++ ((chain plan).drop t.q.done).flatMap ids = (chain plan).flatMap ids ∧
    t.ledger.fees + (((chain plan).drop t.q.done).map charge).sum = ((chain plan).map charge).sum ∧
    t.q.box.claimed ++ t.q.box.pending ++ ((chain plan).drop t.q.done).flatMap messages =
      (chain plan).flatMap messages := by
  let t := (finish plan (empty origin) xs).store
  have h : Successor.valid (chain plan) origin t := (start plan origin xs).1
  have ⟨a,b⟩ := effects (initial origin).ledger ((chain plan).take t.q.done)
  dsimp only
  rw [h.2,a,b,h.1.2.1,h.1.2.2]
  simp [t,initial,← List.sum_append,← List.flatMap_append]

end History
#print axioms History.identical
#print axioms History.identicalChildren
#print axioms History.connected
#print axioms History.entered
#print axioms History.position
#print axioms History.changed
#print axioms History.refused
#print axioms History.broken
#print axioms History.installed
#print axioms History.kept
#print axioms History.enqueued
#print axioms History.ack
#print axioms History.unchanged
#print axioms History.safe
#print axioms History.start
#print axioms History.progress
#print axioms History.once
#print axioms History.restored
#print axioms History.restart
#print axioms History.functional
#print axioms History.visible
#print axioms History.exposedRoot
#print axioms History.resumed
#print axioms History.partition

namespace Refusal
open RootUpdate

structure Transaction where
  available : Bool
  timestamp : Nat
  lt : Nat
  observed : Nat
  executed : Nat

structure Input where
  known : List Root
  needed : List Root
  previous : Nat
  before : Nat
  master : Nat
  declared : Nat
  actual : Nat
  history : Bool
  timestamp : Nat
  start : Nat
  transactions : List Transaction

def missing (x : Input) := x.needed.filter fun r => !x.known.contains r

def masterOK (x : Input) := x.master == 0 || (x.master == 2 && x.declared == x.actual)

def inspect (x : Input) (t : Transaction) : Nat :=
  if !t.available then 7
  else if t.timestamp != x.timestamp || t.lt - t.lt % 1000000 != x.start then 4
  else if t.observed != t.executed then 3 else 0

def scan (x : Input) : List Transaction → Nat
  | [] => 0
  | t::ts => if inspect x t = 0 then scan x ts else inspect x t

def reason (x : Input) : Nat :=
  if !(missing x).isEmpty then 1
  else if x.previous != x.before then 2
  else if !masterOK x then 6
  else if !x.history then 5
  else scan x x.transactions

variable (x : Input) (t : Transaction) (ts : List Transaction)

theorem absent (r : Root) : r ∈ missing x ↔ r ∈ x.needed ∧ r ∉ x.known := by
  simp [missing]

theorem covered : missing x = [] ↔ x.needed ⊆ x.known := by
  constructor
  · intro empty r h
    apply Classical.byContradiction; intro no
    have bad := (absent x r).mpr ⟨h,no⟩
    simp [empty] at bad
  · intro ok
    cases h : missing x with
    | nil => rfl
    | cons r rs =>
      obtain ⟨m,n⟩ := (absent x r).mp (by simp [h])
      exact False.elim (n (ok m))

theorem rebuilt (p a b : Rebind.Tree) (old : List Rebind.Tree)
    (bound : Rebind.bindOld p a = some old)
    (need : x.needed = Rebind.exposed b) (known : Rebind.exposed a ⊆ x.known)
    (ok : (Rebind.apply p a b).isSome) : missing x = [] := by
  rw [covered,need]
  exact List.Subset.trans ((Rebind.exactScope bound).mp ok) known

theorem accepted :
    inspect x t = 0 ↔ t.available ∧ t.timestamp = x.timestamp ∧
      t.lt - t.lt % 1000000 = x.start ∧ t.observed = t.executed := by
  simp [inspect]
  grind

theorem pruned (h : ¬t.available) : inspect x t = 7 := by simp [inspect,h]

theorem wrongTime (h : t.available) (bad : t.timestamp ≠ x.timestamp ∨
    t.lt - t.lt % 1000000 ≠ x.start) : inspect x t = 4 := by
  simp [inspect,h,bad]

theorem mismatch (h : t.available) (eq : t.timestamp = x.timestamp)
    (aligned : t.lt - t.lt % 1000000 = x.start) (diff : t.observed ≠ t.executed) :
    inspect x t = 3 := by simp [inspect,h,eq,aligned,diff]

theorem through : scan x ts = 0 ↔ ∀ tx ∈ ts, inspect x tx = 0 := by
  induction ts with
  | nil => simp [scan]
  | cons y ys ih => by_cases e : inspect x y = 0 <;> simp [scan,e,ih]

theorem append (us : List Transaction) :
    scan x (ts++us) = if scan x ts = 0 then scan x us else scan x ts := by
  induction ts with
  | nil => simp [scan]
  | cons y ys ih => by_cases e : inspect x y = 0 <;> simp [scan,e,ih]

theorem first (us : List Transaction) (prior : scan x ts = 0) (bad : inspect x t ≠ 0) :
    scan x (ts++t::us) = inspect x t := by rw [append];simp [prior,scan,bad]

theorem rejectedUpdate : reason x = 1 ↔ ¬ x.needed ⊆ x.known := by
  have h : scan x x.transactions ≠ 1 := by
    generalize x.transactions = ts
    induction ts with
    | nil => simp [scan]
    | cons t ts ih => simp [scan,inspect];grind
  simp [reason,covered]
  grind

theorem rejectedPrevious (ok : x.needed ⊆ x.known) (bad : x.previous ≠ x.before) :
    reason x = 2 := by simp [reason,(covered x).mpr ok,bad]

theorem rejectedMaster (ok : x.needed ⊆ x.known) (link : x.previous = x.before)
    (bad : ¬masterOK x) : reason x = 6 := by simp [reason,(covered x).mpr ok,link,bad]

theorem rejectedHistory (ok : x.needed ⊆ x.known) (link : x.previous = x.before)
    (m : masterOK x) (bad : ¬x.history) : reason x = 5 := by
  simp [reason,(covered x).mpr ok,link,m,bad]

theorem conditions :
    reason x = 0 ↔ x.needed ⊆ x.known ∧ x.previous = x.before ∧ masterOK x ∧
      x.history ∧ ∀ tx ∈ x.transactions, inspect x tx = 0 := by
  simp [reason,covered,←through]
  grind

def submit (plan : History.Plan) (s : History.Image) (i : Nat) (d : Bool) :=
  if reason x = 0 then History.persist plan s i d else s

variable (plan : History.Plan) (s : History.Image) (i : Nat) (d : Bool)

theorem refused (bad : reason x ≠ 0) : submit x plan s i d = s := by simp [submit,bad]

theorem kept (origin : Nat) (h : History.valid plan origin s) :
    History.valid plan origin (submit x plan s i d) := by
  unfold submit
  split
  · exact History.kept _ _ _ _ _ h
  · exact h

theorem retry (bad : reason x ≠ 0) (rest : List History.Action) :
    History.finish plan (submit x plan s i d) rest = History.finish plan s rest := by
  rw [refused _ _ _ _ _ bad]

end Refusal
#print axioms Refusal.absent
#print axioms Refusal.covered
#print axioms Refusal.rebuilt
#print axioms Refusal.accepted
#print axioms Refusal.pruned
#print axioms Refusal.wrongTime
#print axioms Refusal.mismatch
#print axioms Refusal.through
#print axioms Refusal.append
#print axioms Refusal.first
#print axioms Refusal.rejectedUpdate
#print axioms Refusal.rejectedPrevious
#print axioms Refusal.rejectedMaster
#print axioms Refusal.rejectedHistory
#print axioms Refusal.conditions
#print axioms Refusal.refused
#print axioms Refusal.kept
#print axioms Refusal.retry

namespace Lease

-- One shared dependency. Index g denotes generation g+1. Absent slots below
-- high were released. Some false protects before custody, some true after it.
structure Ledger where
  high : Nat
  owner : Nat → Option Bool

structure State where
  disk : Ledger
  blocked : Bool

inductive Op where
  | allocate | custody | release
  deriving DecidableEq

structure Request where
  op : Op
  pos : Nat
  admitted : Bool
  result : Recovery.Close.Result

inductive Action where
  | write (r : Request)
  | reopen

def valid (limit : Nat) (s : State) :=
  s.disk.high ≤ limit ∧ ∀ g, s.disk.owner g ≠ none → g < s.disk.high

-- Eligibility here concerns this ledger only. Other GC gates are external.
def clear (s : State) := s.blocked = false ∧ ∀ g, s.disk.owner g = none

-- The caller supplies the lock, exact identity, veto, capacity and budget
-- decisions. Duplicate begin returns the old generation without a new write.
def enabled (limit : Nat) (s : State) (r : Request) : Bool :=
  !s.blocked && r.admitted &&
    if r.op = .allocate then r.pos == s.disk.high && decide (s.disk.high < limit)
    else (s.disk.owner r.pos).isSome

def value : Op → Option Bool
  | .allocate => some false
  | .custody => some true
  | .release => none

def install (d : Ledger) (r : Request) : Ledger :=
  ⟨if r.op = .allocate then d.high+1 else d.high,
   fun g => if g = r.pos then value r.op else d.owner g⟩

-- Missed and stored represent both possible disk images after a failed sync.
-- Reopen means a successful cold validation of the surviving image.
def step (limit : Nat) (s : State) : Action → State
  | .reopen => {s with blocked := false}
  | .write r =>
    if enabled limit s r then
      ⟨if r.result = .missed then s.disk else install s.disk r,r.result != .ok⟩
    else s

def run (limit : Nat) := List.foldl (step limit)

def event (s : State) : Action → Recovery.Event
  | .reopen => ⟨0,false,false⟩
  | .write r => ⟨r.pos,!s.blocked && r.admitted && r.op == .allocate,r.result != .missed⟩

variable {limit : Nat} {s : State} {r : Request} {g : Nat}

theorem projected (n : Nat) (t : State) (a : Action) :
    (step n t a).disk.high = Recovery.advance n t.disk.high (event t a) := by
  cases a with
  | reopen => simp [step,Recovery.advance,event]
  | write q =>
    simp [step,Recovery.advance,event,enabled,install]
    split <;> split <;> simp_all <;> grind

theorem monotone (n : Nat) (t : State) (a : Action) :
    t.disk.high ≤ (step n t a).disk.high := by
  rw [projected]
  have := Recovery.single n t.disk.high (event t a)
  omega

theorem refuses (h : enabled limit s r = false) : step limit s (.write r) = s := by
  simp [step,h]

theorem blocked (h : s.blocked) (n : Nat) (q : Request) : step n s (.write q) = s := by
  apply refuses
  simp [enabled,h]

theorem veto (h : r.admitted = false) (n : Nat) (t : State) : step n t (.write r) = t := by
  apply refuses
  simp [enabled,h]

theorem exhausted (h : limit ≤ s.disk.high) (a : r.op = .allocate) :
    step limit s (.write r) = s := by
  apply refuses
  simp [enabled,a,Nat.not_lt.mpr h]

theorem uncertain (h : enabled limit s r) (e : r.result ≠ .ok) :
    (step limit s (.write r)).blocked = true ∧ ¬clear (step limit s (.write r)) := by
  simp [step,h,clear,e]

theorem cold (h : enabled limit s r) :
    step limit (step limit s (.write r)) .reopen =
      ⟨if r.result = .missed then s.disk else install s.disk r,false⟩ := by
  simp [step,h]

theorem persisted (h : enabled limit s r) (e : r.result ≠ .missed) :
    (step limit s (.write r)).disk.owner r.pos = value r.op := by
  simp [step,h,e,install]

theorem other (h : g ≠ r.pos) (n : Nat) (t : State) :
    (step n t (.write r)).disk.owner g = t.disk.owner g := by
  simp [step]
  split
  · split <;> simp [install,h]
  · rfl

theorem shared (h : g ≠ r.pos) (a : s.disk.owner g ≠ none) (n : Nat) :
    ¬ clear (step n s (.write r)) := by
  intro c
  exact a ((other h n s).symm.trans (c.2 g))

theorem last (h : enabled limit s r) (op : r.op = .release) (e : r.result = .ok) :
    clear (step limit s (.write r)) ↔ ∀ i, i ≠ r.pos → s.disk.owner i = none := by
  simp [step,h,op,e,clear,install,value]

theorem preserved (h : valid limit s) (a : Action) : valid limit (step limit s a) := by
  cases a with
  | reopen => exact h
  | write q =>
    simp only [step]
    split
    · rename_i ok
      split
      · exact h
      · simp [enabled] at ok
        unfold valid at *
        simp [install]
        grind [Option.isSome]
    · exact h

theorem bounds (h : valid limit s) (xs : List Action) :
    valid limit (run limit s xs) ∧ s.disk.high ≤ (run limit s xs).disk.high := by
  induction xs generalizing s with
  | nil => exact ⟨h,Nat.le_refl _⟩
  | cons a rest ih =>
    have next := ih (preserved h a)
    exact ⟨next.1,Nat.le_trans (monotone limit s a) next.2⟩

theorem retired (old : g < s.disk.high) (gone : s.disk.owner g = none) (a : Action) (n : Nat) :
    (step n s a).disk.owner g = none := by
  cases a with
  | reopen => exact gone
  | write q =>
    by_cases eq : g = q.pos
    · have off : enabled n s q = false := by
        subst g
        simp [enabled,gone,Nat.ne_of_lt old]
      rw [refuses off]
      exact gone
    · exact (other eq n s).trans gone

theorem neverReused (old : g < s.disk.high) (gone : s.disk.owner g = none)
    (n : Nat) (xs : List Action) : (run n s xs).disk.owner g = none := by
  induction xs generalizing s with
  | nil => exact gone
  | cons a rest ih =>
    exact ih (Nat.lt_of_lt_of_le old (monotone n s a)) (retired old gone a n)

theorem staleRelease (ok : valid limit s) (h : enabled limit s r) (op : r.op = .release)
    (e : r.result ≠ .missed) (xs : List Action) (q : Request) (same : q.pos = r.pos)
    (del : q.op = .release) :
    let t := run limit (step limit s (.write r)) xs
    step limit t (.write q) = t := by
  have active : s.disk.owner r.pos ≠ none := by
    simp [enabled,op] at h
    grind
  have old := Nat.lt_of_lt_of_le (ok.2 _ active) (monotone limit s (.write r))
  have gone := persisted h e
  rw [op,value] at gone
  have forever := neverReused old gone limit xs
  apply refuses
  simp [enabled,same,del,forever]

theorem protecting (h : enabled limit s r) (op : r.op = .allocate) (e : r.result = .ok) :
    (step limit s (.write r)).disk.owner r.pos = some false ∧
    (step limit s (.write r)).disk.high = r.pos + 1 := by
  simp [step,h,e,install,op,value]
  simp [enabled,op] at h
  grind

theorem held (h : enabled limit s r) (op : r.op = .custody) (e : r.result = .ok) :
    (step limit s (.write r)).disk.owner r.pos = some true ∧
    (step limit s (.write r)).disk.high = s.disk.high := by
  simp [step,h,e,install,op,value]

theorem noWrite (h : r.result = .missed) (n : Nat) (t : State) :
    (step n t (.write r)).disk = t.disk := by
  simp [step,h]
  split <;> rfl

theorem stored (h : enabled limit s r) (e : r.result = .stored) :
    step limit (step limit s (.write r)) .reopen = ⟨install s.disk r,false⟩ := by
  simp [cold h,e]

def events (n : Nat) (t : State) : List Action → List Recovery.Event
  | [] => []
  | a :: rest => event t a :: events n (step n t a) rest

theorem whole (n : Nat) (t : State) (xs : List Action) :
    (run n t xs).disk.high = Recovery.run n t.disk.high (events n t xs) := by
  induction xs generalizing t with
  | nil => rfl
  | cons a rest ih =>
    change (run n (step n t a) rest).disk.high =
      Recovery.run n (Recovery.advance n t.disk.high (event t a)) (events n (step n t a) rest)
    rw [ih,projected]

theorem fresh (b : s.blocked = false) (h : r.admitted) (op : r.op = .allocate)
    (same : r.pos = s.disk.high) (room : s.disk.high < limit) :
    enabled limit s r = true := by
  simp [enabled,b,h,op,same,room]

theorem allocated (b : s.blocked = false) (h : r.admitted) (op : r.op ≠ .allocate)
    (n : Nat) : enabled n s r = true ↔ s.disk.owner r.pos ≠ none := by
  cases e : s.disk.owner r.pos <;> simp [enabled,b,h,op,e]

theorem reopened (n : Nat) (t : State) :
    clear (step n t .reopen) ↔ ∀ g, t.disk.owner g = none := by
  simp [step,clear]

end Lease
#print axioms Lease.projected
#print axioms Lease.monotone
#print axioms Lease.refuses
#print axioms Lease.blocked
#print axioms Lease.veto
#print axioms Lease.exhausted
#print axioms Lease.uncertain
#print axioms Lease.cold
#print axioms Lease.persisted
#print axioms Lease.other
#print axioms Lease.shared
#print axioms Lease.last
#print axioms Lease.preserved
#print axioms Lease.bounds
#print axioms Lease.retired
#print axioms Lease.neverReused
#print axioms Lease.staleRelease
#print axioms Lease.protecting
#print axioms Lease.held
#print axioms Lease.noWrite
#print axioms Lease.stored
#print axioms Lease.whole
#print axioms Lease.fresh
#print axioms Lease.allocated
#print axioms Lease.reopened

namespace Cleanup

-- One retired namespace, one matching close and one dependency lease.
-- The five boundaries are B0, B1, B1', B2 and B3. The manager's final
-- deletion of the cleanup journal and candidate claim are a separate batch.
inductive Gate where
  | ready | confirm (before : Nat) | poisoned
  deriving DecidableEq

structure State where
  pos : Nat
  gate : Gate
  deriving DecidableEq

structure Request where
  pos : Nat
  admitted : Bool
  result : Recovery.Close.Result

inductive Action where
  | write (q : Request)
  | sync (observed : Nat) (accepted : Bool)
  | reopen

-- Directory removal has no journal sync of its own. Advance there only
-- when absence has been confirmed. Otherwise the old position can retry.
def linked (s : State) (q : Request) :=
  s.gate == .ready && q.admitted && (q.pos != 1 || q.result == .ok)

def event (s : State) : Action → Recovery.Event
  | .write q => ⟨q.pos,linked s q,q.result != .missed⟩
  | _ => ⟨0,false,false⟩

def fence (q : Request) : Gate :=
  if q.result = .ok then .ready
  else if q.pos = 4 then .poisoned else .confirm q.pos

-- Admission includes ownership, custody, drain and floor checks. A sync
-- supplies equality of the full record plus a successful synced rewrite.
-- Cold recovery supplies a validated disk image and resets volatile gates.
def step (s : State) : Action → State
  | .reopen => ⟨s.pos,.ready⟩
  | .sync observed accepted =>
    match s.gate with
    | .confirm p =>
      if accepted ∧ observed = s.pos ∧ (observed = p ∨ observed = p+1) then
        ⟨s.pos,.ready⟩ else s
    | _ => s
  | .write q =>
    if linked s q ∧ q.pos = s.pos ∧ s.pos < 5 then
      ⟨if q.result = .missed then s.pos else s.pos+1, fence q⟩
    else s

def run := List.foldl step

def valid (s : State) :=
  s.pos ≤ 5 ∧ match s.gate with
    | .ready => True
    | .confirm p => (p = 0 ∨ p = 2 ∨ p = 3) ∧ (s.pos = p ∨ s.pos = p+1)
    | .poisoned => s.pos = 4 ∨ s.pos = 5

inductive Record where
  | pending | deleting | deleted | releasing
  deriving DecidableEq

def journal (s : State) : Record :=
  if s.pos = 0 then .pending
  else if s.pos < 3 then .deleting
  else if s.pos = 3 then .deleted else .releasing

def directory (s : State) := decide (s.pos < 2)
def close (s : State) := decide (s.pos < 4)
def custody (s : State) := decide (s.pos < 5)
def finished (s : State) := s.pos == 5 && s.gate == .ready

theorem projection (s : State) (a : Action) :
    (step s a).pos = Recovery.advance 5 s.pos (event s a) := by
  cases a with
  | reopen => simp [step,event,Recovery.advance]
  | sync i b =>
    simp [step,event,Recovery.advance]
    split <;> try rfl
    split <;> rfl
  | write q =>
    simp [step,event,Recovery.advance]
    split <;> split <;> grind

theorem monotone (s : State) (a : Action) : s.pos ≤ (step s a).pos := by
  rw [projection]
  have := Recovery.single 5 s.pos (event s a)
  omega

theorem preserved (s : State) (h : valid s) (a : Action) : valid (step s a) := by
  cases a with
  | reopen => exact ⟨h.1,trivial⟩
  | sync i b =>
    simp only [step]
    split
    · split
      · exact ⟨h.1,trivial⟩
      · exact h
    · exact h
  | write q =>
    simp only [step]
    split
    · rename_i w
      simp [linked] at w
      simp [valid,fence]
      grind
    · exact h

theorem bounds (s : State) (xs : List Action) (h : valid s) :
    valid (run s xs) ∧ s.pos ≤ (run s xs).pos := by
  induction xs generalizing s with
  | nil => exact ⟨h,Nat.le_refl _⟩
  | cons a rest ih =>
    have t := ih _ (preserved s h a)
    exact ⟨t.1,Nat.le_trans (monotone s a) t.2⟩

theorem veto (s : State) (q : Request) (no : q.admitted = false) :
    step s (.write q) = s := by simp [step,linked,no]

theorem blocked (s : State) (q : Request) (stop : s.gate ≠ .ready) :
    step s (.write q) = s := by simp [step,linked,stop]

theorem stale (s : State) (q : Request) (old : q.pos < s.pos) :
    step s (.write q) = s := by simp [step,Nat.ne_of_lt old]

theorem once (s : State) (q r : Request) (xs : List Action) (h : valid s)
    (moved : (step s (.write q)).pos ≠ s.pos) (same : r.pos = q.pos) :
    let t := run (step s (.write q)) xs
    step t (.write r) = t := by
  have inc := ((Recovery.single 5 s.pos (event s (.write q))).resolve_left
    (by rwa [← projection])).2.1
  have later := (bounds _ xs (preserved s h (.write q))).2
  have early := monotone s (.write q)
  change s.pos = q.pos at inc
  apply stale
  omega

theorem syncOnly (s : State) (p i : Nat) (b : Bool) (h : s.gate = .confirm p) :
    (step s (.sync i b)).gate = .ready ↔ b ∧ i = s.pos ∧ (i = p ∨ i = p+1) := by
  simp [step,h]
  split <;> grind

theorem poisoned (s : State) (i : Nat) (b : Bool) (h : s.gate = .poisoned) :
    step s (.sync i b) = s := by simp [step,h]

theorem reopened (s : State) :
    (step s .reopen).pos = s.pos ∧ (step s .reopen).gate = .ready := by
  exact ⟨rfl,rfl⟩

theorem ordering (s : State) :
    (directory s → close s) ∧ (close s → custody s) ∧
    (journal s = .releasing ↔ close s = false) ∧
    (journal s = .deleted → directory s = false ∧ close s) := by
  simp [directory,close,custody,journal]
  grind

theorem completed (s : State) (done : finished s) (xs : List Action) :
    run s xs = s ∧ journal s = .releasing ∧ !directory s ∧ !close s ∧ !custody s := by
  simp [finished] at done
  have stable (a : Action) : step s a = s := by
    cases s; cases a <;> simp_all [step]
  refine ⟨?_,by simp [journal,directory,close,custody,done]⟩
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [run,stable] using ih

-- Project the B2 close removal and B3 custody release, including failures.
def closeState (s : State) : Recovery.Close.State :=
  ⟨Recovery.Close.layout (if close s then 2 else 3),s.gate == .confirm 3⟩

def leaseState (s : State) : Lease.State :=
  ⟨⟨1,fun g => if g = 0 ∧ custody s then some true else none⟩,s.gate == .poisoned⟩

theorem releaseClose (b : Bool) (e : Recovery.Close.Result) :
    closeState (step ⟨3,.ready⟩ (.write ⟨3,b,e⟩)) =
      Recovery.Close.step (closeState ⟨3,.ready⟩) (.write ⟨2,b,e⟩) := by
  cases b <;> cases e <;> rfl

theorem releaseLease (b : Bool) (e : Recovery.Close.Result) :
    leaseState (step ⟨4,.ready⟩ (.write ⟨4,b,e⟩)) =
      Lease.step 1 (leaseState ⟨4,.ready⟩) (.write ⟨.release,0,b,e⟩) := by
  cases b <;> cases e <;> simp [leaseState,step,linked,custody,fence,Lease.step,
    Lease.enabled,Lease.install,Lease.value]

  all_goals funext g; split <;> simp_all

theorem directoryProof (a : Bool) (e : Recovery.Close.Result) :
    let t := step ⟨1,.ready⟩ (.write ⟨1,a,e⟩)
    journal t = .deleting ∧ (directory t = false ↔ a ∧ e = .ok) := by
  cases a <;> cases e <;> decide

theorem uncertain (q : Request) (s : State) (ok : linked s q)
    (eq : q.pos = s.pos) (live : s.pos < 5) (failed : q.result ≠ .ok) :
    let t := step s (.write q)
    t.gate ≠ .ready ∧ (t.pos = s.pos ∨ t.pos = s.pos+1) := by
  simp [step,ok,eq,live,fence,failed]
  grind

theorem custodyUntilJournal (s : State) (x : Action) (present : close s) :
    custody (step s x) = true := by
  simp [close] at present
  have inc := Recovery.single 5 s.pos (event s x)
  rw [← projection] at inc
  simp [custody]
  omega

theorem cleanupOnly (s : State) (ok : valid s) (xs : List Action)
    (gone : close s = false) :
    journal (run s xs) = .releasing ∧ close (run s xs) = false := by
  have h := (bounds s xs ok).2
  have retained : close (run s xs) = false := by
    simp [close] at gone ⊢
    omega
  exact ⟨(ordering _).2.2.1.mpr retained,retained⟩

def retry : List Action :=
  .reopen :: (List.range 5).map (fun p => .write ⟨p,true,.ok⟩)

theorem restart (s : State) (ok : valid s) :
    run s retry = ⟨5,.ready⟩ := by
  obtain ⟨p,g⟩ := s
  have le : p ≤ 5 := ok.1
  have cases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem arbitraryCut (s : State) (h : valid s) (xs ys : List Action) :
    run s (xs ++ retry ++ ys) = ⟨5,.ready⟩ := by
  rw [show run s (xs ++ retry ++ ys) = run (run (run s xs) retry) ys by
    simp [run,List.foldl_append],restart _ (bounds _ _ h).1]
  exact (completed _ (by rfl) ys).1

theorem beforeB2 (s : State) (early : s.pos < 3) (x : Action) :
    close (step s x) = true := by
  have inc := Recovery.single 5 s.pos (event s x)
  rw [← projection] at inc
  simp [close]
  omega

theorem afterB2 (b : Bool) (e : Recovery.Close.Result) :
    let t := step ⟨3,.ready⟩ (.write ⟨3,b,e⟩)
    (journal t = .releasing ↔ b ∧ e ≠ .missed) ∧ custody t ∧
      (t.gate = .confirm 3 ↔ b ∧ e ≠ .ok) := by
  cases b <;> cases e <;> decide

theorem afterB3 (b : Bool) (e : Recovery.Close.Result) :
    let t := step ⟨4,.ready⟩ (.write ⟨4,b,e⟩)
    (custody t = false ↔ b ∧ e ≠ .missed) ∧
    (finished t ↔ b ∧ e = .ok) ∧
    (t.gate = .poisoned ↔ b ∧ e ≠ .ok) := by
  cases b <;> cases e <;> decide

theorem durableB3 (s : State) (ok : valid s) (xs : List Action) (gone : custody s = false) :
    finished (step (run s xs) .reopen) = true := by
  have h := bounds s xs ok
  have lim := h.1.1
  simp [custody] at gone
  simp [finished,step]
  omega

theorem closeSource :
    closeState ⟨3,.ready⟩ = ⟨⟨false,false,true,false⟩,false⟩ := rfl

theorem leaseSource :
    (leaseState ⟨4,.ready⟩).disk.owner 0 = some true ∧
    (leaseState ⟨4,.ready⟩).disk.high = 1 ∧
    (leaseState ⟨4,.ready⟩).blocked = false := by
  exact ⟨rfl,rfl,rfl⟩

theorem closingValid (s : State) : Recovery.Close.valid (closeState s) := by
  unfold closeState
  split <;> rfl

theorem leaseValid (s : State) : Lease.valid 1 (leaseState s) := by
  simp [Lease.valid,leaseState]

theorem releasedLedger (s : State) :
    Lease.clear (leaseState s) ↔ s.gate ≠ .poisoned ∧ custody s = false := by
  simp [Lease.clear,leaseState]

theorem stages (s : State) :
    (journal s = .pending ↔ s.pos = 0) ∧
    (journal s = .deleting ↔ s.pos = 1 ∨ s.pos = 2) ∧
    (journal s = .deleted ↔ s.pos = 3) ∧
    (journal s = .releasing ↔ 4 ≤ s.pos) := by
  simp [journal]
  grind

theorem marked (b : Bool) (e : Recovery.Close.Result) :
    let t := step ⟨0,.ready⟩ (.write ⟨0,b,e⟩)
    (journal t = .deleting ↔ b ∧ e ≠ .missed) ∧ directory t ∧
    (t.gate = .confirm 0 ↔ b ∧ e ≠ .ok) := by
  cases b <;> cases e <;> decide

theorem markedGone (b : Bool) (e : Recovery.Close.Result) :
    let t := step ⟨2,.ready⟩ (.write ⟨2,b,e⟩)
    (journal t = .deleted ↔ b ∧ e ≠ .missed) ∧ !directory t ∧ close t ∧
    (t.gate = .confirm 2 ↔ b ∧ e ≠ .ok) := by
  cases b <;> cases e <;> decide

end Cleanup
#print axioms Cleanup.projection
#print axioms Cleanup.monotone
#print axioms Cleanup.preserved
#print axioms Cleanup.bounds
#print axioms Cleanup.veto
#print axioms Cleanup.blocked
#print axioms Cleanup.stale
#print axioms Cleanup.once
#print axioms Cleanup.syncOnly
#print axioms Cleanup.poisoned
#print axioms Cleanup.reopened
#print axioms Cleanup.ordering
#print axioms Cleanup.completed
#print axioms Cleanup.releaseClose
#print axioms Cleanup.releaseLease
#print axioms Cleanup.directoryProof
#print axioms Cleanup.uncertain
#print axioms Cleanup.custodyUntilJournal
#print axioms Cleanup.cleanupOnly
#print axioms Cleanup.restart
#print axioms Cleanup.arbitraryCut
#print axioms Cleanup.beforeB2
#print axioms Cleanup.afterB2
#print axioms Cleanup.afterB3
#print axioms Cleanup.durableB3
#print axioms Cleanup.closeSource
#print axioms Cleanup.leaseSource
#print axioms Cleanup.closingValid
#print axioms Cleanup.leaseValid
#print axioms Cleanup.releasedLedger
#print axioms Cleanup.stages
#print axioms Cleanup.marked
#print axioms Cleanup.markedGone

namespace Outbound

-- Keep the size recorded in the previous state separate from a size
-- recovered by recounting its queue. Only the former relaxes the limit.
structure Counts where
  size : Nat
  pending : Nat
  hard : Nat
  old : Nat
  recorded : Bool
  next : Nat
  after : Nat
  limit : Nat

structure Route where
  processed : Bool
  own : Bool
  localDest : Bool

def foreign (r : Route) := !r.processed && !r.own && !r.localDest
def full (c : Counts) := decide (c.hard ≤ c.size + c.pending)
def capacity (c : Counts) := max c.hard (if c.recorded then c.old else 0)
def excess (c : Counts) := decide (capacity c < c.next)
def progress (c : Counts) := c.recorded && (decide (c.old ≤ c.limit) || decide (c.after ≤ c.limit))
def hold (c : Counts) (r : Route) := foreign r && full c
def cleanup (removed : Bool) (tag : Nat) := removed && (tag == 12 || tag == 13)

theorem saturated (c : Counts) (top : Nat) (h : c.hard ≤ top) :
    full c = decide (c.hard ≤ min top (c.size + c.pending)) := by
  simp [full]; omega

theorem overflowGuard (c : Counts) (top : Nat) (h : c.hard ≤ top) (size : c.size ≤ top) :
    full c = (decide (top - c.size < c.pending) || decide (c.hard ≤ (c.size + c.pending) % (top+1)))
      := by
  by_cases fits : c.size + c.pending < top+1
  · simp [full,Nat.mod_eq_of_lt fits]
    omega
  · have over : top - c.size < c.pending := by omega
    simp [full,over,show c.hard ≤ c.size + c.pending by omega]

theorem allowed (c : Counts) : excess c = false ↔
    c.next ≤ c.hard ∨ (c.recorded ∧ c.next ≤ c.old) := by
  unfold excess capacity
  cases c.recorded <;> simp <;> omega

theorem recovered (c : Counts) (missing : c.recorded = false) :
    (excess c ↔ c.hard < c.next) ∧ progress c = false := by
  simp [excess,capacity,progress,missing]

theorem merge (c : Counts) (present : c.recorded) (over : c.hard < c.old) :
    excess c = false ↔ c.next ≤ c.old := by
  rw [allowed]
  simp [present]
  omega

theorem dispatch (c : Counts) (known : c.recorded) (order : c.after ≤ c.old) :
    progress c ↔ c.after ≤ c.limit := by
  simp [progress,known]
  omega

theorem snapshot (c : Counts) (n : Nat) :
    progress {c with next := n} = progress c := rfl

theorem regrowth (c : Counts) (known : c.recorded)
    (cleaned : c.after ≤ c.limit) (later : c.limit < c.next) :
    progress c ∧ c.after < c.next := by
  simp [progress,known,cleaned]
  omega

theorem normalized (removed : Bool) (tag : Nat)
    (kind : tag = 12 ∨ tag = 13 ∨ tag = 4 ∨ tag = 7) :
    cleanup removed tag = (removed && (if tag = 12 ∨ tag = 13 then 6 else tag) == 6) := by
  rcases kind with rfl|rfl|rfl|rfl <;> rfl

theorem later (removed : Bool) : cleanup removed 4 = false ∧ cleanup removed 7 = false := by
  simp [cleanup]

def subtract (old : Nat) (events : List (Bool × Nat)) : Option Nat :=
  let n := (events.filter (fun e => cleanup e.1 e.2)).length
  if n ≤ old then some (old-n) else none

theorem remaining (old n : Nat) (events : List (Bool × Nat)) :
    subtract old events = some n ↔ n + (events.filter (fun e => cleanup e.1 e.2)).length = old := by
  simp only [subtract]
  split <;> simp <;> omega

theorem underflow (old : Nat) (events : List (Bool × Nat)) :
    subtract old events = none ↔ old < (events.filter (fun e => cleanup e.1 e.2)).length := by
  simp [subtract]

theorem keepSlot (c : Counts) (r : Route) (grow : foreign r) (go : hold c r = false) :
    c.size + 1 + c.pending ≤ c.hard := by
  simp [hold,grow,full] at go
  omega

theorem localPass (c : Counts) (r : Route) (pass : r.processed ∨ r.own ∨ r.localDest) :
    hold c r = false := by
  rcases pass with h|h|h <;> simp [hold,foreign,h]

-- Scan an ordered list of candidate routes. The cursor counts entries
-- visited, including skips. A postponed transit leaves the suffix intact.
def bump (c : Counts) (r : Route) := {c with size := c.size + (foreign r).toNat}

def take (c : Counts) : List Route → Nat
  | [] => 0
  | r::rs => if hold c r then 0 else 1 + take (bump c r) rs

def applyPrefix (c : Counts) (rs : List Route) := (rs.take (take c rs)).foldl bump c

theorem stop (c : Counts) (r : Route) (rs : List Route) (pause : hold c r) :
    take c (r::rs) = 0 ∧ applyPrefix c (r::rs) = c := by
  simp [take,pause,applyPrefix]

theorem moved (c : Counts) (r : Route) (rs : List Route) (go : hold c r = false) :
    applyPrefix c (r::rs) = applyPrefix (bump c r) rs := by
  simp [applyPrefix,take,go,Nat.add_comm 1]

theorem length (c : Counts) (rs : List Route) : take c rs ≤ rs.length := by
  induction rs generalizing c with
  | nil => simp [take]
  | cons r rs ih => have := ih (bump c r);rw [take,List.length_cons];split <;> omega

theorem consumed (c : Counts) (rs : List Route) :
    (rs.foldl bump c).size = c.size + (rs.filter foreign).length := by
  induction rs generalizing c with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons,ih]
    cases h : foreign r <;> simp [bump,h] <;> omega

theorem reserved (c : Counts) (rs : List Route) :
    (applyPrefix c rs).size + c.pending ≤ max (c.size + c.pending) c.hard := by
  induction rs generalizing c with
  | nil => simp [applyPrefix];omega
  | cons r rs ih =>
    cases h : hold c r with
    | true => rw [(stop _ _ rs h).2];omega
    | false =>
      rw [moved _ _ _ h]
      have t := ih (bump c r)
      cases g : foreign r
      · simpa [bump,g] using t
      · have := keepSlot _ _ g h
        simp [bump,g] at t ⊢
        omega

theorem frontier (c : Counts) (rs : List Route) (r : Route) (tail : List Route)
    (h : rs.drop (take c rs) = r::tail) :
    hold (applyPrefix c rs) r = true := by
  induction rs generalizing c with
  | nil => simp at h
  | cons x xs ih =>
    cases pause : hold c x with
    | true =>
      simp [take,pause] at h
      rw [(stop _ _ _ pause).2,← h.1]
      exact pause
    | false =>
      rw [moved _ _ _ pause]
      exact ih _ (by simpa [take,pause,Nat.add_comm 1] using h)

theorem account (c : Counts) (rs : List Route) :
    (applyPrefix c rs).size = c.size + ((rs.take (take c rs)).filter foreign).length :=
  consumed _ _

theorem complete (c : Counts) (rs : List Route) (room : c.size + c.pending + rs.length ≤ c.hard) :
    take c rs = rs.length := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons] at room
    have go : hold c r = false := by
      simp [hold,full,show ¬ c.hard ≤ c.size + c.pending by omega]
    have spare : (bump c r).size + (bump c r).pending + rs.length ≤ (bump c r).hard := by
      cases g : foreign r <;> simp [bump,g] <;> omega
    simp [take,go,ih _ spare,Nat.add_comm]

theorem postponed (c : Counts) (rs : List Route) (r : Route) (tail : List Route)
    (h : rs.drop (take c rs) = r::tail) :
    foreign r ∧ (applyPrefix c rs).hard ≤ (applyPrefix c rs).size + (applyPrefix c rs).pending := by
  simpa [hold,full] using frontier _ _ _ _ h

def events (c : Counts) (p : Nat) : List Route → List Recovery.Event
  | [] => []
  | r::rs =>
    if hold c r then [⟨p,false,true⟩]
    else ⟨p,true,true⟩ :: events (bump c r) (p+1) rs

theorem visited (c : Counts) (rs : List Route) (p n : Nat) (bound : p+rs.length ≤ n) :
    Recovery.run n p (events c p rs) = p + take c rs := by
  induction rs generalizing p c with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons] at bound
    have room : p < n := by omega
    cases h : hold c r
    · rw [events,ite_eq_right (by simp [h])]
      change Recovery.run n (Recovery.advance n p ⟨p,true,true⟩) _ = _
      rw [show Recovery.advance n p ⟨p,true,true⟩ = p+1 by simp [Recovery.advance,room]]
      rw [ih _ _ (by omega)]
      simp [take,h,Nat.add_assoc]
    · simp [events,h,take,Recovery.run,Recovery.advance]

theorem saved (c : Counts) (rs : List Route) :
    let n := Recovery.run rs.length 0 (events c 0 rs)
    rs.take n ++ rs.drop n = rs ∧ n = take c rs := by
  simp [visited c rs 0 rs.length (by simp)]

-- A pruned proof requires the same predecessor when reading the full
-- queue. The fallback count never becomes a recorded allowance.
def recover (id : Nat) (stored visible : Option Nat) (fallback : Option (Nat × Nat)) :=
  stored.or (visible.or (fallback.bind (fun r => if r.1 = id then some r.2 else none)))

theorem recordedFirst (id n : Nat) (v : Option Nat) (p : Option (Nat × Nat)) :
    recover id (some n) v p = some n := rfl

theorem visibleFirst (id n : Nat) (p : Option (Nat × Nat)) :
    recover id none (some n) p = some n := rfl

theorem identity (id other n : Nat) :
    recover id none none (some (other,n)) = some n ↔ other = id := by
  simp [recover,Option.or]

theorem missing (id : Nat) : recover id none none none = none := rfl

theorem excessWithoutRecord (n limit count : Nat) (c : Counts) (known : c.recorded = false)
    (next : c.next = n) (hard : c.hard = limit) :
    excess {c with old := count} = decide (limit < n) := by
  simp [excess,capacity,known,next,hard]

theorem pressure (c : Counts) (r : Route) (tight : c.hard ≤ c.size+c.pending) :
    hold c r ↔ r.processed = false ∧ r.own = false ∧ r.localDest = false := by
  simp [hold,foreign,full,tight,and_assoc]

theorem free (c : Counts) (r : Route) (room : c.size+c.pending < c.hard) :
    hold c r = false := by simp [hold,full,Nat.not_le.mpr room]

theorem equalSize (c : Counts) (r : Route) (pass : r.processed ∨ r.own ∨ r.localDest) :
    bump c r = c := by
  rcases pass with h|h|h <;> simp [bump,foreign,h]

theorem dispatchEqual (c : Counts) (known : c.recorded) (atOld : c.old = c.limit) :
    progress c = true := by simp [progress,known,atOld]

theorem dequeue (removed : Bool) : cleanup removed 12 = removed ∧ cleanup removed 13 = removed := by
  simp [cleanup]

end Outbound
#print axioms Outbound.saturated
#print axioms Outbound.overflowGuard
#print axioms Outbound.allowed
#print axioms Outbound.recovered
#print axioms Outbound.merge
#print axioms Outbound.dispatch
#print axioms Outbound.snapshot
#print axioms Outbound.regrowth
#print axioms Outbound.normalized
#print axioms Outbound.later
#print axioms Outbound.remaining
#print axioms Outbound.underflow
#print axioms Outbound.keepSlot
#print axioms Outbound.localPass
#print axioms Outbound.stop
#print axioms Outbound.moved
#print axioms Outbound.length
#print axioms Outbound.consumed
#print axioms Outbound.reserved
#print axioms Outbound.frontier
#print axioms Outbound.account
#print axioms Outbound.complete
#print axioms Outbound.postponed
#print axioms Outbound.visited
#print axioms Outbound.saved
#print axioms Outbound.recordedFirst
#print axioms Outbound.visibleFirst
#print axioms Outbound.identity
#print axioms Outbound.missing
#print axioms Outbound.excessWithoutRecord
#print axioms Outbound.pressure
#print axioms Outbound.free
#print axioms Outbound.equalSize
#print axioms Outbound.dispatchEqual
#print axioms Outbound.dequeue

namespace Immediate

open Causal

-- One local export with its matching immediate import, in sender output order.
structure Entry where
  key : Nat
  sender : Nat
  recipient : Nat
  created : Nat
  fee : Nat
  remaining : Nat
  imported : Nat
  collected : Nat
  depth : Nat
  origin : Nat
  started : Nat
  deriving DecidableEq

variable (xs : List Event) (ds : List Entry) (n : Nat) (d : Entry)

def parentOf (a : Event) := ds.find? fun p => p.key == a.tx.input

def inherits (a : Event) :=
  match parentOf ds a with
  | none => d.depth == 0 && d.origin == a.tx.account && d.started == a.tx.lt
  | some p => p.recipient == a.tx.hash && d.depth == p.depth + 1 &&
    d.origin == p.origin && d.started == p.started

def fees := d.fee == d.remaining && d.remaining == d.imported && d.imported == d.collected

def linked (a b : Event) :=
  a.tx.hash == d.sender && b.tx.hash == d.recipient && a.tx.outputs.contains d.key &&
    b.created == d.created && matched d.key a b && inherits ds d a

def accept :=
  n == 0 && delivered xs && ds.map Entry.key == sends xs &&
    ds.all fun item => fees item && xs.any fun a => xs.any fun b => linked ds item a b

variable (ok : accept xs ds n) (hd : d ∈ ds)
include ok

theorem emptyQueue : n = 0 := by
  simp [accept] at ok
  exact ok.1.1.1

theorem complete : delivered xs := by
  simp [accept] at ok
  exact ok.1.1.2

theorem ordered : ds.map Entry.key = sends xs := by
  simp [accept] at ok
  exact ok.1.2

theorem once : (ds.map Entry.key).Nodup := by
  rw [ordered xs ds n ok]
  exact (distinct xs (complete xs ds n ok)).1

theorem coverage (a : Event) (ha : a ∈ xs) (m : Nat) (hm : m ∈ a.tx.outputs) :
    ∃ e ∈ ds, e.key = m := by
  rw [←List.mem_map,ordered xs ds n ok]
  exact List.mem_flatMap.mpr ⟨a,ha,hm⟩

include hd

theorem fields : fees d ∧ ∃ a ∈ xs, ∃ b ∈ xs, linked ds d a b := by
  simp only [accept,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at ok
  exact ok.2 d hd

theorem route :
    ∃ a ∈ xs, ∃ b ∈ xs, linked ds d a b ∧ Path xs a b ∧
      a.tx.lt < d.created ∧ d.created < b.tx.lt ∧
      ∀ c ∈ xs, c.tx.input = d.key → c = b := by
  obtain ⟨_,a,ha,b,hb,h⟩ := fields xs ds n d ok hd
  refine ⟨a,ha,b,hb,h,?_⟩
  simp only [linked,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  have hm := h.1.2
  have lt := (of_decide_eq_true hm).2.2.2.2.2
  rw [←h.1.1.2]
  exact ⟨.edge a b d.key ha hb h.1.1.1.2 hm,lt.1,lt.2,
    fun c hc eq => (uniqueReceiver a xs (complete xs ds n ok) b c d.key hb hc hm eq).symm⟩

theorem conserved :
    d.fee = d.remaining ∧ d.remaining = d.imported ∧ d.imported = d.collected := by
  have h := (fields xs ds n d ok hd).1
  simp [fees] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

omit hd in
theorem totalFees : (ds.map Entry.fee).sum = (ds.map Entry.collected).sum := by
  congr 1
  apply List.map_congr_left
  intro item hi
  obtain ⟨a,b,c⟩ := conserved xs ds n item ok hi
  exact a.trans (b.trans c)

theorem predecessor :
    (∃ a ∈ xs, d.sender = a.tx.hash ∧ d.depth = 0 ∧ d.origin = a.tx.account ∧
      d.started = a.tx.lt ∧ parentOf ds a = none) ∨
    (∃ p ∈ ds, p.recipient = d.sender ∧ d.depth = p.depth + 1 ∧
      d.origin = p.origin ∧ d.started = p.started ∧
      ∃ a ∈ xs, a.tx.hash = d.sender ∧ p.key = a.tx.input) := by
  obtain ⟨_,a,ha,b,_,h⟩ := fields xs ds n d ok hd
  simp only [linked,Bool.and_eq_true,beq_iff_eq] at h
  have eq := h.1.1.1.1.1
  have md := h.2
  unfold inherits at md
  split at md
  next hx =>
    simp at md
    exact .inl ⟨a,ha,eq.symm,md.1.1,md.1.2,md.2,hx⟩
  next p hx =>
    simp at md
    unfold parentOf at hx
    have hkey := List.find?_some hx
    simp at hkey
    exact .inr ⟨p,List.mem_of_find?_eq_some hx,md.1.1.1.trans eq,md.1.1.2,
      md.1.2,md.2,a,ha,eq,hkey⟩

inductive Lineage (events : List Event) (entries : List Entry) : Entry → Nat → Nat → Nat → Prop
  | start (r : Entry) (mem : r ∈ entries) (a : Event) (event : a ∈ events)
      (src : r.sender = a.tx.hash) (root : parentOf entries a = none) :
      Lineage events entries r 0 a.tx.account a.tx.lt
  | step {p : Entry} {k origin t : Nat} (e : Entry) (mem : e ∈ entries)
      (a : Event) (event : a ∈ events) (src : a.tx.hash = e.sender)
      (msg : p.key = a.tx.input) (edge : p.recipient = e.sender)
      (prev : Lineage events entries p k origin t) :
      Lineage events entries e (k+1) origin t

theorem lineage : Lineage xs ds d d.depth d.origin d.started := by
  generalize eq : d.depth = k
  induction k generalizing d with
  | zero =>
    rcases predecessor xs ds n d ok hd with ⟨a,ha,src,_,origin,t,root⟩ | ⟨p,_,_,dep,_⟩
    · rw [origin,t]
      exact .start d hd a ha src root
    · omega
  | succ k ih =>
    rcases predecessor xs ds n d ok hd with ⟨a,_,_,zero,_⟩ |
      ⟨p,hp,edge,dep,origin,t,a,ha,src,msg⟩
    · omega
    · rw [origin,t]
      exact .step d hd a ha src msg edge (ih p hp (by omega))

omit ok hd in
theorem rooted {k origin t : Nat} (path : Lineage xs ds d k origin t) :
    ∃ a ∈ xs, parentOf ds a = none ∧ origin = a.tx.account ∧ t = a.tx.lt := by
  induction path with
  | start _ _ a ha _ root => exact ⟨a,ha,root,rfl,rfl⟩
  | step _ _ _ _ _ _ _ _ ih => exact ih

theorem initiation :
    ∃ a ∈ xs, parentOf ds a = none ∧ d.origin = a.tx.account ∧ d.started = a.tx.lt :=
  rooted xs ds d (lineage xs ds n d ok hd)

omit hd in
theorem descriptorOrder (b : Successor.Candidate) (source : b.txs = xs.map Event.tx) :
    Successor.messages b = ds.map Entry.key := by
  simp [Successor.messages,source,List.flatMap_map,ordered xs ds n ok,sends]

-- The durable test outbox holds receipts even when the state's actual queue is empty.
omit hd in
theorem publication (chain : List Successor.Candidate) (s : Successor.State) (p : Nat)
    (b : Successor.Candidate) (durable : Bool) (source : b.txs = xs.map Event.tx)
    (valid : s.q.box.valid) (change : Successor.step chain s (.block p b durable) ≠ s) :
    let t := Successor.step chain s (.block p b durable)
    t.q.box.pending = s.q.box.pending ++ ds.map Entry.key ∧
      t.q.box.claimed = s.q.box.claimed ∧ n = 0 := by
  have ne := fun h => change (Successor.unchanged chain s p b durable h)
  obtain ⟨_,_,good,_⟩ := Successor.installed chain s p b durable ne
  obtain ⟨_,claimed,pending⟩ := Successor.committed chain s p b durable valid change
  rw [(Successor.accepted s.ledger b good).2,descriptorOrder xs ds n ok b source] at pending
  exact ⟨pending,claimed,emptyQueue xs ds n ok⟩

end Immediate
#print axioms Immediate.emptyQueue
#print axioms Immediate.complete
#print axioms Immediate.ordered
#print axioms Immediate.once
#print axioms Immediate.coverage
#print axioms Immediate.fields
#print axioms Immediate.route
#print axioms Immediate.conserved
#print axioms Immediate.totalFees
#print axioms Immediate.predecessor
#print axioms Immediate.lineage
#print axioms Immediate.rooted
#print axioms Immediate.initiation
#print axioms Immediate.descriptorOrder
#print axioms Immediate.publication

namespace QueueDelta

-- Prefix and message form the 352-bit dictionary key. The projection
-- recomputes the next prefix and the envelope's message hash.
structure Item where
  destination : Nat
  msg : Nat
  envelope : Nat
  emitted : Nat
  stored : Nat
  deriving DecidableEq

structure Queue where
  count : Nat
  minimum : Nat
  rows : List Item
  deriving DecidableEq

structure Note where
  msg : Nat
  tag : Nat
  envelope : Nat
  previous : Nat
  destination : Nat
  deriving DecidableEq

structure Change where
  start : Nat
  stop : Nat
  prior : Queue
  post : Queue
  notes : List Note
  deriving DecidableEq

def key (i : Item) := i.destination * 2^256 + i.msg

def valid (q : Queue) : Bool :=
  decide (q.count = q.rows.length ∧ (q.rows.map Item.msg).Nodup ∧
    q.rows.Pairwise fun a b => key a < key b) &&
  q.rows.all (fun i => decide (i.emitted ≤ i.stored ∧ q.minimum ≤ i.emitted)) &&
  (if q.rows.isEmpty then q.minimum == 0 else q.rows.any fun i => i.emitted == q.minimum)

variable (x : Change) (d : Note) (i : Item)

def out := x.prior.rows.filter fun r => !x.post.rows.contains r
def ins := x.post.rows.filter fun r => !x.prior.rows.contains r

def left := if [4,7,12,13].contains d.tag then
  x.prior.rows.find? (fun r => r.msg == d.msg) else none

def right := if [1,3,7].contains d.tag then
  x.post.rows.find? (fun r => r.msg == d.msg) else none

def link :=
  match left x d, right x d with
  | some a,none => [4,12,13].contains d.tag && a.envelope == d.envelope && (d.tag != 13 || a.destination == d.destination)
  | none,some b => [1,3].contains d.tag && b.envelope == d.envelope &&
      (if d.tag == 1 then b.stored == b.emitted else b.stored == x.start)
  | some a,some b => d.tag == 7 && a.envelope == d.previous && b.envelope == d.envelope &&
      a.destination != b.destination && a.emitted == b.emitted && b.stored == x.start
  | none,none => false

def accept : Bool :=
  valid x.prior && valid x.post &&
  decide (x.start < x.stop ∧ (x.notes.map Note.msg).Nodup) &&
  x.notes.all (link x) &&
  decide ((out x).Perm (x.notes.filterMap (left x)) ∧
          (ins x).Perm (x.notes.filterMap (right x))) &&
  (out x).all (fun r => decide (r.stored < x.start)) &&
  (ins x).all (fun r => decide (x.start ≤ r.stored ∧ r.stored < x.stop)) &&
  (out x).all (fun a => (ins x).all fun b => key a != key b)

theorem removed : i ∈ out x ↔ i ∈ x.prior.rows ∧ i ∉ x.post.rows := by simp [out]
theorem added : i ∈ ins x ↔ i ∈ x.post.rows ∧ i ∉ x.prior.rows := by simp [ins]

variable (ok : accept x)
include ok

theorem endpoints : valid x.prior ∧ valid x.post := by
  simp only [accept,Bool.and_eq_true] at ok
  exact ok.1.1.1.1.1.1

theorem bindings : (out x).Perm (x.notes.filterMap (left x)) ∧
    (ins x).Perm (x.notes.filterMap (right x)) := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1.1.1.2

theorem referenced (hd : d ∈ x.notes) : link x d := by
  simp only [accept,Bool.and_eq_true,List.all_eq_true] at ok
  exact ok.1.1.1.1.2 d hd

theorem deletion :
    i ∈ x.prior.rows ∧ i ∉ x.post.rows ↔ ∃ n ∈ x.notes, left x n = some i := by
  rw [←removed,(bindings x ok).1.mem_iff,List.mem_filterMap]

theorem insertion :
    i ∈ x.post.rows ∧ i ∉ x.prior.rows ↔ ∃ n ∈ x.notes, right x n = some i := by
  rw [←added,(bindings x ok).2.mem_iff,List.mem_filterMap]

theorem before (hi : i ∈ out x) : i.stored < x.start := by
  simp only [accept,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact ok.1.1.2 _ hi

theorem during (hi : i ∈ ins x) : x.start ≤ i.stored ∧ i.stored < x.stop := by
  simp only [accept,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact ok.1.2 _ hi

theorem noOverwrite (a b : Item) (ha : a ∈ out x) (hb : b ∈ ins x) : key a ≠ key b := by
  simp only [accept,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at ok
  exact ok.2 _ ha _ hb

omit ok in
theorem counts {q : Queue} (h : valid q) :
    q.count = q.rows.length ∧ (q.rows.map Item.msg).Nodup ∧
      q.rows.Pairwise (fun a b => key a < key b) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1

omit ok in
theorem unique {q : Queue} (h : valid q) : q.rows.Nodup :=
  ((counts h).2.2.imp (by intro a b lt eq;subst b;exact Nat.lt_irrefl _ lt))

omit ok in
theorem low {q : Queue} (h : valid q) (hi : i ∈ q.rows) :
    q.minimum ≤ i.emitted ∧ i.emitted ≤ i.stored := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact (h.1.2 _ hi).symm

omit ok in
theorem minimum {q : Queue} (h : valid q) (has : q.rows ≠ []) :
    ∃ a ∈ q.rows, a.emitted = q.minimum := by
  simp [valid,has] at h
  exact h.2

theorem preserved :
    x.prior.rows.filter (x.post.rows.contains ·) =
      x.post.rows.filter (x.prior.rows.contains ·) := by
  obtain ⟨a,b⟩ := endpoints x ok
  apply List.Perm.eq_of_pairwise (le:=fun i j => key i < key j)
    (fun _ _ _ _ h k => False.elim (Nat.lt_asymm h k))
    ((counts a).2.2.filter _) ((counts b).2.2.filter _)
  apply (List.perm_ext_iff_of_nodup ((unique a).filter _) ((unique b).filter _)).mpr
  simp [and_comm]

theorem balance : x.prior.count + (ins x).length = x.post.count + (out x).length := by
  obtain ⟨a,b⟩ := endpoints x ok
  rw [(counts a).1,(counts b).1]
  have old := (List.filter_append_perm (x.post.rows.contains ·) x.prior.rows).length_eq
  have new := (List.filter_append_perm (x.prior.rows.contains ·) x.post.rows).length_eq
  rw [List.length_append,preserved x ok] at old
  rw [List.length_append] at new
  unfold out ins
  omega

theorem counted :
    x.prior.count + (x.notes.filterMap (right x)).length =
      x.post.count + (x.notes.filterMap (left x)).length := by
  rw [←(bindings x ok).1.length_eq,←(bindings x ok).2.length_eq,balance x ok]


omit ok in
theorem leftKey (h : left x d = some i) : i.msg = d.msg := by
  unfold left at h
  split at h
  · simpa using List.find?_some h
  contradiction

omit ok in
theorem rightKey (h : right x d = some i) : i.msg = d.msg := by
  unfold right at h
  split at h
  · simpa using List.find?_some h
  contradiction

theorem removedAt (hd : d ∈ x.notes) (h : left x d = some i) :
    i ∈ x.prior.rows ∧ i ∉ x.post.rows ∧ i.stored < x.start := by
  have gone := (deletion x i ok).mpr ⟨d,hd,h⟩
  exact ⟨gone.1,gone.2,before x i ok ((removed x i).mpr gone)⟩

theorem addedAt (hd : d ∈ x.notes) (h : right x d = some i) :
    i ∈ x.post.rows ∧ i ∉ x.prior.rows ∧ x.start ≤ i.stored ∧
      i.stored < x.stop ∧ i.emitted ≤ i.stored := by
  have fresh := (insertion x i ok).mpr ⟨d,hd,h⟩
  have t := during x i ok ((added x i).mpr fresh)
  exact ⟨fresh.1,fresh.2,t.1,t.2,(low i (endpoints x ok).2 fresh.1).2⟩

theorem queued (hd : d ∈ x.notes) (tag : d.tag = 1 ∨ d.tag = 3) :
    left x d = none ∧ ∃ b ∈ x.post.rows, right x d = some b ∧ b.msg = d.msg ∧
      b.envelope = d.envelope ∧ (if d.tag = 1 then b.stored = b.emitted else b.stored = x.start) := by
  have nil : left x d = none := by rcases tag with h|h <;> simp [left,h]
  have hl := referenced x d ok hd
  rw [link,nil] at hl
  refine ⟨nil,?_⟩
  cases h : right x d with
  | none => simp [h] at hl
  | some b =>
    refine ⟨b,(addedAt x d b ok hd h).1,rfl,rightKey x d b h,?_⟩
    rcases tag with he|he <;> simp [h,he] at hl ⊢ <;> exact hl

theorem dequeued (hd : d ∈ x.notes) (tag : d.tag = 4 ∨ d.tag = 12 ∨ d.tag = 13) :
    right x d = none ∧ ∃ a ∈ x.prior.rows, left x d = some a ∧ a.msg = d.msg ∧
      a.envelope = d.envelope ∧ (d.tag = 13 → a.destination = d.destination) := by
  have nil : right x d = none := by rcases tag with h|h|h <;> simp [right,h]
  have hl := referenced x d ok hd
  rw [link,nil] at hl
  refine ⟨nil,?_⟩
  cases h : left x d with
  | none => simp [h] at hl
  | some a =>
    refine ⟨a,(removedAt x d a ok hd h).1,rfl,leftKey x d a h,?_⟩
    rcases tag with he|he|he <;> simp [h,he] at hl ⊢ <;> exact hl

theorem requeued (hd : d ∈ x.notes) (tag : d.tag = 7) :
    ∃ a ∈ x.prior.rows, ∃ b ∈ x.post.rows, left x d = some a ∧ right x d = some b ∧
      a.msg = d.msg ∧ b.msg = d.msg ∧ a.envelope = d.previous ∧ b.envelope = d.envelope ∧
      a.destination ≠ b.destination ∧ a.emitted = b.emitted ∧
      a.stored < x.start ∧ b.stored = x.start := by
  have hl := referenced x d ok hd
  unfold link at hl
  cases l : left x d <;> cases r : right x d <;> simp [l,r,tag] at hl
  rename_i a b
  have old := removedAt x d a ok hd l
  have new := addedAt x d b ok hd r
  exact ⟨a,old.1,b,new.1,rfl,rfl,leftKey x d a l,rightKey x d b r,hl.1.1.1.1,hl.1.1.1.2,
    hl.1.1.2,hl.1.2,old.2.2,hl.2⟩

theorem neutral (single : x.notes = [d]) (tag : d.tag = 7) :
    x.post.count = x.prior.count := by
  obtain ⟨_,_,_,_,l,r,_⟩ := requeued x d ok (by simp [single]) tag
  have h := counted x ok
  simpa [single,l,r,eq_comm] using h

-- A plan contains independent authenticated before/after pairs. Its ordinal
-- is a test cursor, never a claim of ancestry between consecutive fixtures.
structure Snapshot where
  blockId : Nat
  priorRoot : Nat
  postRoot : Nat
  change : Change
  deriving DecidableEq

structure Attempt where
  pos : Nat
  candidate : Snapshot
  approved : Bool
  durable : Bool

variable (plan : List Snapshot) (op : Attempt) (ops : List Attempt) (cursor : Nat)
omit ok

def event : Recovery.Event :=
  ⟨op.pos, op.approved && plan[op.pos]? == some op.candidate && accept op.candidate.change,
    op.durable⟩

def advance := Recovery.advance plan.length cursor (event plan op)

def finish := Recovery.run plan.length cursor (ops.map (event plan))

def receipts := Recovery.replay plan cursor (ops.map (event plan))

def pending := (plan.drop cursor).map fun s => (s.priorRoot,s.change.prior)

def installed := (plan.take cursor).map fun s => (s.postRoot,s.change.post)

theorem committed (progress : advance plan op cursor ≠ cursor) :
    cursor = op.pos ∧ op.approved ∧ op.durable ∧ plan[cursor]? = some op.candidate ∧
      accept op.candidate.change ∧ advance plan op cursor = cursor + 1 := by
  unfold advance Recovery.advance event at progress ⊢
  simp only [Bool.and_eq_true,beq_iff_eq] at progress ⊢
  split at progress <;> grind

theorem refused (no : op.approved = false ∨ op.durable = false ∨
    plan[cursor]? ≠ some op.candidate ∨ accept op.candidate.change = false) :
    advance plan op cursor = cursor := by
  by_cases change : advance plan op cursor = cursor
  · exact change
  obtain ⟨_,a,b,c,d,_⟩ := committed plan op cursor change
  grind

theorem unchanged (no : advance plan op cursor = cursor) :
    pending plan (advance plan op cursor) = pending plan cursor ∧
    installed plan (advance plan op cursor) = installed plan cursor := by rw [no];simp

theorem publication (change : advance plan op cursor ≠ cursor) :
    installed plan (advance plan op cursor) = installed plan cursor ++
      [(op.candidate.postRoot,op.candidate.change.post)] ∧
    pending plan cursor = (op.candidate.priorRoot,op.candidate.change.prior) ::
      pending plan (advance plan op cursor) := by
  obtain ⟨_,_,_,found,_,inc⟩ := committed plan op cursor change
  rw [inc]
  constructor
  · simp [installed,List.take_add_one,found]
  · obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp found
    unfold pending
    rw [List.drop_eq_getElem_cons lt,List.map_cons,e]

theorem once (change : advance plan op cursor ≠ cursor) :
    advance plan op (finish plan ops (advance plan op cursor)) =
      finish plan ops (advance plan op cursor) :=
  Recovery.once (e:=event plan op) change (ops.map (event plan)) _ rfl

theorem restore :
    plan.take cursor ++ receipts plan ops cursor = plan.take (finish plan ops cursor) :=
  Recovery.resumed plan cursor (ops.map (event plan))

theorem checkpoint (tail : List Attempt) :
    finish plan (ops ++ tail) cursor = finish plan tail (finish plan ops cursor) := by
  simp only [finish,List.map_append,Recovery.checkpoint]

theorem ledger :
    installed plan cursor ++ (receipts plan ops cursor).map (fun s => (s.postRoot,s.change.post)) =
      installed plan (finish plan ops cursor) := by
  rw [installed,installed,← List.map_append,restore]

theorem outstanding :
    (receipts plan ops cursor).map (fun s => (s.priorRoot,s.change.prior)) ++
      pending plan (finish plan ops cursor) = pending plan cursor := by
  have e := restore plan ops cursor
  have h : receipts plan ops cursor ++ plan.drop (finish plan ops cursor) = plan.drop cursor := by
    apply List.append_cancel_left (as:=plan.take cursor)
    rw [←List.append_assoc,e,List.take_append_drop,List.take_append_drop]
  rw [pending,pending,←List.map_append,h]

theorem delivered (unique : (plan.map Snapshot.blockId).Nodup) :
    ((receipts plan ops 0).map Snapshot.blockId).Nodup ∧
      ∀ id ∈ (receipts plan ops 0).map Snapshot.blockId,
        id ∉ (plan.drop (finish plan ops 0)).map Snapshot.blockId := by
  have h := Recovery.queue plan (ops.map (event plan))
  change receipts plan ops 0 ++ plan.drop (finish plan ops 0) = plan at h
  rw [←h,List.map_append,List.nodup_append] at unique
  exact ⟨unique.1,fun _ p q => unique.2.2 _ p _ q rfl⟩


def survivors := x.prior.rows.filter fun r => !(out x).contains r

include ok
theorem rebuild : (survivors x ++ ins x).Perm x.post.rows := by
  have kept : survivors x = x.prior.rows.filter (x.post.rows.contains ·) := by
    unfold survivors
    apply List.filter_congr
    intro r hr
    simp [removed,hr]
  rw [kept,preserved x ok]
  exact List.filter_append_perm _ _

theorem deterministic (y : Change) (other : accept y)
    (prior : x.prior = y.prior) (removedEq : out x = out y) (addedEq : ins x = ins y) :
    x.post = y.post := by
  have eq : survivors x = survivors y := by simp [survivors,prior,removedEq]
  have h := rebuild x ok
  rw [eq,addedEq] at h
  have a := (endpoints x ok).2
  have b := (endpoints y other).2
  have rows := List.Perm.eq_of_pairwise (le:=fun i j => key i < key j)
    (fun _ _ _ _ h k => False.elim (Nat.lt_asymm h k)) (counts a).2.2 (counts b).2.2
    (h.symm.trans (rebuild y other))
  have lt : x.post.minimum = y.post.minimum := by
    by_cases z : x.post.rows = []
    · have empty : y.post.rows = [] := rows.symm.trans z
      simp [valid,z,empty] at a b
      exact a.2.trans b.2.symm
    · obtain ⟨u,hu,eu⟩ := minimum a z
      obtain ⟨v,hv,ev⟩ := minimum b (by rwa [←rows])
      apply Nat.le_antisymm
      · rw [←ev];exact (low v a (by rwa [rows])).1
      · rw [←eu];exact (low u b (by rwa [←rows])).1
  have n : x.post.count = y.post.count := by rw [(counts a).1,(counts b).1,rows]
  cases hx : x.post
  cases hy : y.post
  simp [hx,hy] at n lt rows
  simp [n,lt,rows]

omit ok in
theorem pairIff (a b : Item) (l : left x d = some a) (r : right x d = some b) :
    link x d ↔ d.tag = 7 ∧ a.envelope = d.previous ∧ b.envelope = d.envelope ∧
      a.destination ≠ b.destination ∧ a.emitted = b.emitted ∧ b.stored = x.start := by
  simp [link,l,r,and_assoc]

omit ok in
theorem advances (candidate : Snapshot) (atPos : plan[cursor]? = some candidate)
    (checked : accept candidate.change) :
    advance plan ⟨cursor,candidate,true,true⟩ cursor = cursor + 1 := by
  obtain ⟨h,eq⟩ := List.getElem?_eq_some_iff.mp atPos
  simp [advance,event,Recovery.advance,h,eq,checked]

end QueueDelta
#print axioms QueueDelta.removed
#print axioms QueueDelta.added
#print axioms QueueDelta.endpoints
#print axioms QueueDelta.bindings
#print axioms QueueDelta.referenced
#print axioms QueueDelta.deletion
#print axioms QueueDelta.insertion
#print axioms QueueDelta.before
#print axioms QueueDelta.during
#print axioms QueueDelta.noOverwrite
#print axioms QueueDelta.counts
#print axioms QueueDelta.unique
#print axioms QueueDelta.low
#print axioms QueueDelta.minimum
#print axioms QueueDelta.preserved
#print axioms QueueDelta.balance
#print axioms QueueDelta.counted
#print axioms QueueDelta.leftKey
#print axioms QueueDelta.rightKey
#print axioms QueueDelta.removedAt
#print axioms QueueDelta.addedAt
#print axioms QueueDelta.queued
#print axioms QueueDelta.dequeued
#print axioms QueueDelta.requeued
#print axioms QueueDelta.neutral
#print axioms QueueDelta.committed
#print axioms QueueDelta.refused
#print axioms QueueDelta.unchanged
#print axioms QueueDelta.publication
#print axioms QueueDelta.once
#print axioms QueueDelta.restore
#print axioms QueueDelta.checkpoint
#print axioms QueueDelta.ledger
#print axioms QueueDelta.outstanding
#print axioms QueueDelta.delivered
#print axioms QueueDelta.rebuild
#print axioms QueueDelta.deterministic
#print axioms QueueDelta.pairIff
#print axioms QueueDelta.advances

namespace StoredTree
open History Rebind

-- Each slot pairs the exact serialized proof text with a decoded tree.
-- Byte decoding and the commitment to the expected text are external.
structure Slot where
  text : String
  tree : Tree

variable (s : Image) (wanted : String) (slot : Option Slot) (t : Tree)

def read : Option Tree :=
  match slot with
  | none => none
  | some record => if record.text == wanted then some record.tree else none

def load : Option Image := do
  let prior ← read wanted slot
  let current ← s.tree
  if same current prior then some ⟨s.store,some prior⟩ else none

theorem readIff :
    read wanted slot = some t ↔ slot = some ⟨wanted,t⟩ := by
  cases slot with
  | none => simp [read]
  | some record =>
    cases record
    simp [read]

theorem loaded (u : Image) :
    load s wanted slot = some u ↔
      u = s ∧ ∃ prior, s.tree = some prior ∧ slot = some ⟨wanted,prior⟩ := by
  cases s with
  | mk store q =>
    cases q with
    | none => simp [load]
    | some current =>
      cases h : read wanted slot with
      | none =>
        simp [load,h]
        intro _ eq
        rw [(readIff wanted slot current).mpr eq] at h
        contradiction
      | some prior =>
        have eq := (readIff wanted slot prior).mp h
        simp [load,read,identical,eq]
        grind

theorem missing : load s wanted none = none := by simp [load,read]

theorem changedText (data : String) (bad : data ≠ wanted) :
    load s wanted (some ⟨data,t⟩) = none := by simp [load,read,bad]

theorem shortened (data : String) (short : data.length < wanted.length) :
    load s wanted (some ⟨data,t⟩) = none :=
  changedText s wanted t data (by intro h;rw [h] at short;omega)

theorem wrong (bad : s.tree ≠ some t) :
    load s wanted (some ⟨wanted,t⟩) = none := by
  cases h : load s wanted (some ⟨wanted,t⟩) with
  | none => rfl
  | some u =>
    obtain ⟨_,a,b,c⟩ := (loaded _ _ _ _).mp h
    simp at c
    grind

theorem restored (ok : s.tree = some t) :
    load s wanted (some ⟨wanted,t⟩) = some s := by
  rw [loaded]
  exact ⟨rfl,t,ok,rfl⟩

variable (plan : Plan) (i : Nat) (e : Entry) (durable : Bool)

def submit : Image :=
  match plan[i]? with
  | none => s
  | some row =>
    if row.candidate.first then persist plan s i durable
    else match load s wanted slot with
      | none => s
      | some loadedImage =>
        match loadedImage.tree with
        | none => s
        | some prior =>
          let actual := {row with previous := prior}
          if same prior row.previous then
            let u := attempt plan loadedImage i actual durable
            if u.q.done != loadedImage.store.q.done then ⟨u,build actual⟩ else s
          else s

theorem withheld (pos : plan[i]? = some e) (cont : ¬e.candidate.first)
    (bad : load s wanted slot = none) :
    submit s wanted slot plan i durable = s := by simp [submit,pos,cont,bad]

theorem refusedInput (pos : plan[i]? = some e) (cont : ¬e.candidate.first)
    (bad : read wanted slot ≠ some e.previous) :
    submit s wanted slot plan i durable = s := by
  cases h : load s wanted slot with
  | none => exact withheld s wanted slot plan i e durable pos cont h
  | some u =>
    obtain ⟨rfl,a,b,c⟩ := (loaded _ _ _ _).mp h
    have ne : a ≠ e.previous := by
      intro eq
      exact bad (eq ▸ (readIff wanted slot a).mpr c)
    simp [submit,pos,cont,h,b,identical,ne]

theorem agrees (ok : load s wanted slot = some s) :
    submit s wanted slot plan i durable = persist plan s i durable := by
  obtain ⟨_,a,b,_⟩ := (loaded _ _ _ _).mp ok
  cases pos : plan[i]? with
  | none => simp [submit,persist,pos]
  | some row =>
    by_cases first : row.candidate.first
    · simp [submit,pos,first]
    by_cases eq : a = row.previous
    · subst a
      simp [submit,persist,pos,first,ok,b,identical,anchored]
    · have brokenState : s.tree ≠ some row.previous := by simp [b,eq]
      rw [broken plan s i row durable pos first brokenState]
      simp [submit,pos,first,ok,b,identical,eq]

theorem projects :
    submit s wanted slot plan i durable = s ∨
      submit s wanted slot plan i durable = persist plan s i durable := by
  cases pos : plan[i]? with
  | none => exact .inl (by simp [submit,pos])
  | some row =>
    by_cases first : row.candidate.first
    · exact .inr (by simp [submit,pos,first])
    cases h : load s wanted slot with
    | none => exact .inl (withheld s wanted slot plan i row durable pos first h)
    | some u =>
      have eq := ((loaded _ _ _ _).mp h).1
      subst u
      exact .inr (agrees s wanted slot plan i durable h)


theorem preserved (origin : Nat) (ok : valid plan origin s) :
    valid plan origin (submit s wanted slot plan i durable) := by
  rcases projects s wanted slot plan i durable with h|h
  · rwa [h]
  · rw [h]
    exact kept plan s i durable origin ok

theorem uncommitted (bad : i ≠ s.store.q.done ∨ ¬durable) :
    submit s wanted slot plan i durable = s := by
  rcases projects s wanted slot plan i durable with h|h
  · exact h
  exact h.trans (refused plan s i durable bad)

variable (changed : submit s wanted slot plan i durable ≠ s)
include changed

theorem published :
    submit s wanted slot plan i durable = persist plan s i durable ∧
      persist plan s i durable ≠ s := by
  have h := (projects s wanted slot plan i durable).resolve_left changed
  exact ⟨h,fun eq => changed (h.trans eq)⟩

theorem required (pos : plan[i]? = some e) (cont : ¬e.candidate.first) :
    slot = some ⟨wanted,e.previous⟩ ∧ s.tree = some e.previous := by
  have src := (readIff wanted slot e.previous).mp (by
    apply Classical.byContradiction
    exact fun bad => changed (refusedInput s wanted slot plan i e durable pos cont bad))
  have h := (published s wanted slot plan i durable changed).2
  exact ⟨src,by
    apply Classical.byContradiction
    exact fun bad => h (broken plan s i e durable pos cont bad)⟩

theorem position : i = s.store.q.done ∧ durable := by
  obtain ⟨row,_,_,ne,_⟩ := History.changed plan s i durable
    (published s wanted slot plan i durable changed).2
  exact (History.position plan s i row durable ne).2

theorem successor (pos : plan[i]? = some e) (data : Cells.Inverse.Bytes e.evidence.data) :
    let post := submit s wanted slot plan i durable
    ∃ t, post.tree = some t ∧ build e = some t ∧ post.store.ledger.root = (root t).hash := by
  obtain ⟨eq,h⟩ := published s wanted slot plan i durable changed
  rw [eq]
  exact (History.installed plan s i e durable pos h data).2

theorem effects (pos : plan[i]? = some e) (ok : s.store.q.box.valid) :
    let store := (submit s wanted slot plan i durable).store
    store.ledger = Successor.extend s.store.ledger e.candidate ∧
      store.q.box.claimed = s.store.q.box.claimed ∧
      store.q.box.pending = s.store.q.box.pending ++ (Successor.evaluate e.candidate).sent := by
  obtain ⟨eq,h⟩ := published s wanted slot plan i durable changed
  rw [eq]
  exact History.enqueued plan s i e durable pos ok h

theorem duplicate (xs : List History.Action) (again : Option Slot) (data : String) :
    let post := finish plan (submit s wanted slot plan i durable) xs
    submit post data again plan i true = post := by
  obtain ⟨eq,h⟩ := published s wanted slot plan i durable changed
  rw [eq]
  rcases projects (finish plan (persist plan s i durable) xs) data again plan i true with a|a
  · exact a
  exact a.trans (History.once plan s i durable xs true h)

omit changed

def reopen (origin done sent : Nat) :=
  load (History.restore plan origin done sent) wanted slot

theorem reopenIff (origin : Nat) (ok : valid plan origin s) :
    reopen wanted slot plan origin s.store.q.done s.store.q.box.claimed.length = some s ↔
      ∃ prior, s.tree = some prior ∧ slot = some ⟨wanted,prior⟩ := by
  rw [reopen,History.restored plan s origin ok,loaded]
  simp

theorem resume (origin : Nat) (xs ys : List History.Action) (u : Image)
    (ok : let post := finish plan (empty origin) xs
      reopen wanted slot plan origin post.store.q.done post.store.q.box.claimed.length = some u) :
    finish plan u ys = finish plan (empty origin) (xs++ys) := by
  dsimp only [reopen] at ok
  rw [((loaded _ _ _ _).mp ok).1]
  exact History.restart plan origin xs ys

end StoredTree
#print axioms StoredTree.readIff
#print axioms StoredTree.loaded
#print axioms StoredTree.missing
#print axioms StoredTree.changedText
#print axioms StoredTree.shortened
#print axioms StoredTree.wrong
#print axioms StoredTree.restored
#print axioms StoredTree.withheld
#print axioms StoredTree.refusedInput
#print axioms StoredTree.agrees
#print axioms StoredTree.projects
#print axioms StoredTree.preserved
#print axioms StoredTree.uncommitted
#print axioms StoredTree.published
#print axioms StoredTree.required
#print axioms StoredTree.position
#print axioms StoredTree.successor
#print axioms StoredTree.effects
#print axioms StoredTree.duplicate
#print axioms StoredTree.reopenIff
#print axioms StoredTree.resume

namespace StateFrame
open Rebind Cells
open Cells.Layered (Item)
open Cells.Wide (emit consume word)

-- Positions in the file are one-based here. The wrapper occupies slot zero.
structure Row where
  tree : Tree
  mask : Nat
  refs : List Nat

def proof (r : RootUpdate.Root) :=
  3 :: (emit 32 r.hash ++ emit 2 r.depth)

def wrapper (r : RootUpdate.Root) : Item :=
  (⟨true,false,proof r,[1]⟩,0,[])

def item (x : Row) : Item :=
  match x.tree with
  | .anchor r => (⟨true,false,StateRoots.anchor r,x.refs⟩,x.mask,[])
  | .ordinary _ odd bs _ => (⟨false,odd,bs,x.refs⟩,x.mask,[])

def atRow (rows : Array Row) (i : Nat) (x : Row) : Bool :=
  x.refs.all (fun j => decide (i < j ∧ j ≤ rows.size)) &&
  match x.refs.mapM (fun j => rows[j-1]?) with
  | none => false
  | some children =>
    match x.tree with
    | .anchor _ => x.refs.isEmpty && x.mask == 1
    | .ordinary _ _ _ xs =>
      History.sameChildren xs (children.map Row.tree) &&
        x.mask == (children.any fun c => c.mask == 1).toNat

def validItem (w : Nat) (x : Item) : Bool :=
  let c := x.1
  decide (c.refs.length ≤ 4 ∧ (c.odd = true → 0 < c.payload.length) ∧
    2*c.payload.length - c.odd.toNat ≤ 255) &&
    c.payload.all (· < 256) && c.refs.all (· < 256^w) &&
    decide (x.2.1 < 8) && x.2.2.isEmpty && Graph.complete c

def bounded (w z : Nat) (xs : List Item) : Bool :=
  decide (0 < w ∧ w ≤ 4 ∧ 0 < z ∧ z ≤ 8 ∧ xs.length < 256^w ∧
    1 < 256^w ∧ (xs.flatMap (Layered.wire w)).length < 256^z) &&
  xs.all (validItem w)

structure Packet where
  w : Nat
  z : Nat
  rows : Array Row

def connects (p : Packet) (t : Tree) :=
  (p.rows[0]?.any fun x => History.same x.tree t && x.mask == 1) &&
    p.rows.toList.zipIdx.all (fun (x,i) => atRow p.rows (i+1) x)

def body (p : Packet) (t : Tree) :=
  wrapper (root t) :: p.rows.toList.map item

def encode (p : Packet) (t : Tree) :=
  Layered.frame false false false p.w p.z [0] (body p t)

def read (p : Packet) (bs : List Nat) :=
  Layered.parse false false false p.w p.z bs

def accept (p : Packet) (t : Tree) (bs : List Nat) :=
  decide ((root t).hash < 256^32 ∧ (root t).depth < 256^2) &&
    connects p t && bounded p.w p.z (body p t) && decide (encode p t = bs)

variable {p q : Packet} {t u : Tree} {bs cs : List Nat} {x : Item} {w z : Nat}

theorem valid (h : validItem w x) : Layered.valid w x ∧ Graph.complete x.1 := by
  simp only [validItem,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨a,b,c⟩,d⟩,e⟩,f⟩,g⟩,k⟩ := h
  exact ⟨⟨⟨⟨a,b,c,fun i hi => d i hi⟩,fun i hi =>
    e i hi⟩,f,.inl (by simpa using g)⟩,k⟩

theorem fits {xs : List Item} (h : bounded w z xs) : Layered.fits w z [0] xs := by
  simp only [bounded,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨a,b,c,d,e,f,g⟩,h⟩ := h
  exact ⟨a,b,c,d,e,f,g,by simp;omega,fun v hv => (valid (h v hv)).1⟩

variable (ok : accept p t bs)
include ok

theorem parts : ((root t).hash < 256^32 ∧ (root t).depth < 256^2) ∧
    connects p t ∧ bounded p.w p.z (body p t) ∧ encode p t = bs := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

theorem decoded : read p bs = some ([0],body p t) := by
  rw [← (parts ok).2.2.2]
  exact Layered.roundtrip _ _ _ _ _ _ _ (fits (parts ok).2.2.1)

theorem complete (v : Item) (h : v ∈ body p t) : Graph.complete v.1 := by
  have good := (parts ok).2.2.1
  exact (valid (List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 _ h)).2

theorem changed (h : cs ≠ bs) : ¬accept p t cs :=
  fun k => h ((parts k).2.2.2.symm.trans (parts ok).2.2.2)

theorem first :
    ∃ x, p.rows[0]? = some x ∧ x.tree = t ∧ x.mask = 1 := by
  have h := (Bool.and_eq_true_iff.mp (parts ok).2.1).1
  cases e : p.rows[0]? with
  | none => simp [e] at h
  | some x =>
    simp [e,History.identical] at h
    exact ⟨x,rfl,h⟩

variable {i : Nat} {r : Row} (pos : p.rows[i]? = some r)
include pos

theorem row : atRow p.rows (i+1) r := by
  have h := (Bool.and_eq_true_iff.mp (parts ok).2.1).2
  apply List.all_eq_true.mp h (r,i)
  exact List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using pos)

theorem forward (j : Nat) (ref : j ∈ r.refs) : i+1 < j ∧ j ≤ p.rows.size := by
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (row ok pos)).1 j ref)

theorem anchored (a : RootUpdate.Root) (kind : r.tree = .anchor a) :
    r.refs = [] ∧ r.mask = 1 := by
  have h := (Bool.and_eq_true_iff.mp (row ok pos)).2
  split at h
  · contradiction
  · simpa [kind] using h

theorem linked (a : RootUpdate.Root) (o : Bool) (payload : List Nat)
    (children : List Tree) (kind : r.tree = .ordinary a o payload children) :
    ∃ ys, r.refs.mapM (fun j => p.rows[j-1]?) = some ys ∧ children = ys.map Row.tree ∧
      r.mask = (ys.any fun y => y.mask == 1).toNat := by
  have h := (Bool.and_eq_true_iff.mp (row ok pos)).2
  split at h
  · contradiction
  · rename_i ys e
    exact ⟨ys,e,by simpa [kind,History.identicalChildren] using h⟩

omit pos

theorem commitment (other : accept q u bs) (a : p.w = q.w) (b : p.z = q.z) :
    root t = root u := by
  have eq := decoded ok
  unfold read at eq
  rw [a,b] at eq
  have both := Option.some.inj (eq.symm.trans (decoded other))
  have paid : proof (root t) = proof (root u) :=
    congrArg (fun v => v.1.payload) (List.cons.inj (congrArg Prod.snd both)).1
  have bytes := List.cons.inj paid |>.2
  have x := word 32 _ (parts ok).1.1 (emit 2 (root t).depth)
  rw [bytes,word 32 _ (parts other).1.1] at x
  have y := word 2 _ (parts ok).1.2 []
  rw [List.append_nil,← (Prod.mk.inj (Option.some.inj x)).2] at y
  have z := word 2 _ (parts other).1.2 []
  rw [List.append_nil] at z
  have d := (Prod.mk.inj (Option.some.inj (y.symm.trans z))).1
  have e := (Prod.mk.inj (Option.some.inj x)).1
  cases h : root t
  cases k : root u
  simp [h,k] at d e
  simp [d,e]


theorem widths (other : accept q u bs) : p.w = q.w ∧ p.z = q.z := by
  have eq := (parts ok).2.2.2.trans (parts other).2.2.2.symm
  simp only [encode,Layered.frame,Bool.false_eq_true,ite_false,Frame.flag,
    Bool.toNat_false,Nat.zero_mul,Nat.zero_add,Nat.add_zero,List.cons_append,
    List.nil_append,List.cons.injEq] at eq
  exact ⟨eq.2.2.2.2.1,eq.2.2.2.2.2.1⟩

theorem unique (other : accept q u bs) :
    root t = root u ∧ body p t = body q u := by
  obtain ⟨a,b⟩ := widths ok other
  have eq := decoded ok
  unfold read at eq
  rw [a,b] at eq
  exact ⟨commitment ok other a b,congrArg Prod.snd (Option.some.inj
    (eq.symm.trans (decoded other)))⟩

theorem determinism (other : accept p u cs) : t = u ∧ bs = cs := by
  obtain ⟨x,a,b,_⟩ := first ok
  obtain ⟨y,d,e,_⟩ := first other
  have eq := Option.some.inj (a.symm.trans d)
  subst y
  have h := b.symm.trans e
  refine ⟨h,?_⟩
  exact (parts ok).2.2.2.symm.trans ((congrArg (encode p) h).trans (parts other).2.2.2)

theorem exact : read p bs = some ([0],
    (⟨true,false,3 :: (emit 32 (root t).hash ++ emit 2 (root t).depth),[1]⟩,0,[]) ::
      p.rows.toList.map item) := decoded ok

theorem branch (pos : p.rows[i]? = some r) (a : RootUpdate.Root) (kind : r.tree = .anchor a) :
    item r = (⟨true,false,[1,1] ++ emit 32 a.hash ++ emit 2 a.depth,[]⟩,1,[]) := by
  have ⟨refs,mask⟩ := anchored ok pos a kind
  simp [item,kind,StateRoots.anchor,refs,mask]

theorem payload (pos : p.rows[i]? = some r) (a : RootUpdate.Root) (o : Bool)
    (data : List Nat) (children : List Tree) (kind : r.tree = .ordinary a o data children) :
    item r = (⟨false,o,data,r.refs⟩,r.mask,[]) ∧
    ∃ links, r.refs.mapM (fun j => p.rows[j-1]?) = some links ∧
      children = links.map Row.tree ∧ r.mask = (links.any fun y => y.mask == 1).toNat := by
  exact ⟨by simp [item,kind], linked ok pos a o data children kind⟩

omit ok

open History

-- Byte acceptance gates the tree that will feed the next update.
def submit (p : Packet) (bs : List Nat) (s : Image) (wanted : String) (slot : StoredTree.Slot)
    (plan : Plan) (i : Nat) (durable : Bool) : Image :=
  if accept p slot.tree bs then StoredTree.submit s wanted (some slot) plan i durable else s

variable {s : Image} {wanted : String} {slot : StoredTree.Slot} {plan : Plan}
  {index : Nat} {durable : Bool} {e : Entry}

theorem reduces (a : accept p slot.tree bs) :
    submit p bs s wanted slot plan index durable =
      StoredTree.submit s wanted (some slot) plan index durable := by
  simp [submit,a]

theorem refused (bad : ¬accept p slot.tree bs) :
    submit p bs s wanted slot plan index durable = s := by simp [submit,bad]

theorem committed (a : accept p slot.tree bs)
    (h : StoredTree.load s wanted (some slot) = some s) :
    submit p bs s wanted slot plan index durable = persist plan s index durable := by
  simp [submit,a,StoredTree.agrees s wanted _ plan index durable h]

theorem unchanged (bad : index ≠ s.store.q.done ∨ ¬durable) :
    submit p bs s wanted slot plan index durable = s := by
  simp [submit,StoredTree.uncommitted s wanted (some slot) plan index durable bad]

theorem preserves (origin : Nat) (v : History.valid plan origin s) :
    History.valid plan origin (submit p bs s wanted slot plan index durable) := by
  unfold submit
  split
  · exact StoredTree.preserved _ _ _ _ _ _ _ v
  · exact v

variable (step : submit p bs s wanted slot plan index durable ≠ s)
include step

theorem submitted : accept p slot.tree bs ∧
    submit p bs s wanted slot plan index durable = StoredTree.submit s wanted (some slot) plan index durable ∧
    StoredTree.submit s wanted (some slot) plan index durable ≠ s := by
  unfold submit at *
  split at step
  · rename_i a
    exact ⟨a,by simp [a],step⟩
  · contradiction

theorem input (h : plan[index]? = some e) (more : ¬e.candidate.first) :
    slot = ⟨wanted,e.previous⟩ ∧ s.tree = some e.previous ∧
      read p bs = some ([0],body p e.previous) := by
  have ⟨a,_,diff⟩ := submitted step
  obtain ⟨eq,t⟩ := StoredTree.required _ _ _ _ _ _ _ diff h more
  cases Option.some.inj eq
  exact ⟨rfl,t,decoded a⟩

theorem once (xs : List Action) (q : Packet) (cs : List Nat) (next : StoredTree.Slot)
    (other : String) :
    let post := finish plan (submit p bs s wanted slot plan index durable) xs
    submit q cs post other next plan index true = post := by
  obtain ⟨_,eq,diff⟩ := submitted step
  rw [eq]
  simp [submit,StoredTree.duplicate _ _ _ _ _ _ diff xs (some next) other]

theorem progress : index = s.store.q.done ∧ durable :=
  StoredTree.position _ _ _ _ _ _ (submitted step).2.2

theorem posted (h : plan[index]? = some e) (data : Inverse.Bytes e.evidence.data) :
    let next := submit p bs s wanted slot plan index durable
    ∃ t, next.tree = some t ∧ History.build e = some t ∧ next.store.ledger.root = (root t).hash := by
  rw [(submitted step).2.1]
  exact StoredTree.successor _ _ _ _ _ _ _ (submitted step).2.2 h data

theorem output (h : plan[index]? = some e) (data : Inverse.Bytes e.evidence.data)
    (q : Packet) (cs : List Nat) (next : (submit p bs s wanted slot plan index durable).tree = some u)
    (post : accept q u cs) :
    History.build e = some u ∧
      (submit p bs s wanted slot plan index durable).store.ledger.root = (root u).hash ∧
      read q cs = some ([0],body q u) := by
  obtain ⟨x,a,b,c⟩ := posted step h data
  have e := Option.some.inj (a.symm.trans next)
  subst x
  exact ⟨b,c,decoded post⟩

theorem effects (h : plan[index]? = some e) (v : s.store.q.box.valid) :
    let store := (submit p bs s wanted slot plan index durable).store
    store.ledger = Successor.extend s.store.ledger e.candidate ∧
      store.q.box.claimed = s.store.q.box.claimed ∧
      store.q.box.pending = s.store.q.box.pending ++ (Successor.evaluate e.candidate).sent := by
  rw [(submitted step).2.1]
  exact StoredTree.effects _ _ _ _ _ _ _ (submitted step).2.2 h v

omit step

def reopen (p : Packet) (bs : List Nat) (wanted : String) (slot : StoredTree.Slot)
    (plan : Plan) (origin done sent : Nat) :=
  if accept p slot.tree bs then StoredTree.reopen wanted (some slot) plan origin done sent
  else none

theorem restored (origin : Nat) (v : History.valid plan origin s) :
    reopen p bs wanted slot plan origin s.store.q.done s.store.q.box.claimed.length = some s ↔
    accept p slot.tree bs ∧ s.tree = some slot.tree ∧ slot.text = wanted := by
  unfold reopen
  split
  · rename_i a
    rw [StoredTree.reopenIff _ _ _ _ _ v]
    cases slot
    simp at a ⊢
    simp [a]
  · rename_i a
    simp [a]

theorem resume (origin : Nat) (xs ys : List Action) (u : Image)
    (h : let post := finish plan (empty origin) xs
      reopen p bs wanted slot plan origin post.store.q.done post.store.q.box.claimed.length = some u) :
    finish plan u ys = finish plan (empty origin) (xs++ys) := by
  dsimp only [reopen] at h
  split at h
  · exact StoredTree.resume _ _ _ _ _ _ _ h
  · contradiction

end StateFrame
#print axioms StateFrame.valid
#print axioms StateFrame.fits
#print axioms StateFrame.parts
#print axioms StateFrame.decoded
#print axioms StateFrame.complete
#print axioms StateFrame.changed
#print axioms StateFrame.first
#print axioms StateFrame.row
#print axioms StateFrame.forward
#print axioms StateFrame.anchored
#print axioms StateFrame.linked
#print axioms StateFrame.commitment
#print axioms StateFrame.widths
#print axioms StateFrame.unique
#print axioms StateFrame.determinism
#print axioms StateFrame.exact
#print axioms StateFrame.branch
#print axioms StateFrame.payload
#print axioms StateFrame.reduces
#print axioms StateFrame.refused
#print axioms StateFrame.committed
#print axioms StateFrame.unchanged
#print axioms StateFrame.preserves
#print axioms StateFrame.submitted
#print axioms StateFrame.input
#print axioms StateFrame.once
#print axioms StateFrame.progress
#print axioms StateFrame.posted
#print axioms StateFrame.output
#print axioms StateFrame.effects
#print axioms StateFrame.restored
#print axioms StateFrame.resume

namespace Composition
open History

-- An observed closed block. The actual queue contains no published outputs.
-- The durable test outbox separately records immediate local deliveries.
structure Witness where
  cash : Settlement.BlockCase
  events : List Causal.Event
  descriptors : List Immediate.Entry
  size : Nat

def sent (w : Witness) :=
  (Settlement.outbox w.cash.accounts).map (fun m => (m.id,m.fee))

def routes (w : Witness) :=
  w.descriptors.map (fun d => (d.key,d.fee))

def compatible (b : Successor.Candidate) (w : Witness) :=
  decide (w.cash.flow.block = b ∧ b.txs = w.events.map Causal.Event.tx ∧
    (Successor.evaluate b).code = 0) &&
    Settlement.accepted w.cash && Immediate.accept w.events w.descriptors w.size &&
    decide ((sent w).Perm (routes w))

def linked (prior : Option BalanceFlow.Balance) (w : Witness) :=
  w.cash.flow.block.first || decide (prior = some w.cash.flow.old)

variable {b : Successor.Candidate} {w : Witness} (ok : compatible b w)
include ok

theorem inputs : w.cash.flow.block = b ∧ b.txs = w.events.map Causal.Event.tx ∧
    (Successor.evaluate b).code = 0 := by
  simp only [compatible,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1.1.1

theorem settled : Settlement.accepted w.cash := by
  simp only [compatible,Bool.and_eq_true] at ok
  exact ok.1.1.2

theorem localOnly : Immediate.accept w.events w.descriptors w.size := by
  simp only [compatible,Bool.and_eq_true] at ok
  exact ok.1.2

theorem paths : Settlement.paths w.cash := by
  have h := settled ok
  simp only [Settlement.accepted,Bool.and_eq_true] at h
  exact h.1.1.1

theorem closed : Settlement.closed w.cash := by
  have h := settled ok
  simp only [Settlement.accepted,Bool.and_eq_true] at h
  exact h.1.1.2

theorem balanced : BalanceFlow.checked w.cash.flow := by
  have h := settled ok
  simp only [Settlement.accepted,Bool.and_eq_true] at h
  exact h.1.2

theorem routeFees : (sent w).Perm (routes w) := by
  simp only [compatible,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.2

theorem payment (key fee : Nat) :
    (∃ m ∈ Settlement.outbox w.cash.accounts, m.id = key ∧ m.fee = fee) ↔
    ∃ d ∈ w.descriptors, d.key = key ∧ d.fee = fee := by
  have h := (routeFees ok).mem_iff (a := (key,fee))
  simpa [sent,routes] using h

theorem forwarded :
    w.cash.flow.forwarded = (w.descriptors.map Immediate.Entry.collected).sum := by
  rw [← (Settlement.delivered (closed ok)).2,←Immediate.totalFees _ _ _ (localOnly ok)]
  simpa [sent,routes,Settlement.forwarding,Function.comp_def] using
    Settlement.sumPerm Prod.snd (routeFees ok)

theorem fees :
    w.cash.flow.collected = w.cash.flow.importedFees + w.cash.flow.created +
      (Successor.charge b + (w.descriptors.map Immediate.Entry.collected).sum) := by
  have h := (BalanceFlow.accounting _ (balanced ok)).2.2.2
  rw [←forwarded ok,←(inputs ok).1]
  exact h

theorem ids :
    (Successor.evaluate b).sent = w.descriptors.map Immediate.Entry.key := by
  rw [(Successor.accepted (Successor.initial 0).ledger b (inputs ok).2.2).2]
  exact Immediate.descriptorOrder _ _ _ (localOnly ok) _ (inputs ok).2.1

theorem ordered :
    w.size = 0 ∧ (Successor.evaluate b).sent.Nodup := by
  rw [ids ok]
  exact ⟨Immediate.emptyQueue _ _ _ (localOnly ok),Immediate.once _ _ _ (localOnly ok)⟩

theorem accounts (t : Block.Tx) :
    t ∈ b.txs ↔ ∃ g ∈ w.cash.accounts, ∃ i ∈ g.items, i.tx = t := by
  rw [←(inputs ok).1]
  exact Settlement.coverage (paths ok) t

theorem posting :
    Settlement.after w.cash.accounts + Successor.charge b +
      (w.descriptors.map Immediate.Entry.collected).sum =
    Settlement.before w.cash.accounts + w.cash.flow.returned := by
  rw [←forwarded ok,←(inputs ok).1,Nat.add_assoc]
  exact Settlement.touched (paths ok) (closed ok)

theorem unchangedFunds :
    w.cash.flow.old.accounts - Settlement.before w.cash.accounts =
    w.cash.flow.post.accounts - Settlement.after w.cash.accounts :=
  (Settlement.residue (settled ok)).2.2

omit ok

structure Request where
  report : Witness
  prior : Option BalanceFlow.Balance
  wanted : String
  source : Option StoredTree.Slot
  post : Rebind.Tree
  code : Nat
  durable : Bool

def ready (r : Request) (e : Entry) :=
  r.code == 0 && compatible e.candidate r.report && linked r.prior r.report &&
    (build e).any (fun t => same t r.post)

def submit (plan : Plan) (s : Image) (i : Nat) (r : Request) :=
  match plan[i]? with
  | none => s
  | some e =>
    if ready r e then StoredTree.submit s r.wanted r.source plan i r.durable else s

variable {plan : Plan} {s : Image} {i : Nat} {r : Request} {e : Entry}

theorem full : ready r e ↔
    r.code = 0 ∧ compatible e.candidate r.report ∧ linked r.prior r.report ∧
    build e = some r.post := by
  cases h : build e <;> simp [ready,h,identical,and_assoc]

theorem denied (bad : r.code ≠ 0) : submit plan s i r = s := by
  cases pos : plan[i]? with
  | none => simp [submit,pos]
  | some e => simp [submit,pos,ready,bad]

theorem refused (x : Refusal.Input) (eq : r.code = Refusal.reason x)
    (bad : Refusal.reason x ≠ 0) : submit plan s i r = s :=
  denied (eq.symm ▸ bad)

theorem retry (bad : r.code ≠ 0) (xs : List Action) :
    finish plan (submit plan s i r) xs = finish plan s xs := by rw [denied bad]

theorem blocked (pos : plan[i]? = some e)
    (bad : ¬ compatible e.candidate r.report ∨ ¬ linked r.prior r.report ∨
      build e ≠ some r.post) : submit plan s i r = s := by
  have h : ¬ ready r e := by rw [full];grind
  simp [submit,pos,h]

theorem authorized (pos : plan[i]? = some e) (admit : ready r e) :
    submit plan s i r = StoredTree.submit s r.wanted r.source plan i r.durable :=
  by simp [submit,pos,admit]

theorem viaFrame (pos : plan[i]? = some e) (admit : ready r e)
    (slot : StoredTree.Slot) (read : r.source = some slot)
    (packet : StateFrame.Packet) (bs : List Nat) (good : StateFrame.accept packet slot.tree bs) :
    submit plan s i r = StateFrame.submit packet bs s r.wanted slot plan i r.durable :=
  by rw [authorized pos admit,read,StateFrame.reduces good]

theorem projects :
    submit plan s i r = s ∨ submit plan s i r = persist plan s i r.durable := by
  cases pos : plan[i]? with
  | none => exact .inl (by simp [submit,pos])
  | some e =>
    by_cases a : ready r e
    · rw [authorized pos a]
      exact StoredTree.projects _ _ _ _ _ _
    · exact .inl (by simp [submit,pos,a])

theorem preserved (origin : Nat) (v : valid plan origin s) :
    valid plan origin (submit plan s i r) := by
  rcases projects (i:=i) (r:=r) (s:=s) (plan:=plan) with a|a
  · rwa [a]
  rw [a]
  exact kept _ _ _ _ _ v

theorem interrupted (bad : i ≠ s.store.q.done ∨ ¬r.durable) :
    submit plan s i r = s := by
  rcases projects (i:=i) (r:=r) (s:=s) (plan:=plan) with a|a
  · exact a
  exact a.trans (History.refused _ _ _ _ bad)

variable (pos : plan[i]? = some e) (change : submit plan s i r ≠ s)
include pos change

theorem accepted : ready r e := by
  apply Classical.byContradiction
  intro h
  exact change (by simp [submit,pos,h])

theorem applied : StoredTree.submit s r.wanted r.source plan i r.durable ≠ s :=
  fun h => change ((authorized pos (accepted pos change)).trans h)

theorem verified : compatible e.candidate r.report := (full.mp (accepted pos change)).2.1

theorem progress : i = s.store.q.done ∧ r.durable :=
  StoredTree.position _ _ _ _ _ _ (applied pos change)

theorem previous (more : ¬e.candidate.first) :
    r.prior = some r.report.cash.flow.old ∧
      r.source = some ⟨r.wanted,e.previous⟩ ∧ s.tree = some e.previous := by
  have h := (full.mp (accepted pos change)).2.2.1
  simp [linked,(inputs (verified pos change)).1,more] at h
  exact ⟨h,StoredTree.required _ _ _ _ _ _ _ (applied pos change) pos more⟩

theorem next (data : Cells.Inverse.Bytes e.evidence.data) :
    (submit plan s i r).tree = some r.post ∧
    (submit plan s i r).store.ledger.root = (Rebind.root r.post).hash := by
  rw [authorized pos (accepted pos change)]
  obtain ⟨t,a,b,c⟩ := StoredTree.successor _ _ _ _ _ _ _ (applied pos change) pos data
  have h := Option.some.inj (b.symm.trans (full.mp (accepted pos change)).2.2.2)
  subst t
  exact ⟨a,c⟩

theorem encoded (packet : StateFrame.Packet) (bs : List Nat)
    (a : StateFrame.accept packet r.post bs) (data : Cells.Inverse.Bytes e.evidence.data) :
    let t := submit plan s i r
    t.tree = some r.post ∧ t.store.ledger.root = (Rebind.root r.post).hash ∧
    StateFrame.read packet bs = some ([0],StateFrame.body packet r.post) :=
  ⟨(next pos change data).1,(next pos change data).2,StateFrame.decoded a⟩

theorem effects (v : s.store.q.box.valid) :
    let store := (submit plan s i r).store
    store.ledger = Successor.extend s.store.ledger e.candidate ∧
      store.q.box.claimed = s.store.q.box.claimed ∧
      store.q.box.pending = s.store.q.box.pending ++ r.report.descriptors.map Immediate.Entry.key ∧
      r.report.size = 0 := by
  rw [authorized pos (accepted pos change)]
  have ⟨a,b,c⟩ := StoredTree.effects _ _ _ _ _ _ _ (applied pos change) pos v
  rw [ids (verified pos change)] at c
  exact ⟨a,b,c,(ordered (verified pos change)).1⟩

theorem duplicate (xs : List Action) (other : Request) :
    let t := finish plan (submit plan s i r) xs
    submit plan t i other = t := by
  obtain ⟨eq,diff⟩ := StoredTree.published _ _ _ _ _ _ (applied pos change)
  rw [authorized pos (accepted pos change),eq]
  let t := finish plan (persist plan s i r.durable) xs
  rcases projects (r:=other) (plan:=plan) (s:=t) (i:=i) with a|a
  · exact a
  exact a.trans (History.once plan s i r.durable xs other.durable diff)

theorem collected (v : s.store.q.box.valid) :
    s.store.ledger.fees + r.report.cash.flow.collected =
      (submit plan s i r).store.ledger.fees +
      (r.report.descriptors.map Immediate.Entry.collected).sum +
      r.report.cash.flow.created + r.report.cash.flow.importedFees := by
  rw [(effects pos change v).1,fees (verified pos change)]
  simp only [Successor.extend]
  omega

theorem funds :
    let b := r.report.cash
    Settlement.after b.accounts + b.flow.post.validators =
      Settlement.before b.accounts + b.flow.old.validators + b.flow.created + b.flow.importedFees :=
  Settlement.validators (settled (verified pos change))

omit pos change

-- These actions share the receipt state and permit arbitrary late attempts.
inductive Action where
  | publish (index : Nat) (request : Request)
  | claim (index msg : Nat) (durable : Bool)

def handle (plan : Plan) (s : Image) : Action → Image
  | .publish p q => submit plan s p q
  | .claim p m d => update plan s (.acknowledge p m d)

def run (plan : Plan) (s : Image) (xs : List Action) := xs.foldl (handle plan) s

variable {xs ys : List Action} {origin : Nat}

theorem realize (plan : Plan) (s : Image) (xs : List Action) :
    ∃ ys, run plan s xs = finish plan s ys := by
  induction xs generalizing s with
  | nil => exact ⟨[],rfl⟩
  | cons a xs ih =>
    obtain ⟨ys,h⟩ := ih (handle plan s a)
    change run plan (handle plan s a) xs = _ at h
    change ∃ zs, run plan (handle plan s a) xs = finish plan s zs
    rw [h]
    cases a with
    | claim i m d => exact ⟨.acknowledge i m d::ys,rfl⟩
    | publish i r =>
      simp only [handle]
      rcases projects (r:=r) (plan:=plan) (s:=s) (i:=i) with e|e
      · exact ⟨ys,by rw [e]⟩
      exact ⟨.store i r.durable::ys,by rw [e];rfl⟩

theorem validState : valid plan origin (run plan (empty origin) xs) := by
  obtain ⟨zs,h⟩ := realize plan (empty origin) xs
  rw [h]
  exact start _ _ _

theorem split (plan : Plan) (s : Image) (xs ys : List Action) :
    run plan s (xs++ys) = run plan (run plan s xs) ys := List.foldl_append

theorem restart (plan : Plan) (origin : Nat) (xs ys : List Action) :
    let t := (run plan (empty origin) xs).store
    run plan (restore plan origin t.q.done t.q.box.claimed.length) ys =
      run plan (empty origin) (xs++ys) := by
  dsimp only
  rw [restored _ _ _ validState,split]

theorem cold (packet : StateFrame.Packet) (bs : List Nat) (wanted : String)
    (slot : StoredTree.Slot) (ok : StateFrame.accept packet slot.tree bs)
    (text : slot.text = wanted) (tree : (run plan (empty origin) xs).tree = some slot.tree) :
    let s := run plan (empty origin) xs
    StateFrame.reopen packet bs wanted slot plan origin s.store.q.done s.store.q.box.claimed.length =
      some s := (StateFrame.restored _ validState).mpr ⟨ok,tree,text⟩

theorem failed (origin done sent : Nat) (packet : StateFrame.Packet)
    (bs : List Nat) (wanted : String) (slot : StoredTree.Slot)
    (bad : ¬StateFrame.accept packet slot.tree bs ∨ slot.text ≠ wanted) :
    StateFrame.reopen packet bs wanted slot plan origin done sent = none := by
  unfold StateFrame.reopen
  split
  · rename_i a
    let image := restore plan origin done sent
    exact StoredTree.changedText image wanted slot.tree slot.text (bad.resolve_left (by simp [a]))
  · rfl

theorem recovered (plan : Plan) (origin : Nat) (xs ys : List Action)
    (packet : StateFrame.Packet) (bs : List Nat) (wanted : String) (slot : StoredTree.Slot)
    (post : Image) (ok : let s := run plan (empty origin) xs
      StateFrame.reopen packet bs wanted slot plan origin s.store.q.done s.store.q.box.claimed.length =
        some post) :
    run plan post ys = run plan (empty origin) (xs++ys) := by
  obtain ⟨zs,h⟩ := realize plan (empty origin) xs
  rw [split,h]
  rw [h] at ok
  have eq := StateFrame.resume (p:=packet) (bs:=bs) (wanted:=wanted) (slot:=slot) (plan:=plan)
    origin zs [] post ok
  rw [List.append_nil] at eq
  exact congrArg (fun s => run plan s ys) eq

theorem unique (blocks : (run plan (empty origin) xs).store.q.done =
      (run plan (empty origin) ys).store.q.done)
    (acks : (run plan (empty origin) xs).store.q.box.claimed.length =
      (run plan (empty origin) ys).store.q.box.claimed.length) :
    run plan (empty origin) xs = run plan (empty origin) ys := by
  obtain ⟨a,h⟩ := realize plan (empty origin) xs
  obtain ⟨b,k⟩ := realize plan (empty origin) ys
  rw [h,k] at blocks acks ⊢
  exact functional plan origin a b blocks acks

theorem once (p : plan[i]? = some e) (diff : submit plan s i r ≠ s)
    (xs : List Action) (other : Request) :
    let t := run plan (submit plan s i r) xs
    submit plan t i other = t := by
  obtain ⟨zs,h⟩ := realize plan (submit plan s i r) xs
  rw [h]
  exact duplicate p diff zs other

theorem partition (plan : Plan) (origin : Nat) (xs : List Action) :
    let t := (run plan (empty origin) xs).store
    t.ledger.applied ++ ((chain plan).drop t.q.done).flatMap Successor.ids =
      (chain plan).flatMap Successor.ids ∧
    t.ledger.fees + (((chain plan).drop t.q.done).map Successor.charge).sum =
      ((chain plan).map Successor.charge).sum ∧
    t.q.box.claimed ++ t.q.box.pending ++ ((chain plan).drop t.q.done).flatMap Successor.messages =
      (chain plan).flatMap Successor.messages := by
  obtain ⟨zs,h⟩ := realize plan (empty origin) xs
  rw [h]
  exact History.partition _ _ _

theorem rooted (ok : History.bytes plan) : present (run plan (empty origin) xs) := by
  obtain ⟨zs,h⟩ := realize plan (empty origin) xs
  rw [h]
  exact exposedRoot _ _ ok (Or.inl ⟨rfl,rfl⟩) zs

-- For linked entries the driver takes the balance from the previous
-- accepted row, including when the stored image has just been reopened.
theorem supply (atRow : plan[i]? = some e) (advanced : submit plan s i r ≠ s) :
    let b := r.report.cash.flow
    BalanceFlow.total b.post = BalanceFlow.total b.old + b.created + b.importedFees := by
  have h := funds atRow advanced
  have ⟨a,b,c⟩ := Settlement.residue (settled (verified atRow advanced))
  dsimp only [BalanceFlow.total] at h ⊢
  omega

theorem adjacent {f : Entry} {q : Request} {t : Image}
    (a : plan[i]? = some e) (b : plan[i+1]? = some f)
    (advance : submit plan s i r ≠ s) (more : ¬f.candidate.first)
    (checkpoint : t = submit plan s i r)
    (parent : q.prior = some r.report.cash.flow.post)
    (step : submit plan t (i+1) q ≠ t) (data : Cells.Inverse.Bytes e.evidence.data) :
    r.report.cash.flow.post = q.report.cash.flow.old ∧ r.post = f.previous := by
  obtain ⟨balances,_,tree⟩ := previous b step more
  rw [checkpoint] at tree
  exact ⟨Option.some.inj (parent.symm.trans balances),
    Option.some.inj ((next a advance data).1.symm.trans tree)⟩

theorem twoSteps {f : Entry} {q : Request} {t : Image}
    (a : plan[i]? = some e) (b : plan[i+1]? = some f)
    (advance : submit plan s i r ≠ s) (more : ¬f.candidate.first)
    (checkpoint : t = submit plan s i r)
    (parent : q.prior = some r.report.cash.flow.post)
    (step : submit plan t (i+1) q ≠ t) (data : Cells.Inverse.Bytes e.evidence.data) :
    let first := r.report.cash.flow
    let second := q.report.cash.flow
    BalanceFlow.total second.post = BalanceFlow.total first.old +
      first.created + first.importedFees + second.created + second.importedFees := by
  have h := (adjacent a b advance more checkpoint parent step data).1
  dsimp only
  rw [supply b step,←h,supply a advance]

end Composition
#print axioms Composition.inputs
#print axioms Composition.settled
#print axioms Composition.localOnly
#print axioms Composition.paths
#print axioms Composition.closed
#print axioms Composition.balanced
#print axioms Composition.routeFees
#print axioms Composition.payment
#print axioms Composition.forwarded
#print axioms Composition.fees
#print axioms Composition.ids
#print axioms Composition.ordered
#print axioms Composition.accounts
#print axioms Composition.posting
#print axioms Composition.unchangedFunds
#print axioms Composition.full
#print axioms Composition.denied
#print axioms Composition.refused
#print axioms Composition.retry
#print axioms Composition.blocked
#print axioms Composition.authorized
#print axioms Composition.viaFrame
#print axioms Composition.projects
#print axioms Composition.preserved
#print axioms Composition.interrupted
#print axioms Composition.accepted
#print axioms Composition.applied
#print axioms Composition.verified
#print axioms Composition.progress
#print axioms Composition.previous
#print axioms Composition.next
#print axioms Composition.encoded
#print axioms Composition.effects
#print axioms Composition.duplicate
#print axioms Composition.collected
#print axioms Composition.funds
#print axioms Composition.realize
#print axioms Composition.validState
#print axioms Composition.split
#print axioms Composition.restart
#print axioms Composition.cold
#print axioms Composition.failed
#print axioms Composition.recovered
#print axioms Composition.unique
#print axioms Composition.once
#print axioms Composition.partition
#print axioms Composition.rooted
#print axioms Composition.supply
#print axioms Composition.adjacent
#print axioms Composition.twoSteps

namespace Delivery
open QueueDelta

-- Served-state evidence for a neighbor's processed cursor and the sender
-- cutoff selected from the cursor's masterchain reference. In these
-- fixtures the processed range coincides with the owner shard.
structure Cursor where
  current : Nat
  dest : Nat
  envelope : Nat
  chain : Nat
  base : Nat
  span : Nat
  shard : Nat
  master : Nat
  sourceMaster : Nat
  lastLt : Nat
  lastHash : Nat
  sourceEnd : Nat
  neighborEnd : Nat
  deriving DecidableEq

structure Receipt where
  msg : Nat
  tag : Nat
  claimed : Nat
  cursor : Cursor
  deriving DecidableEq

def inside (c : Cursor) (address : Nat) :=
  address / 2^64 = c.chain ∧ c.base ≤ address % 2^64 ∧ address % 2^64 < c.base + c.span

instance (c : Cursor) (a : Nat) : Decidable (inside c a) := by unfold inside;infer_instance

def seen (c : Cursor) (i : Item) := decide (
  0 < c.span ∧ c.base + c.span ≤ 2^64 ∧ c.shard = c.base + c.span / 2 ∧
  c.dest = i.destination ∧ c.envelope = i.envelope ∧ inside c i.destination ∧
  (i.emitted < c.lastLt ∨ (i.emitted = c.lastLt ∧ i.msg ≤ c.lastHash)) ∧
  (inside c c.current ∨ i.stored < c.sourceEnd) ∧ c.master = c.sourceMaster)

def delayed (x : Change) := x.notes.filter (fun n => n.tag == 12 || n.tag == 13)

def confirm (x : Change) (n : Note) (p : Receipt) :=
  decide (p.msg = n.msg ∧ p.tag = n.tag ∧ p.claimed = p.cursor.neighborEnd) &&
    (left x n).any (seen p.cursor)

def cover (x : Change) : List Note → List Receipt → Bool
  | [],[] => true
  | n::ns,p::ps => confirm x n p && cover x ns ps
  | _,_ => false

def certified (x : Change) (ps : List Receipt) := accept x && cover x (delayed x) ps

variable {x : Change} {n : Note} {p : Receipt} {ps : List Receipt} {ns : List Note}
  {c : Cursor} {i : Item}

theorem owns (a : seen c i) : inside c i.destination := by
  simp only [seen,decide_eq_true_eq] at a
  exact a.2.2.2.2.2.1

theorem identity (a : seen c i) : c.dest = i.destination ∧ c.envelope = i.envelope := by
  simp only [seen,decide_eq_true_eq] at a
  exact ⟨a.2.2.2.1,a.2.2.2.2.1⟩

theorem timed (a : seen c i) :
    i.emitted < c.lastLt ∨ (i.emitted = c.lastLt ∧ i.msg ≤ c.lastHash) := by
  simp only [seen,decide_eq_true_eq] at a
  exact a.2.2.2.2.2.2.1

theorem notLater (a : seen c i) : i.emitted ≤ c.lastLt := by
  rcases timed a with h|⟨h,_⟩ <;> omega

theorem tie (a : seen c i) (t : i.emitted = c.lastLt) : i.msg ≤ c.lastHash := by
  rcases timed a with h|⟨_,h⟩ <;> omega

theorem cutoff (a : seen c i) (outside : ¬inside c c.current) : i.stored < c.sourceEnd := by
  simp only [seen,decide_eq_true_eq] at a
  exact a.2.2.2.2.2.2.2.1.resolve_left outside

theorem masterReference (a : seen c i) : c.master = c.sourceMaster := by
  simp only [seen,decide_eq_true_eq] at a
  exact a.2.2.2.2.2.2.2.2

theorem differentChain (a : seen c i) (remote : c.current / 2^64 ≠ c.chain) :
    i.stored < c.sourceEnd := cutoff a (fun h => remote h.1)

theorem identifiers (a : confirm x n p) :
    p.msg = n.msg ∧ p.tag = n.tag ∧ p.claimed = p.cursor.neighborEnd := by
  simp only [confirm,Bool.and_eq_true,decide_eq_true_eq] at a
  exact a.1

theorem witness (a : confirm x n p) :
    ∃ i, left x n = some i ∧ seen p.cursor i := by
  cases h : left x n with
  | none => simp [confirm,h] at a
  | some i => exact ⟨i,rfl,by simpa [confirm,h] using (Bool.and_eq_true _ _).mp a |>.2⟩

theorem removal (ok : accept x) (member : n ∈ x.notes) (a : confirm x n p) :
    ∃ i ∈ x.prior.rows, i ∉ x.post.rows ∧ i.stored < x.start ∧
      i.msg = p.msg ∧ i.envelope = p.cursor.envelope ∧ i.destination = p.cursor.dest ∧
      seen p.cursor i := by
  obtain ⟨i,l,h⟩ := witness a
  obtain ⟨old,fresh,lt⟩ := removedAt x n i ok member l
  exact ⟨i,old,fresh,lt,(leftKey x n i l).trans (identifiers a).1.symm,
    (identity h).2.symm,(identity h).1.symm,h⟩

theorem exactOrder (h : cover x ns ps) :
    ps.map (fun r => (r.msg,r.tag)) = ns.map (fun d => (d.msg,d.tag)) := by
  induction ns generalizing ps with
  | nil => cases ps <;> simp [cover] at *
  | cons n ns ih =>
    cases ps with
    | nil => simp [cover] at h
    | cons p ps =>
      simp only [cover,Bool.and_eq_true] at h
      simp only [List.map_cons,(identifiers h.1).1,(identifiers h.1).2.1,ih h.2]

theorem count (h : cover x ns ps) : ps.length = ns.length := by
  simpa using congrArg List.length (exactOrder h)

theorem required (h : cover x ns ps) (member : n ∈ ns) :
    ∃ p ∈ ps, confirm x n p := by
  induction ns generalizing ps with
  | nil => simp at member
  | cons d ds ih =>
    cases ps with
    | nil => simp [cover] at h
    | cons p ps =>
      simp only [cover,Bool.and_eq_true] at h
      rcases List.mem_cons.mp member with rfl|m
      · exact ⟨p,by simp,h.1⟩
      obtain ⟨q,mq,a⟩ := ih h.2 m
      exact ⟨q,List.mem_cons_of_mem _ mq,a⟩

theorem sufficient (h : cover x ns ps) (member : p ∈ ps) :
    ∃ n ∈ ns, confirm x n p := by
  induction ps generalizing ns with
  | nil => simp at member
  | cons q qs ih =>
    cases ns with
    | nil => simp [cover] at h
    | cons n ns =>
      simp only [cover,Bool.and_eq_true] at h
      rcases List.mem_cons.mp member with rfl|m
      · exact ⟨n,by simp,h.1⟩
      obtain ⟨d,md,a⟩ := ih h.2 m
      exact ⟨d,List.mem_cons_of_mem _ md,a⟩

theorem delayedIff : n ∈ delayed x ↔ n ∈ x.notes ∧ (n.tag = 12 ∨ n.tag = 13) := by
  simp [delayed]

theorem delivery (ok : certified x ps) (member : n ∈ x.notes)
    (tag : n.tag = 12 ∨ n.tag = 13) :
    ∃ p ∈ ps, p.msg = n.msg ∧ p.tag = n.tag ∧ p.claimed = p.cursor.neighborEnd ∧
      ∃ i ∈ x.prior.rows, i ∉ x.post.rows ∧ i.stored < x.start ∧
        i.msg = p.msg ∧ i.envelope = p.cursor.envelope ∧ i.destination = p.cursor.dest ∧
        seen p.cursor i := by
  simp only [certified,Bool.and_eq_true] at ok
  obtain ⟨p,m,h⟩ := required ok.2 (delayedIff.mpr ⟨member,tag⟩)
  obtain ⟨u,v,w⟩ := identifiers h
  exact ⟨p,m,u,v,w,removal ok.1 member h⟩

def authorize (op : Attempt) (ps : List Receipt) :=
  { op with approved := op.approved && certified op.candidate.change ps }

variable (plan : List Snapshot) (op : Attempt) (cursor : Nat) (r : List Receipt)

theorem refuses (bad : ¬certified op.candidate.change r) :
    advance plan (authorize op r) cursor = cursor :=
  refused _ _ _ (Or.inl (by simp [authorize,bad]))

theorem unchanged (bad : ¬certified op.candidate.change r) :
    pending plan (advance plan (authorize op r) cursor) = pending plan cursor ∧
    installed plan (advance plan (authorize op r) cursor) = installed plan cursor :=
  QueueDelta.unchanged _ _ _ (refuses plan op cursor r bad)

theorem retains (ok : certified op.candidate.change r) : authorize op r = op := by
  simp [authorize,ok]

theorem authorized (progress : advance plan (authorize op r) cursor ≠ cursor) :
    certified op.candidate.change r :=
  Classical.byContradiction (fun bad => progress (refuses plan op cursor r bad))

theorem noRetry (progress : advance plan (authorize op r) cursor ≠ cursor)
    (later : List Attempt) (other : List Receipt) :
    let t := finish plan later (advance plan (authorize op r) cursor)
    advance plan (authorize op other) t = t := by
  exact Recovery.once (e:=event plan (authorize op r)) progress (later.map (event plan))
    (event plan (authorize op other)) rfl

end Delivery
namespace Delivery
open QueueDelta

-- Four independently observed blocks can refer to the same message
-- without having consecutive shard heights or a common queue root.
structure Relay where
  msg : Nat
  first : Nat
  second : Nat
  via : Nat
  dest : Nat
  emitted : Nat
  sent : Nat
  received : Nat
  amount : Nat
  original : Nat
  initial : Nat
  remaining : Nat
  offered : Nat
  imported : Nat
  exported : Nat
  delivered : Nat
  transit : Nat
  collected : Nat
  fraction : Nat

variable (r : Relay) (a b f d : Change) (p : Receipt)

def source : Item := ⟨r.via,r.msg,r.first,r.emitted,r.emitted⟩
def onward : Item := ⟨r.dest,r.msg,r.second,r.emitted,b.start⟩

def priced := decide (
  r.fraction < 2^16 ∧ r.original = r.initial ∧
  r.transit = r.initial*r.fraction / 2^16 ∧ r.remaining + r.transit = r.initial ∧
  r.collected = r.remaining ∧ r.offered = r.amount + r.initial ∧
  r.imported = r.offered ∧ r.exported = r.amount + r.remaining ∧
  r.delivered = r.exported)

def chronology := decide (
  a.start ≤ r.sent ∧ r.sent < r.emitted ∧ r.emitted < a.stop ∧
  a.stop ≤ b.start ∧ b.stop ≤ f.start ∧ f.start ≤ r.received ∧ r.received < f.stop ∧
  b.stop ≤ p.claimed ∧ p.claimed < d.start)

def origin : Note := ⟨r.msg,1,r.first,0,0⟩
def transitNote : Note := ⟨r.msg,3,r.second,0,0⟩

def relay :=
  priced r && chronology r a b f d p &&
    decide (source r ∈ ins a ∧ onward r b ∈ ins b ∧ source r ∈ out d ∧
      r.first ≠ r.second ∧ r.via ≠ r.dest ∧
      p.msg = r.msg ∧ p.cursor.envelope = r.first ∧ p.cursor.dest = r.via ∧
      p.tag = 13 ∧ origin r ∈ a.notes ∧ transitNote r ∈ b.notes) && certified d [p] && accept a && accept b && accept f

variable (ok : relay r a b f d p)
include ok

theorem prices : priced r := by
  simp only [relay,Bool.and_eq_true] at ok
  exact ok.1.1.1.1.1.1

theorem times : chronology r a b f d p := by
  simp only [relay,Bool.and_eq_true] at ok
  exact ok.1.1.1.1.1.2

theorem route :
    source r ∈ ins a ∧ onward r b ∈ ins b ∧ source r ∈ out d ∧
      r.first ≠ r.second ∧ r.via ≠ r.dest ∧
      p.msg = r.msg ∧ p.cursor.envelope = r.first ∧ p.cursor.dest = r.via ∧
      p.tag = 13 ∧ origin r ∈ a.notes ∧ transitNote r ∈ b.notes := by
  simp only [relay,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1.1.1.1.2

theorem checks : certified d [p] ∧ accept a ∧ accept b ∧ accept f := by
  simp only [relay,Bool.and_eq_true] at ok
  exact ⟨ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩

theorem splitFee :
    r.original = r.transit + r.collected ∧
      r.transit = r.original * r.fraction / 2^16 ∧ r.fraction < 2^16 := by
  have h := prices r a b f d p ok
  simp only [priced,decide_eq_true_eq] at h
  rw [h.2.1]
  refine ⟨?_,h.2.2.1,h.1⟩
  omega

theorem charge :
    r.imported = r.exported + r.transit ∧ r.delivered = r.amount + r.collected ∧
    r.offered = r.amount + r.transit + r.collected := by
  have h := prices r a b f d p ok
  simp only [priced,decide_eq_true_eq] at h
  omega

theorem balance :
    r.offered - r.transit - r.collected = r.amount ∧
    r.transit ≤ r.imported ∧ r.collected ≤ r.delivered := by
  have h := charge r a b f d p ok
  omega

theorem order :
    r.sent < r.emitted ∧ r.emitted < b.start ∧ b.start < r.received ∧
    b.start < p.claimed ∧ p.claimed < d.start := by
  have h := times r a b f d p ok
  simp only [chronology,decide_eq_true_eq] at h
  have t := during b _ (checks r a b f d p ok).2.2.1 (route r a b f d p ok).2.1
  omega

theorem exported :
    source r ∈ a.post.rows ∧ source r ∉ a.prior.rows ∧
    onward r b ∈ b.post.rows ∧ onward r b ∉ b.prior.rows := by
  obtain ⟨x,y,_⟩ := route r a b f d p ok
  exact ⟨((added a _).mp x).1,((added a _).mp x).2,(added b _).mp y⟩

theorem removedLater :
    source r ∈ d.prior.rows ∧ source r ∉ d.post.rows :=
  (removed d _).mp (route r a b f d p ok).2.2.1

theorem acknowledged :
    ∃ n ∈ d.notes, n.tag = 13 ∧ n.msg = r.msg ∧ confirm d n p := by
  have h := (checks r a b f d p ok).1
  simp only [certified,Bool.and_eq_true] at h
  obtain ⟨n,m,v⟩ := sufficient h.2 (p:=p) (by simp)
  obtain ⟨u,w,_⟩ := identifiers v
  obtain ⟨_,_,_,_,_,eq,_,_,tag,_,_⟩ := route r a b f d p ok
  exact ⟨n,(delayedIff.mp m).1,w.symm.trans tag,u.symm.trans eq,v⟩

theorem stable :
    p.claimed = p.cursor.neighborEnd ∧ p.msg = r.msg ∧
      p.cursor.dest = r.via ∧ p.cursor.envelope = r.first := by
  obtain ⟨_,_,_,_,_,eq,env,via,_⟩ := route r a b f d p ok
  obtain ⟨n,_,_,_,v⟩ := acknowledged r a b f d p ok
  exact ⟨(identifiers v).2.2,eq,via,env⟩

theorem originQueue :
    ∃ i ∈ a.post.rows, right a (origin r) = some i ∧ i.msg = r.msg ∧
      i.envelope = r.first ∧ i.stored = i.emitted := by
  obtain ⟨_,_,_,_,_,_,_,_,_,mem,_⟩ := route r a b f d p ok
  simpa [origin] using (queued a (origin r) (checks r a b f d p ok).2.1 mem (Or.inl rfl)).2

theorem transitQueue :
    ∃ i ∈ b.post.rows, right b (transitNote r) = some i ∧ i.msg = r.msg ∧
      i.envelope = r.second ∧ i.stored = b.start := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,mem⟩ := route r a b f d p ok
  simpa [transitNote] using
    (queued b (transitNote r) (checks r a b f d p ok).2.2.1 mem (Or.inr rfl)).2

theorem changedHop :
    (source r).msg = (onward r b).msg ∧ (source r).emitted = (onward r b).emitted ∧
      (source r).envelope ≠ (onward r b).envelope ∧
      (source r).destination ≠ (onward r b).destination := by
  obtain ⟨_,_,_,a,b,_⟩ := route r a b f d p ok
  exact ⟨rfl,rfl,a,b⟩

end Delivery
#print axioms Delivery.owns
#print axioms Delivery.identity
#print axioms Delivery.timed
#print axioms Delivery.notLater
#print axioms Delivery.tie
#print axioms Delivery.cutoff
#print axioms Delivery.masterReference
#print axioms Delivery.differentChain
#print axioms Delivery.identifiers
#print axioms Delivery.witness
#print axioms Delivery.removal
#print axioms Delivery.exactOrder
#print axioms Delivery.count
#print axioms Delivery.required
#print axioms Delivery.sufficient
#print axioms Delivery.delayedIff
#print axioms Delivery.delivery
#print axioms Delivery.refuses
#print axioms Delivery.unchanged
#print axioms Delivery.retains
#print axioms Delivery.authorized
#print axioms Delivery.noRetry
#print axioms Delivery.prices
#print axioms Delivery.times
#print axioms Delivery.route
#print axioms Delivery.checks
#print axioms Delivery.splitFee
#print axioms Delivery.charge
#print axioms Delivery.balance
#print axioms Delivery.order
#print axioms Delivery.exported
#print axioms Delivery.removedLater
#print axioms Delivery.acknowledged
#print axioms Delivery.stable
#print axioms Delivery.originQueue
#print axioms Delivery.transitQueue
#print axioms Delivery.changedHop
