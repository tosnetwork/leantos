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
