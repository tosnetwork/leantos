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
