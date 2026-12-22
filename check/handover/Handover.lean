import Finality
open Simplex

namespace Handover
structure Epoch where
  session : Nat
  version : Nat
  deriving DecidableEq

def accepts (current message : Epoch) : Bool := decide (current = message)

theorem stale (old next : Epoch)
    (h : old.session ≠ next.session ∨ old.version ≠ next.version) :
    accepts next old = false := by
  simp [accepts]
  intro eq
  subst next
  simp at h

-- A boundary block uniquely commits to the next descriptor (including
-- validator keys and weights). The boundary slot is fixed before voting.
variable {H : Type} {Y : Simplex.System H} {S : Y.State}

theorem transition (safe : Y.committee.SafeFaults Y.byz)
    (run : System.Reachable S) (descriptor : Cand H → Epoch × Simplex.System H)
    {a b : Cand H} (va : Finality.View S a) (vb : Finality.View S b)
    (slot : a.slot = b.slot)
    {xs ys} (ha : Finality.History Y a xs) (hb : Finality.History Y b ys) :
    descriptor a = descriptor b ∧ xs = ys := by
  have same := System.finalized_unique safe run
    (Finality.authenticated va) (Finality.authenticated vb) slot
  subst b
  exact ⟨rfl,Finality.unique ha hb⟩

theorem extension (safe : Y.committee.SafeFaults Y.byz)
    (run : System.Reachable S) {a b : Cand H}
    (va : Finality.View S a) (vb : Finality.View S b) (prior : a.slot ≤ b.slot)
    {xs ys} (ha : Finality.History Y a xs) (hb : Finality.History Y b ys)
    (past future : List (Cand H)) :
    past ++ xs <+: past ++ ys ++ future := by
  obtain ⟨zs,h⟩ := Finality.historyPrefix
    (System.agreement safe run (Finality.authenticated va) (Finality.authenticated vb) prior) ha hb
  exact ⟨zs ++ future, by simp [← h, List.append_assoc]⟩

theorem successor (previous : List (Cand H)) (safe : Y.committee.SafeFaults Y.byz)
    (run : System.Reachable S) {a b : Cand H}
    (va : Finality.View S a) (vb : Finality.View S b)
    {xs ys} (ha : Finality.History Y a xs) (hb : Finality.History Y b ys) :
    (previous ++ xs <+: previous ++ ys) ∨ (previous ++ ys <+: previous ++ xs) := by
  rcases Finality.safety safe run va vb ha hb with ⟨zs,h⟩ | ⟨zs,h⟩
  · exact Or.inl ⟨zs,by simp [← h]⟩
  · exact Or.inr ⟨zs,by simp [← h]⟩

-- Synchronous windows after stabilization. Propagation and local work
-- are independent delays per voter and per phase. Everyone observes a
-- broadcast no later than its delivery time. A notarization must exist
-- before final voting starts.
structure Window (c : Committee) where
  start : Nat
  slot : Nat
  timeout : Nat
  eligible : Fin c.n → Prop
  proposal : Fin c.n → Nat
  scheduleN : Fin c.n → Nat
  propagateN : Fin c.n → Nat
  scheduleF : Fin c.n → Nat
  propagateF : Fin c.n → Nat

variable {c : Committee}
def notices (w : Window c) (time : Nat) (i : Fin c.n) : Prop :=
  w.eligible i ∧ w.start + w.proposal i + w.scheduleN i + w.propagateN i ≤ time

def finalized (w : Window c) (time : Nat) : Prop :=
  time ≤ w.start + w.timeout ∧
  c.Quorum (fun i => w.eligible i ∧ ∃ t, c.Quorum (notices w t) ∧
    notices w t i ∧ t + w.scheduleF i + w.propagateF i ≤ time)

structure Good (w : Window c) (live : Fin c.n → Prop) (net work : Nat) : Prop where
  eligible : ∀ i, live i → w.eligible i
  delays : ∀ i, live i → w.proposal i ≤ net ∧ w.scheduleN i ≤ work ∧
    w.propagateN i ≤ net ∧ w.scheduleF i ≤ work ∧ w.propagateF i ≤ net
  duration : 3*net + 2*work ≤ w.timeout

theorem completes (w : Window c) (live : Fin c.n → Prop)
    (quorum : c.Quorum live) (net work : Nat) (good : Good w live net work) :
    finalized w (w.start + 3*net + 2*work) := by
  let t := w.start + 2*net + work
  have all : ∀ i, live i → notices w t i := by
    intro i hi
    obtain ⟨hp,hn,hd,_,_⟩ := good.delays i hi
    exact ⟨good.eligible i hi, by unfold t; omega⟩
  constructor
  · have := good.duration
    omega
  · apply quorum.mono
    intro i hi
    obtain ⟨_,_,_,hw,hp⟩ := good.delays i hi
    exact ⟨good.eligible i hi,t,quorum.mono all,all i hi,by unfold t; omega⟩

-- The environment promises recurring opportunities, not successful votes.
theorem progress (live faulty : Fin c.n → Prop)
    (honest : ∀ i, live i → ¬ faulty i) (quorum : c.Quorum live)
    (net work gst : Nat) (windows : Nat → Window c)
    (fair : ∀ time slot, ∃ j, time ≤ (windows j).start ∧ slot ≤ (windows j).slot ∧
      Good (windows j) (fun i => live i ∧ ¬ faulty i) net work) :
    ∀ time slot, ∃ j finish, time ≤ (windows j).start ∧ gst ≤ (windows j).start ∧
      slot ≤ (windows j).slot ∧ finalized (windows j) finish := by
  intro time slot
  obtain ⟨j,ht,hs,g⟩ := fair (max time gst) slot
  exact ⟨j,_,by omega,by omega,hs,completes _ _
    (quorum.mono fun i hi => ⟨hi,honest i hi⟩) net work g⟩

def unit : Committee := ⟨1,fun _ => 1⟩
def periodic (i : Nat) : Window unit :=
  ⟨6*i,i,5,fun _ => True,fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1⟩

theorem recurring (time slot : Nat) :
    ∃ j, time ≤ (periodic j).start ∧ slot ≤ (periodic j).slot ∧
      Good (periodic j) (fun _ => True) 1 1 := by
  refine ⟨time+slot,by simp [periodic]; omega,by simp [periodic],?_⟩
  constructor <;> simp [periodic]

end Handover
#print axioms Handover.stale
#print axioms Handover.transition
#print axioms Handover.extension
#print axioms Handover.successor
#print axioms Handover.completes
#print axioms Handover.progress
#print axioms Handover.recurring

namespace Handover
variable {H : Type} {Y : Simplex.System H}

-- The event projection assumes broadcasts counted by the schedule are
-- authenticated final votes in the signed history by the observation time.
theorem observed (w : Window Y.committee) (time : Nat) (s : Y.State) (candidate : Cand H)
    (finish : finalized w time)
    (signed : ∀ i, w.eligible i → ∀ t, Y.committee.Quorum (notices w t) →
      notices w t i → t + w.scheduleF i + w.propagateF i ≤ time →
      s i (.finalize candidate)) :
    System.Cert s (.finalize candidate) := by
  apply finish.2.mono
  rintro i ⟨he,t,hq,hn,ht⟩
  exact signed i he t hq hn ht

theorem unitQuorum : unit.Quorum (fun _ => True) := by
  simp [Committee.Quorum, Committee.total, Committee.weigh, unit,
    (show List.finRange 1 = [0] from rfl), weighList, threshold]

theorem resumes : finalized (periodic 1) 11 := by
  exact completes (periodic 1) _ unitQuorum 1 1 (by constructor <;> simp [periodic])

theorem stalled : ¬ finalized {periodic 0 with timeout := 0} 0 := by
  simp [finalized, Committee.Quorum, Committee.total, Committee.weigh, periodic, unit,
    (show List.finRange 1 = [0] from rfl), weighList, threshold]

end Handover
#print axioms Handover.observed
#print axioms Handover.unitQuorum
#print axioms Handover.resumes
#print axioms Handover.stalled

namespace Handover
-- The online set and delay bounds can change at every opportunity.
theorem changing (comm : Nat → Simplex.Committee)
    (windows : ∀ j, Window (comm j)) (online faulty : ∀ j, Fin (comm j).n → Prop)
    (honest : ∀ j i, online j i → ¬ faulty j i)
    (gst : Nat)
    (fair : ∀ time slot, ∃ j net work, time ≤ (windows j).start ∧ slot ≤ (windows j).slot ∧
      (comm j).Quorum (online j) ∧
      Good (windows j) (fun i => online j i ∧ ¬ faulty j i) net work) :
    ∀ time slot, ∃ j finish, time ≤ (windows j).start ∧ gst ≤ (windows j).start ∧
      slot ≤ (windows j).slot ∧ finalized (windows j) finish := by
  intro time slot
  obtain ⟨j,net,work,ht,hs,hq,g⟩ := fair (max time gst) slot
  exact ⟨j,_,by omega,by omega,hs,completes _ _
    (hq.mono fun i hi => ⟨hi,honest j i hi⟩) net work g⟩

end Handover
#print axioms Handover.changing
