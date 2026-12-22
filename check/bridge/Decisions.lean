-- Appended to the generated shared terms by check/decision_map.py.
open Simplex RATOS

def kind {H : Type} : SlotVote H → Nat
  | .notarize _ => 0
  | .finalize _ => 1
  | .skip => 2

def same {H : Type} [DecidableEq H] : SlotVote H → SlotVote H → Bool
  | .skip, _ | _, .skip => false
  | .notarize x, .notarize y | .notarize x, .finalize y
  | .finalize x, .notarize y | .finalize x, .finalize y => decide (x = y)

theorem vote {H : Type} [DecidableEq H] (x y : SlotVote H) :
    common_pair (kind x) (kind y) (same x y) =
    (if incompatible x y then 2 else if x = y then 1 else 0) := by
  cases x <;> cases y <;> simp [common_pair,kind,same,incompatible] <;> grind

-- through covers the slot precisely when the full open interval is marked.
theorem mapped (slot a f e t mask : Nat) (o : Bool)
    (he : e ≤ 2) (hc : (slot ≤ t) ↔ (List.range (slot-a)).all (fun i => mask.testBit i) = true) :
    common_parent slot a f o e t = RATOS.parent slot a f o.toNat e mask := by
  unfold common_parent RATOS.parent
  cases o <;> simp only [Bool.toNat] <;> grind

theorem recover : ∀ p : Fin 9, common_recover p = RATOS.step p 9 := by decide

theorem step : ∀ p : Fin 9, ∀ e : Fin 11, common_step p e = RATOS.step p e := by decide

theorem restart : ∀ p : Fin 9, ∀ b : Bool,
    common_action (common_recover p) b = Restart.action p b := by decide

theorem advance (d i n : Nat) (linked durable : Bool) :
    common_next d i n linked durable = Recovery.advance n d ⟨i,linked,durable⟩ := by
  unfold common_next Recovery.advance
  grind

open Simplex.Trace

theorem approval {H : Type} [DecidableEq H] {X : Setting H} (L : Votes X)
    (i : Fin X.n) (v : Vote H) (honest : X.byz i = false) :
    (match v with
      | .notarize c => common_approve 0 (freeB L i v) (readyB L (X.parentOf c) c.slot) false
      | .finalize c => common_approve 1 (freeB L i v) false (certB L (.notarize c))
      | .skip _ => common_approve 2 (freeB L i v) false false) =
    (allowed L i v).toNat := by
  cases v <;> simp [allowed,honest,common_approve] <;> split <;> simp_all [Bool.toNat] <;> grind

theorem handoff (x y : Handover.Epoch) (f a : Bool) :
    common_admit f a x.session x.version y.session y.version =
    (f && a && Handover.accepts x y).toNat := by
  cases x; cases y; cases f <;> cases a <;>
    simp [Handover.accepts,common_admit,Bool.toNat] <;> grind

theorem timing (e q : Bool) (d w t : Nat) :
    common_window e q d w t = (e && q && decide (3*d + 2*w ≤ t)).toNat := by
  cases e <;> cases q <;> simp [common_window,Bool.toNat] <;> grind

theorem progress {c : Committee} (w : Handover.Window c) (live : Fin c.n → Prop)
    (quorum : c.Quorum live) (d p : Nat) (good : Handover.Good w live d p) :
    common_window true true d p w.timeout = 1 ∧
    Handover.finalized w (w.start + 3*d + 2*p) := by
  exact ⟨by simp [timing,good.duration], Handover.completes w live quorum d p good⟩

theorem order (a b ta tb : Nat) :
    common_first a b ta tb = (if Elector.before a b ta tb then 1 else 2) := by
  simp [common_first,Elector.before]
  grind

theorem pick (x y f : Nat) : common_pick x y f = Elector.choose x y f := by
  unfold common_pick Elector.choose
  grind

theorem share (v p n : Nat) : common_share v p n = Elector.bonus v p n := rfl

theorem release (s : Elector.Account) (clock maturity epoch stake reward : Nat)
    (active : Bool) (held : stake ≤ s.locked) :
    (if common_release clock maturity active (decide (epoch ∈ s.paid)) = 1
      then Elector.exit s epoch stake reward else s) =
    (if maturity ≤ clock ∧ active = false then Elector.exit s epoch stake reward else s) := by
  cases active <;> simp [common_release, Elector.exit, held] <;> grind

theorem link (p t : Block.Tx) :
    common_chain t.before t.prior t.lt p.after p.hash p.lt =
    (Block.linked t (some p)).toNat := by
  simp [common_chain,Block.linked,Bool.toNat]
  grind

theorem charge (s : Block.State) (t : Block.Tx) (ok : (Block.step s t).code = 0) :
    common_charge s.fees t.fee = (Block.step s t).fees :=
  (Block.applied s t ok).2.2.2.1.symm

theorem commit (s : Block.State) (old post : Nat) :
    (common_commit (decide (s.code = 0)) old post,common_commit (decide (s.code = 0)) 0 s.fees) =
    ((Block.publish old post s).1,(Block.publish old post s).2.1) := by
  simp [common_commit,Block.publish]
  split <;> simp
open Certificates

theorem insertWeight {n : Nat} (w : Fin n → Nat) (ids : List Nat)
    (i : Fin n) (fresh : i.val ∉ ids) (xs : List (Fin n)) (nd : xs.Nodup) :
    tally w (i.val :: ids) xs =
    tally w ids xs + (if i ∈ xs then w i else 0) := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    by_cases same : x = i
    · subst x
      simp [tally,ih rest,fresh,out,Nat.add_comm]
    · have ne : x.val ≠ i.val := fun h => same (Fin.ext h)
      simp [tally,ih rest,ne,Ne.symm same,Nat.add_assoc]

theorem newWeight (c : Committee) (ids : List Nat) (i : Fin c.n)
    (fresh : i.val ∉ ids) :
    weight c (i.val::ids) = weight c ids + c.weight i := by
  unfold weight
  rw [insertWeight _ _ i fresh _ (List.nodup_finRange _)]
  simp [List.mem_finRange]

theorem appendId (c : Committee) (ids : List Nat) (prior : Certificates.valid c ids)
    (i : Nat) (w : Nat) (lookup : ∀ h : i < c.n, w = c.weight ⟨i,h⟩) :
    common_admitId i c.n (decide (i ∈ ids)) (weight c ids) w =
      (if Certificates.valid c (i::ids) then 1 else 0) := by
  obtain ⟨nd,pos,_⟩ := prior
  by_cases bound : i < c.n
  · by_cases seen : i ∈ ids
    · simp [common_admitId,Certificates.valid,seen]
    · have hw := newWeight c ids ⟨i,bound⟩ seen
      simp [common_admitId, Certificates.valid, bound, seen, nd, hw, lookup bound,cap]
      grind
  · simp [common_admitId,Certificates.valid,bound]

theorem numeric (c : Committee) (ids : List Nat) (total : Nat) :
    Certificates.passes c total ids ↔
    Certificates.valid c ids ∧ common_enough (weight c ids) total = 1 := by
  rw [Certificates.exact_gate]
  simp [common_enough]

theorem bounds (t f d : Nat) :
    2 * common_safe t f + common_enough (t - (f+d)) t = Certificates.bounds t f d := by
  unfold common_safe common_enough common_q Certificates.bounds threshold
  split <;> split <;> split <;> omega

theorem tallyStep (c : Committee) (ids : List Nat) (prior : Certificates.valid c ids)
    (i w : Nat) (lookup : ∀ h : i < c.n, w = c.weight ⟨i,h⟩) :
    (if common_admitId i c.n (decide (i ∈ ids)) (weight c ids) w = 1
      then weight c ids + w else weight c ids) =
    (if Certificates.valid c (i::ids) then weight c (i::ids) else weight c ids) := by
  rw [appendId c ids prior i w lookup]
  by_cases accepted : Certificates.valid c (i::ids)
  · have fresh := (List.nodup_cons.mp accepted.1).1
    obtain ⟨h,_⟩ := accepted.2.1 i (by simp)
    simp [accepted, lookup h, newWeight c ids ⟨i,h⟩ fresh]
  · simp [accepted]

theorem poolFresh (s : Pool.State) (e : Pool.Event) :
    common_fresh e.a e.b (decide (e.a ∈ s.spent)) (decide (e.b ∈ s.spent)) = 1 ↔
    e.a ≠ e.b ∧ e.a ∉ s.spent ∧ e.b ∉ s.spent := by
  simp [common_fresh]
  grind

theorem poolPayment (p op : Nat) :
    common_movePayment p op = (Payments.edge p op).getD 5 := by
  unfold common_movePayment Payments.edge
  grind [Option.getD]

theorem poolCash (old credit paid out carry result : Nat)
    (budget : paid + out + carry ≤ old + credit)
    (flow : result + paid + out + carry = old + credit) :
    result = old + credit - (paid + out + carry) := by
  have := Pool.cash old credit paid out carry budget
  omega

theorem poolRoute (p op : Nat) (hi : op ≤ 6) :
    common_route p op =
      (if op < 3 then p else
       match Payments.edge p op with
       | none => 3
       | some q => if q ≥ 3 then 0 else q) := by
  unfold common_route Payments.edge
  grind

def eligible (s : Pool.State) (e : Pool.Event) : Bool :=
  e.valid && (!decide (Pool.spends e) ||
    decide (common_fresh e.a e.b (decide (e.a ∈ s.spent)) (decide (e.b ∈ s.spent)) = 1))

def viewPool (s : Pool.State) := (s.debt,s.leaves,s.index,s.held,s.stage)

theorem poolApply (s : Pool.State) (e : Pool.Event)
    (phase : s.stage ≤ 2) (lo : 1 ≤ e.op) (hi : e.op ≤ 6) :
    let accept := common_allowed e.op s.debt s.leaves s.index s.held s.stage
      e.amount e.fee e.backing (eligible s e)
    (accept, if accept = 1 then
       (common_delta e.op s.debt e.amount e.fee,
        s.leaves + common_leaves e.op e.amount e.fee,
        s.index + common_spend e.op, common_reserve e.op s.held, common_route s.stage e.op)
      else viewPool s) =
    ((Pool.step s e).1.toNat, viewPool (Pool.step s e).2) := by
  have ops : e.op = 1 ∨ e.op = 2 ∨ e.op = 3 ∨ e.op = 4 ∨ e.op = 5 ∨ e.op = 6 := by omega
  rcases ops with h|h|h|h|h|h <;>
    simp [Pool.step, Pool.proposes, Pool.admitted, viewPool, common_allowed, eligible,
      poolFresh, Pool.spends, common_delta, common_leaves, common_spend, common_reserve,
      common_route, common_shape, h, Bool.toNat] <;> grind
end DecisionMap
#print axioms DecisionMap.vote
#print axioms DecisionMap.mapped
#print axioms DecisionMap.recover
#print axioms DecisionMap.step
#print axioms DecisionMap.restart
#print axioms DecisionMap.advance
#print axioms DecisionMap.approval
#print axioms DecisionMap.handoff
#print axioms DecisionMap.timing
#print axioms DecisionMap.progress
#print axioms DecisionMap.order
#print axioms DecisionMap.pick
#print axioms DecisionMap.share
#print axioms DecisionMap.release
#print axioms DecisionMap.link
#print axioms DecisionMap.charge
#print axioms DecisionMap.commit
#print axioms DecisionMap.insertWeight
#print axioms DecisionMap.newWeight
#print axioms DecisionMap.appendId
#print axioms DecisionMap.numeric
#print axioms DecisionMap.bounds
#print axioms DecisionMap.tallyStep
#print axioms DecisionMap.poolFresh
#print axioms DecisionMap.poolPayment
#print axioms DecisionMap.poolRoute
#print axioms DecisionMap.poolCash
#print axioms DecisionMap.poolApply
