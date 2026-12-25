-- Appended to the generated shared terms by check/decision_map.py.
open Simplex LEANTOS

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
    common_parent slot a f o e t = LEANTOS.parent slot a f o.toNat e mask := by
  unfold common_parent LEANTOS.parent
  cases o <;> simp only [Bool.toNat] <;> grind

theorem recover : ∀ p : Fin 9, common_recover p = LEANTOS.step p 9 := by decide

theorem step : ∀ p : Fin 9, ∀ e : Fin 11, common_step p e = LEANTOS.step p e := by decide

theorem restart : ∀ p : Fin 9, ∀ b : Bool,
    common_action (common_recover p) b = Restart.action p b := by decide

theorem advance (d i n : Nat) (linked durable : Bool) :
    common_next d i n linked durable = Recovery.advance n d ⟨i,linked,durable⟩ := by
  unfold common_next Recovery.advance
  grind

theorem emitted (d i n : Nat) (linked durable : Bool) :
    common_emit d i n linked durable = Recovery.emit n d ⟨i,linked,durable⟩ := by
  unfold common_emit Recovery.emit
  grind

theorem ack (s p r m f : Nat) (b : Bool) :
    common_ack s p r m f b = Recovery.acknowledge s p r m f b := by
  unfold common_ack common_next Recovery.acknowledge Recovery.advance
  grind

theorem durablePrefix (j s p m : Bool) :
    common_durablePrefix j s p m = Recovery.durablePrefix j s p m := by
  cases j <;> cases s <;> cases p <;> cases m <;> decide

theorem repair (a : Nat) (b : Bool) :
    common_repair a b = Recovery.repair a b := by
  unfold common_repair Recovery.repair
  grind

theorem sourceStage (a : Nat) (same saved : Bool) :
    common_sourceStage a same saved = Recovery.sourceStage a same saved := by
  unfold common_sourceStage Recovery.sourceStage
  grind

theorem sourceRelease (a : Nat) (same synced : Bool) :
    common_sourceRelease a same synced = Recovery.sourceRelease a same synced := by
  unfold common_sourceRelease Recovery.sourceRelease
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

theorem cellDescriptor (c : Cells.Record) (bits : Nat)
    (size : c.payload.length = (bits+7)/8)
    (partialByte : c.odd = decide (bits % 8 ≠ 0)) :
    c.wire = cell_flags c.refs.length c.special :: cell_lengthByte bits ::
      (c.payload ++ c.refs) := by
  cases sp : c.special <;>
    simp [Cells.Record.wire,cell_flags,cell_lengthByte,sp,Bool.toNat,partialByte,size] <;>
    split <;> omega

theorem cellLink (i n j : Nat) :
    cell_link i n j = (Cells.forward i n j).toNat := by
  simp [cell_link,Cells.forward,Bool.toNat]
  grind

theorem cellComplete (a w n m : Nat) (tail : List Nat) :
    cell_complete a (n + m*w) (a + tail.length) = 1 ↔
    n ≤ tail.length ∧ m*w ≤ (tail.drop n).length := by
  simp [cell_complete]
  omega

theorem cellAppend (w hi b : Nat) (xs rest : List Nat)
    (consumed : Cells.Wide.consume w xs = some (hi,b::rest)) :
    Cells.Wide.consume (w+1) xs = some (cell_appendByte hi b,rest) := by
  simp [Cells.Wide.consume,consumed,cell_appendByte]

-- The cursor is absolute. Each raw entry is relative to the body start,
-- including all earlier records and the record just read.
theorem cellCursor (start prior len raw : Nat) :
    cell_indexOk start (start + prior + len) raw = 1 ↔ raw = prior + len := by
  simp [cell_indexOk,Nat.add_assoc]

theorem cellIndex (start prior z w raw : Nat) (c : Cells.Record) (cs : List Cells.Record)
    (ok : cell_indexOk start (start + prior + (Cells.Wide.wire w c).length) raw = 1) :
    Cells.Frame.offsets w z prior (c::cs) =
      Cells.Wide.emit z raw ++ Cells.Frame.offsets w z raw cs := by
  rw [(cellCursor _ _ _ _).mp ok]
  rfl

theorem cellCache (a n : Nat) : cell_cached a n = Cells.Cache.entry a n := by
  simp [cell_cached,Cells.Cache.entry,Nat.two_mul]

theorem cellCacheMatches (a n stored : Nat) :
    cell_cacheMatches a n stored = 1 ↔ stored = Cells.Cache.entry a n := by
  rw [cell_cacheMatches,cellCache]
  grind

theorem cellMarkedEntry (w i base stored : Nat) (refs : List Nat)
    (x : Cells.Marked.Item) (xs : List Cells.Marked.Item) :
    cell_cacheMatches (base + (Cells.Marked.wire w x).length) (refs.count i) stored = 1 ↔
      (Cells.MarkedCache.entries w refs i base (x::xs)).head? = some stored := by
  rw [cellCacheMatches]
  simp [Cells.MarkedCache.entries,eq_comm]

theorem cellMetadataSlot (table : List Nat) (x : Cells.Marked.Item) (i : Nat)
    (good : Cells.Marked.metadataOk table x i = true) (stored : x.2 ≠ []) :
    x.2 = (table.drop (cell_metadataSlot i)).take 34 ∧
      cell_metadataSlot i + 34 ≤ table.length := by
  obtain ⟨len,eq⟩ := Cells.Marked.matched table x i good stored
  refine ⟨eq,?_⟩
  rw [eq,List.length_take,List.length_drop] at len
  unfold cell_metadataSlot
  omega

theorem cellReverseSlot (first other i : Nat) (pair : Bool) (f : Nat → Cells.Record)
    (mem : i = first ∨ (pair = true ∧ i = other)) :
    (Cells.Order.layer first other pair f)[cell_reverseSlot first pair.toNat i]? =
      some (f i) :=
  Cells.Order.lookup first other i pair f mem

theorem cellDepthStep (parent prior : Nat) :
    cell_depthStep parent prior = Cells.Depth.nextHeight parent prior := by
  simp [cell_depthStep, Cells.Depth.nextHeight]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem cellPayload (d x : Nat) (hx : x < 256) :
    cell_payloadBits d x = (Cells.Payload.decode d x).getD 1024 := by
  by_cases even : d%2 = 0
  · simp [cell_payloadBits,Cells.Payload.decode,even]
  by_cases bad : x%128 = 0
  · have a : x = 0 ∨ x = 128 := by omega
    rcases a with rfl|rfl <;> simp [cell_payloadBits,Cells.Payload.decode,even] <;> grind
  have eq : ∀ y : Fin 256, y.val%128 ≠ 0 →
      cell_payloadBits 1 y.val = 7 - Cells.Payload.zeros 8 y.val := by decide
  have rem := eq ⟨x,hx⟩ bad
  simp only [cell_payloadBits] at rem
  simp [cell_payloadBits,Cells.Payload.decode,even,bad]
  simp [bad] at rem
  grind


theorem cellPayloadGuard (c : Cells.Record) (v : c.valid) :
    let x := Cells.Payload.finalByte c.payload
    let bits := cell_payloadBits (Cells.Payload.d2 c) x
    (bits < 1024 ↔ Cells.Graph.complete c = true) ∧
      (bits = 1024 ↔ Cells.Graph.complete c = false) := by
  have hx := Cells.Payload.byteBound (xs := c.payload) v.2.2.2
  dsimp only
  rw [cellPayload _ _ hx]
  cases good : Cells.Graph.complete c
  · have h := (Cells.Payload.refusedRecord v good).2
    rw [Cells.Payload.cppEq hx] at h
    simp [h]
  obtain ⟨b,_,ok,bound,_⟩ := Cells.Payload.record v good
  rw [Cells.Payload.cppEq hx] at ok
  simp [ok,bound,show b ≠ 1024 by omega]

theorem cellPayloadHeader (c : Cells.Record) (v : c.valid) (good : Cells.Graph.complete c = true) :
    let bits := cell_payloadBits (Cells.Payload.d2 c) (Cells.Payload.finalByte c.payload)
    bits < 1024 ∧ cell_lengthByte bits = Cells.Payload.d2 c ∧
    c.payload.length = (bits+7)/8 ∧
    Cells.Payload.cpp (Cells.Payload.d2 c) (Cells.Payload.finalByte c.payload) = some bits ∧
    Cells.Payload.rust (Cells.Payload.d2 c) c.payload = some bits := by
  have hx := Cells.Payload.byteBound (xs := c.payload) v.2.2.2
  obtain ⟨b,rust,cpp,bound,d2,len⟩ := Cells.Payload.record v good
  have ok := cpp
  rw [Cells.Payload.cppEq hx] at ok
  dsimp only
  rw [cellPayload _ _ hx,ok]
  refine ⟨bound,?_,len.symm,cpp,rust⟩
  change cell_lengthByte b = _
  rw [← d2]
  unfold cell_lengthByte Cells.Payload.descriptor
  split <;> omega

theorem cellPayloadWire (w : Nat) (c : Cells.Record) (v : c.valid)
    (good : Cells.Graph.complete c = true) :
    let bits := cell_payloadBits (Cells.Payload.d2 c) (Cells.Payload.finalByte c.payload)
    Cells.Wide.wire w c = cell_flags c.refs.length c.special :: cell_lengthByte bits ::
      (c.payload ++ Cells.Wide.many w c.refs) := by
  have h := (cellPayloadHeader c v good).2.1
  dsimp only
  rw [h]
  cases flag : c.special <;> simp [Cells.Wide.wire,flag,cell_flags,Cells.Payload.d2,Nat.add_comm]

theorem cellPayloadMove {cs ds : List Cells.Record} {rs ss : List Nat}
    {t : Cells.Reindex.Table} {i : Nat} (h : Cells.Reindex.Valid cs ds rs ss t)
    (reach : Cells.Reindex.Reach cs rs i) :
    ∃ c d, cs[i]? = some c ∧ ds[Cells.Reindex.slot t i]? = some d ∧
      cell_payloadBits (Cells.Payload.d2 c) (Cells.Payload.finalByte c.payload) =
        cell_payloadBits (Cells.Payload.d2 d) (Cells.Payload.finalByte d.payload) ∧
      cell_flags c.refs.length c.special = cell_flags d.refs.length d.special ∧
      d.payload = c.payload ∧ d.refs = c.refs.map (Cells.Reindex.slot t) := by
  obtain ⟨c,hc,hd,_⟩ := Cells.Reindex.assigned h (Cells.Reindex.retained h reach)
  exact ⟨c,_,hc,hd,rfl,by simp [Cells.Reindex.move],rfl,rfl⟩

theorem cellPayloadGraph {n : Nat} {raw rs : List Nat} {cs : List Cells.Record}
    (bytes : Cells.Inverse.Bytes raw) (ok : Cells.Graph.read n raw = some (rs,cs)) :
    ∃ w z, raw = Cells.Wide.pack w z rs cs ∧
    ∀ c ∈ cs, let bits := cell_payloadBits (Cells.Payload.d2 c) (Cells.Payload.finalByte c.payload)
      c.refs.length ≤ 4 ∧ bits ≤ 1023 ∧
      Cells.Wide.wire w c = cell_flags c.refs.length c.special :: cell_lengthByte bits ::
        (c.payload ++ Cells.Wide.many w c.refs) := by
  obtain ⟨w,z,fit,eq,s⟩ := Cells.Payload.reconstructed bytes ok
  obtain ⟨_,_,_,_,_,_,_,_,all⟩ := fit
  refine ⟨w,z,eq,?_⟩
  intro c hc
  have v := (all _ hc).1
  have good : Cells.Graph.complete c = true := by
    simp only [Cells.Graph.structural,Bool.and_eq_true,List.all_eq_true] at s
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    exact (s.2 _ (Cells.Depth.listed (c := cs[i]) (i := i) (by simp))).2
  exact ⟨v.1,Nat.le_of_lt_succ ((cellPayloadHeader c v good).1),cellPayloadWire w c v good⟩

theorem cellChainCut (a b : Nat) (h : Cells.Chains.domain a b) :
    cell_chainCut a b = (if Cells.Chains.unary (a-1) + 1 > Cells.Chains.budget a b then 0
      else if a ≤ 64 then a - 1 else a - 64) := Cells.Chains.cutWeight a b h

theorem cellBranchKey (a b : Cells.Sharing.Branch)
    (ha : Cells.Sharing.valid a) (hb : Cells.Sharing.valid b) :
    cell_branchKey a.1 a.2.1 a.2.2 = cell_branchKey b.1 b.2.1 b.2.2 ↔
      a.1 = b.1 ∧ Cells.Sharing.children a = Cells.Sharing.children b := by
  exact (Cells.Sharing.keyEq a b ha hb).trans (Cells.Sharing.content a b)

theorem cellRoots (legacy : Bool) (roots : List Nat) :
    cell_rootCount legacy roots.length = 1 ↔
    (if legacy then roots.length = 1 else roots ≠ []) := by
  cases legacy <;> simp [cell_rootCount]

theorem cellShape (tag bits refs : Nat) :
    cell_shape tag bits refs = (Cells.shape tag bits refs).toNat := by
  simp [cell_shape,Bool.toNat,Cells.shape_iff]
  grind

theorem cellChild (stored observed d0 d1 e0 e1 : Nat)
    (lo : d1 < 256) (other : e1 < 256) :
    cell_agrees stored observed (d0*256+d1) (e0*256+e1) = 1 ↔
      stored = observed ∧ [d0,d1] = [e0,e1] := by
  simp [cell_agrees]
  grind

theorem cellChildren (table : List Nat) (c : Cells.Record) (j t d0 d1 e0 e1 : Nat)
    (lo : d1 < 256) (other : e1 < 256)
    (dep : (c.payload.drop (1+32*c.refs.length+2*j)).take 2 = [d0,d1])
    (exp : ((table.drop (34*t)).drop 32).take 2 = [e0,e1])
    (size : ((c.payload.drop (1+32*j)).take 32).length = 32) :
    let stored := (c.payload.drop (1+32*j)).take 32
    let observed := (table.drop (34*t)).take 32
    Cells.childMatches table c j t = true ↔
      34*t+34 ≤ table.length ∧ ∀ k : Nat, k < 32 →
        cell_agrees (stored[k]?.getD 0) (observed[k]?.getD 0) (d0*256+d1) (e0*256+e1) = 1 := by
  intro stored observed
  have forward : Cells.childMatches table c j t = true ↔
      34*t+34 ≤ table.length ∧ stored = observed ∧ [d0,d1] = [e0,e1] := by
    simp [Cells.childMatches,stored,observed,dep,exp,and_assoc,-List.drop_drop]
  rw [forward]
  constructor
  · rintro ⟨bound,eq,depth⟩
    refine ⟨bound,fun k _ => ?_⟩
    rw [cellChild _ _ _ _ _ _ lo other]
    exact ⟨by rw [eq],depth⟩
  · rintro ⟨bound,all⟩
    have obs : observed.length = 32 := by
      simp [observed]
      omega
    have hs : stored.length = 32 := size
    refine ⟨bound,?_,((cellChild _ _ _ _ _ _ lo other).mp (all 0 (by decide))).2⟩
    apply List.ext_getElem (hs.trans obs.symm)
    intro k left right
    have eq := ((cellChild _ _ _ _ _ _ lo other).mp (all k (by omega))).1
    simpa [List.getElem?_eq_getElem left,List.getElem?_eq_getElem right] using eq

theorem cellTag (obs tail : List Nat) (n size a b : Nat) :
    Cells.Stored.insertRoot obs ([181,238,156,114,1,1,n,1,0,size,0,a,b] ++ tail) =
      [181,238,156,114,1,1,n,1,0,size+34,0,cell_rootTag a,b] ++ obs ++ tail := by
  rfl

open Transfer

theorem txLeast (x y : Nat) : transfer_least x y = min x y := by
  unfold transfer_least
  split <;> omega

def txMode : Inbound A → Nat
  | .external _ => 0
  | .internal m => if m.bounce then 1 else 2

def txCost (p : Prices A) : Inbound A → Nat
  | .external s => p.msg.forward s
  | .internal _ => 0

theorem txFund (p : Prices A) (b due : Nat) (msg : Inbound A) :
    let cost := txCost p msg
    let paid := transfer_rent b msg.credit cost due (transfer_protected (txMode msg))
    (fund p b due msg).map (fun f => (f.balance,f.rentFee,f.owed)) =
      (if b < cost then none else some (b + msg.credit - cost - paid,paid,due-paid)) := by
  cases msg with
  | external s =>
    simp [fund,txCost,txMode,Inbound.credit,transfer_rent,transfer_protected,txLeast]
    split <;> simp
  | internal m =>
    cases hb : m.bounce <;>
      simp [fund,txMode,txCost,Inbound.credit,transfer_rent,transfer_protected,txLeast,hb] <;> omega

theorem txFine (p : MsgPrices) (s : Size) (funds : Nat) :
    transfer_fine (p.cell / 65536 / 4) s.cells funds = p.fine s funds := by
  unfold transfer_fine MsgPrices.fine
  split
  · rename_i he
    rw [he,Nat.zero_mul]
  · rw [txLeast]

theorem txPenalty (p : MsgPrices) (b : Nat) (s : Send A) :
    transfer_penalty p.cell s.size.cells b s.value s.payFees =
      p.fine s.size (if s.payFees then b else min b s.value) := by
  simp [transfer_penalty,txLeast,txFine]

def sendStatus : Action → Nat
  | .sent => 1
  | .ignored => 2
  | .noFunds => 3
  | .none => 6

def backStatus : Bounce → Nat
  | .sent => 4
  | .noFunds => 5
  | .none => 6

theorem txSend (p : Prices A) (self : A) (b : Nat) (s : Send A) :
    let q := p.route s.dst
    let fee := q.forward s.size
    let debit := transfer_needed s.value fee s.payFees
    let status := transfer_action b s.value fee s.payFees s.ignoreErrors
    let fine := transfer_penalty q.cell s.size.cells b s.value s.payFees
    let mine := q.first fee
    let r := send p self b s
    (sendStatus r.2.2.1,r.1,r.2.1,heldBy r.2.2.2) =
      (status, if status = 1 then (b-debit,mine,debit-fee+(fee-mine)) else (b-fine,fine,0)) := by
  dsimp only
  rw [txPenalty]
  cases pay : s.payFees <;> cases ignore : s.ignoreErrors <;>
    simp [send,transfer_action,transfer_needed,pay,ignore] <;>
    split <;> simp_all [sendStatus,heldBy,Msg.held] <;> grind

theorem txBack (p : Prices A) (self : A) (b credit gas : Nat) (m : Msg A) (sz : Size) :
    let q := p.route m.src
    let fee := q.forward sz
    let mine := q.first fee
    let status := transfer_back credit gas fee
    let r := sendBack p self (b-gas) credit gas m sz
    (backStatus r.2.2.1,r.1,r.2.1,heldBy r.2.2.2) =
      (status, if status = 4 then (b-gas-(credit-gas),mine,credit-gas-fee+(fee-mine)) else (b-gas,0,0)) := by
  simp [sendBack,transfer_back]
  split <;> simp [backStatus,heldBy,Msg.held] <;> grind

theorem txBook {p : Prices A} (hp : p.Sane) {self : A} {b : Nat} {m : Inbound A}
    {o : Observed A} {r : Outcome A} (h : run p self b m o = some r)
    (pool arrived : Nat) :
    let fees := transfer_fees r.importFee r.rentFee r.gasFee r.sendFee
    fees = r.fees ∧ b + m.credit + pool + arrived =
      r.balance + heldBy r.out + transfer_collected pool arrived fees := by
  have hc := run_conserves hp h
  simp only [transfer_fees,transfer_collected,Outcome.fees] at *
  exact ⟨trivial,by omega⟩

def txStatus : Option (Outcome A) → Nat
  | none => 0
  | some r => if r.action = .none then backStatus r.bounce else sendStatus r.action

def txInputs (p : Prices A) (msg : Inbound A) (o : Observed A) :=
  let backFee := match msg with
    | .internal m => (p.route m.src).forward o.bounceSize
    | .external _ => 0
  match o.compute with
  | .refused => (0,0,0,0,false,false)
  | .skipped => (1,0,0,backFee,false,false)
  | .failed g => (2,p.gas.fee g,0,backFee,false,false)
  | .done g none => (3,p.gas.fee g,0,0,false,false)
  | .done g (some s) => (4,p.gas.fee g,s.value,(p.route s.dst).forward s.size,s.payFees,s.ignoreErrors)

def txDecision (p : Prices A) (b : Nat) (msg : Inbound A) (o : Observed A) :=
  let (k,gas,v,fee,pay,ignore) := txInputs p msg o
  let mode := txMode msg
  let cost := txCost p msg
  let paid := transfer_rent b msg.credit cost o.rent (transfer_protected mode)
  if transfer_admit k mode b msg.credit cost o.rent gas = 0 then 0 else
    transfer_effect k mode (b + msg.credit - cost - paid - gas) msg.credit gas v fee pay ignore

theorem txSendStatus (p : Prices A) (self : A) (b : Nat) (s : Send A) :
    (if (send p self b s).2.2.1 = .none then 6 else sendStatus (send p self b s).2.2.1) =
    transfer_action b s.value ((p.route s.dst).forward s.size) s.payFees s.ignoreErrors := by
  have h := congrArg Prod.fst (txSend p self b s)
  dsimp only at h
  rw [← h]
  cases (send p self b s).2.2.1 <;> rfl

theorem txBackStatus (p : Prices A) (self : A) (b credit gas : Nat) (m : Msg A) (sz : Size) :
    backStatus (sendBack p self b credit gas m sz).2.2.1 =
    transfer_back credit gas ((p.route m.src).forward sz) := by
  have h := congrArg Prod.fst (txBack p self (b+gas) credit gas m sz)
  dsimp only at h
  rw [Nat.add_sub_cancel] at h
  exact h

theorem txBalance (b rent credit : Nat) :
    b - min rent b + credit = b + credit - min rent b := by omega

set_option maxHeartbeats 1000000 in
theorem txProcess (p : Prices A) (self : A) (b : Nat) (msg : Inbound A) (o : Observed A) :
    txStatus (run p self b msg o) = txDecision p b msg o := by
  obtain ⟨rent,comp,sz⟩ := o
  cases comp <;> try (rename_i opt; guard_hyp opt : Option (Send A); cases opt)
  all_goals
    cases msg <;> first
      | (rename_i m; guard_hyp m : Msg A; cases hb : m.bounce)
      | (rename_i s; by_cases cost : b < p.msg.forward s)
  all_goals
    simp [run,fund,txDecision,txInputs,txMode,txCost,Inbound.credit,
      transfer_rent,txLeast,transfer_admit,transfer_effect,transfer_protected, txBalance, *] <;>
      (try split) <;> simp [txStatus,show backStatus .none = 6 from rfl,
        txSendStatus,txBackStatus, *]
end DecisionMap
#print axioms DecisionMap.vote
#print axioms DecisionMap.mapped
#print axioms DecisionMap.recover
#print axioms DecisionMap.step
#print axioms DecisionMap.restart
#print axioms DecisionMap.advance
#print axioms DecisionMap.emitted
#print axioms DecisionMap.ack
#print axioms DecisionMap.durablePrefix
#print axioms DecisionMap.repair
#print axioms DecisionMap.sourceStage
#print axioms DecisionMap.sourceRelease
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
#print axioms DecisionMap.cellDescriptor
#print axioms DecisionMap.cellLink
#print axioms DecisionMap.cellComplete
#print axioms DecisionMap.cellAppend
#print axioms DecisionMap.cellIndex
#print axioms DecisionMap.cellCache
#print axioms DecisionMap.cellCacheMatches
#print axioms DecisionMap.cellMarkedEntry
#print axioms DecisionMap.cellMetadataSlot
#print axioms DecisionMap.cellReverseSlot
#print axioms DecisionMap.cellBranchKey
#print axioms DecisionMap.cellDepthStep
#print axioms DecisionMap.cellPayload
#print axioms DecisionMap.cellPayloadGuard
#print axioms DecisionMap.cellPayloadHeader
#print axioms DecisionMap.cellPayloadWire
#print axioms DecisionMap.cellPayloadMove
#print axioms DecisionMap.cellPayloadGraph
#print axioms DecisionMap.cellChainCut
#print axioms DecisionMap.cellRoots
#print axioms DecisionMap.cellShape
#print axioms DecisionMap.cellChild
#print axioms DecisionMap.cellTag
#print axioms DecisionMap.cellChildren
#print axioms DecisionMap.cellCursor
#print axioms DecisionMap.txLeast
#print axioms DecisionMap.txFund
#print axioms DecisionMap.txFine
#print axioms DecisionMap.txPenalty
#print axioms DecisionMap.txSend
#print axioms DecisionMap.txBack
#print axioms DecisionMap.txBook
#print axioms DecisionMap.txSendStatus
#print axioms DecisionMap.txBackStatus
#print axioms DecisionMap.txBalance
#print axioms DecisionMap.txProcess
