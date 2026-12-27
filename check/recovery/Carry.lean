import Once

namespace PairedHistory.Readback.Carry

-- In first-inclusion order a master block precedes its newly included
-- shard blocks. Pending is the part of the import still to match to them.
structure State where
  height : Nat
  shard : Nat
  masterFees : Nat
  shardFees : Nat
  pending : Nat
  deriving DecidableEq

structure Row where
  ordered : List Tx
  prior : Nat
  final : Nat
  collected : Nat
  recovered : Nat
  inward : Nat
  reward : Nat
  imported : Nat
  deriving DecidableEq

abbrev Table := Identity → Option Row
def master (b : Block) := b.id.2.1 == 0
def cost (xs : List Tx) := (xs.map Prod.snd).sum

def advanceFee (s : State) (b : Block) (r : Row) : Option State :=
  if r.ordered = b.tx ∧
     r.collected = cost b.tx + r.inward + r.reward + r.imported ∧
     r.prior + r.collected = r.final + r.recovered then
    if master b then
      if b.id.1 = s.height+1 ∧ b.id.2.2.1 = b.id.1 ∧
         s.pending = 0 ∧ r.prior = s.masterFees then
        some { s with height := b.id.1, masterFees := r.final, pending := r.imported }
      else none
    else if b.id.2.1 = 1 ∧ 0 < s.height ∧ b.id.1 = s.height ∧ b.id.2.2.1 = s.shard+1 ∧
        r.imported = 0 ∧ r.recovered = 0 ∧ r.prior = s.shardFees ∧ r.collected ≤ s.pending then
      some { s with shard := s.shard+1, shardFees := r.final, pending := s.pending-r.collected }
    else none
  else none

def step (tab : Table) (s : State) (b : Block) :=
  (tab b.id).bind (advanceFee s b)

def run (tab : Table) (s : State) (bs : History) := bs.foldlM (step tab) s

def total (tab : Table) (f : Row → Nat) (bs : History) :=
  (bs.map fun b => ((tab b.id).map f).getD 0).sum

variable {tab : Table} {s t : State} {b : Block} {bs : History}

theorem present (ok : run tab s bs = some t) :
    ∀ b ∈ bs, ∃ r, tab b.id = some r ∧ r.ordered = b.tx := by
  induction bs generalizing s with
  | nil => simp
  | cons a xs ih =>
    rw [run,List.foldlM_cons] at ok
    obtain ⟨u,p,q⟩ := Option.bind_eq_some_iff.mp ok
    intro b hb
    rcases List.mem_cons.mp hb with eq|mem
    · subst b
      obtain ⟨r,e,h⟩ := Option.bind_eq_some_iff.mp p
      refine ⟨r,e,?_⟩
      unfold advanceFee at h
      split at h
      · exact (by assumption : r.ordered = a.tx ∧ _).1
      contradiction
    · exact ih q b mem

theorem single {r : Row} (ok : advanceFee s b r = some t) :
    s.masterFees + cost b.tx + r.inward + r.reward + t.pending =
      t.masterFees + r.recovered + s.pending ∧
    s.shardFees + r.imported + s.pending = t.shardFees + t.pending := by
  unfold advanceFee at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok; simp only; omega
      contradiction
    · split at ok
      · cases ok; simp only; omega
      contradiction
  contradiction

theorem balance (ok : run tab s bs = some t) :
    s.masterFees + charges bs + total tab Row.inward bs + total tab Row.reward bs + t.pending =
      t.masterFees + total tab Row.recovered bs + s.pending ∧
    s.shardFees + total tab Row.imported bs + s.pending = t.shardFees + t.pending := by
  induction bs generalizing s with
  | nil =>
    have eq := Option.some.inj (show some s = some t from ok)
    simp [eq,total,charges]
  | cons a xs ih =>
    rw [run,List.foldlM_cons] at ok
    obtain ⟨u,p,q⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨r,e,h⟩ := Option.bind_eq_some_iff.mp p
    have one := single h
    have rest := ih q
    simp only [charges,cost,total,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,e,Option.map_some,Option.getD_some,List.sum_cons] at one rest ⊢
    omega

theorem split {part suffix : History} :
    run tab s (part ++ suffix) = some t ↔
      ∃ u, run tab s part = some u ∧ run tab u suffix = some t := by
  rw [run,List.foldlM_append]
  exact Option.bind_eq_some_iff

theorem rejected {xs : History} (bad : run tab s bs = none) :
    run tab s (bs ++ xs) = none := by
  unfold run at *
  rw [List.foldlM_append,bad]
  rfl

theorem restart {book x c r ys changes last}
    (start : readPair book x = some (c,r))
    (ok : collect book x r ys = some (changes,last))
    (full : run tab s last = some t) :
    ∃ u, run tab s c = some u ∧ run tab u changes = some t ∧
      additions master c last = service master changes ∧
      u.masterFees + cost (additions master c last) + total tab Row.inward changes +
        total tab Row.reward changes + t.pending =
        t.masterFees + total tab Row.recovered changes + u.pending ∧
      u.shardFees + total tab Row.imported changes + u.pending = t.shardFees + t.pending := by
  rw [← (trace start ok).1] at full
  obtain ⟨u,a,b⟩ := split.mp full
  have p := segment start ok master
  have costEq : cost (additions master c last) = charges changes :=
    (p.2.2.map Prod.snd).sum_nat
  rw [costEq]
  exact ⟨u,a,b,p.2.1,balance b⟩

theorem closed (ok : run tab s bs = some t) (left : s.pending = 0) (right : t.pending = 0) :
    s.masterFees + charges bs + total tab Row.inward bs + total tab Row.reward bs =
      t.masterFees + total tab Row.recovered bs ∧
    s.shardFees + total tab Row.imported bs = t.shardFees := by
  simpa [left,right] using balance ok

theorem boundary {n : Nat} (low : s.height ≤ n)
    (ok : run tab s bs = some t) (done : t.pending = 0) :
    ∃ u, run tab s (through bs n) = some u ∧ u.pending = 0 := by
  induction bs generalizing s with
  | nil => exact ⟨t,ok,done⟩
  | cons a xs ih =>
    rw [run,List.foldlM_cons] at ok
    obtain ⟨mid,p,q⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨r,_,act⟩ := Option.bind_eq_some_iff.mp (show (tab a.id).bind _ = some mid from p)
    by_cases le : a.id.1 ≤ n
    · have next : mid.height ≤ n := by
        unfold advanceFee at act
        split at act
        · split at act
          · split at act
            · cases act; exact le
            contradiction
          · split at act
            · cases act; exact low
            contradiction
        contradiction
      obtain ⟨u,after,clear⟩ := ih next q
      refine ⟨u,?_,clear⟩
      simpa [through,le,run,p] using after
    · have empty : s.pending = 0 := by
        unfold advanceFee at act
        split at act
        · split at act
          · split at act <;> first | contradiction | omega
          · split at act <;> first | contradiction | omega
        contradiction
      exact ⟨s,by simp [run,through,le],empty⟩

theorem observed {book x c r ys changes last}
    (start : readPair book x = some (c,r))
    (ok : collect book x r ys = some (changes,last)) :
    ∃ k, last = through book k := by
  induction ys generalizing x c r changes with
  | nil =>
    have eq : ([],r) = (changes,last) := Option.some.inj ok
    exact ⟨x.shard,(congrArg Prod.snd eq).symm.trans
      ((paired start).2.2.1.trans (paired start).2.1)⟩
  | cons y ys ih =>
    simp only [collect] at ok
    split at ok
    · obtain ⟨⟨a,b⟩,h,q⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨xs,u⟩,j,e⟩ := Option.bind_eq_some_iff.mp q
      cases e
      exact ih h j
    contradiction

theorem recovered {book x c r ys changes last}
    (start : readPair book x = some (c,r))
    (ok : collect book x r ys = some (changes,last))
    (init : s.height = 0) (full : run tab s book = some t) (done : t.pending = 0) :
    ∃ u v, run tab s c = some u ∧ run tab u changes = some v ∧ run tab s last = some v ∧
      u.pending = 0 ∧ v.pending = 0 ∧
      u.masterFees + cost (additions master c last) + total tab Row.inward changes +
        total tab Row.reward changes = v.masterFees + total tab Row.recovered changes ∧
      u.shardFees + total tab Row.imported changes = v.shardFees := by
  obtain ⟨k,eq⟩ := observed start ok
  obtain ⟨u,a,h⟩ := boundary (n:=x.shard) (by omega) full done
  obtain ⟨v,b,j⟩ := boundary (n:=k) (by omega) full done
  rw [← (paired start).2.1] at a
  rw [←eq] at b
  obtain ⟨z,m,d,_,e,f⟩ := restart start ok b
  rw [a] at m
  cases m
  exact ⟨u,v,a,d,b,h,j,by simpa [h,j] using e,by simpa [h,j] using f⟩

namespace Sample
private def m : Block := ⟨(1,0,1,"m"),[("a",2),("b",3)],[],[]⟩
private def w : Block := ⟨(1,1,1,"w"),[("c",4)],[],[]⟩
private def start : State := ⟨0,0,0,0,0⟩
private def fees : Table
  | (1,0,1,"m") => some ⟨m.tx,0,19,21,2,1,8,7⟩
  | (1,1,1,"w") => some ⟨w.tx,0,7,7,0,1,2,0⟩
  | _ => none

#guard run fees start [m] = some ⟨1,0,19,0,7⟩
#guard run fees start [m,w] = some ⟨1,1,19,7,0⟩
#guard run fees start [w,m] = none
#guard run fees start [m,w,w] = none
#guard run fees start [{m with tx := m.tx.reverse},w] = none
#guard run fees start [m,{w with id := (1,1,1,"other")}] = none
#guard run fees ⟨1,0,19,0,6⟩ [w] = none
#guard run fees ⟨1,0,19,2,7⟩ [w] = none
#guard run fees ⟨1,0,19,0,7⟩ [w] = some ⟨1,1,19,7,0⟩

end Sample
end PairedHistory.Readback.Carry
#print axioms PairedHistory.Readback.Carry.present
#print axioms PairedHistory.Readback.Carry.single
#print axioms PairedHistory.Readback.Carry.balance
#print axioms PairedHistory.Readback.Carry.split
#print axioms PairedHistory.Readback.Carry.rejected
#print axioms PairedHistory.Readback.Carry.restart
#print axioms PairedHistory.Readback.Carry.closed
#print axioms PairedHistory.Readback.Carry.boundary
#print axioms PairedHistory.Readback.Carry.observed
#print axioms PairedHistory.Readback.Carry.recovered
