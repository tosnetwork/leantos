import NeighborQueue

namespace QueueKinds
open NeighborQueue

inductive Kind where
  | final | transit | other
  deriving DecidableEq, Repr

-- Identifiers and envelopes are opaque. Their interpretation is local to a block.
structure Record where
  id : Nat
  envelope : Nat
  kind : Kind
  deriving DecidableEq, Repr

def counted (r : Record) := decide (r.kind ≠ .other)
def ofKind (k : Kind) (r : Record) := decide (r.kind = k)
def charges (rs : List Record) := rs.filter counted
def amount (k : Kind) (rs : List Record) := (rs.filter (ofKind k)).length

-- Each descriptor is visited once. The counter starts at an arbitrary offset.
def increment (n : Nat) (r : Record) : Nat :=
  match r.kind with
  | .final | .transit => n + 1
  | .other => n

theorem accumulated (rs : List Record) (n : Nat) :
    rs.foldl increment n = n + (charges rs).length := by
  induction rs generalizing n with
  | nil => simp [charges]
  | cons r rs ih =>
    rw [List.foldl_cons,ih]
    cases k : r.kind <;> simp [charges,counted,k,increment] <;> omega

theorem splitCount (rs : List Record) :
    (charges rs).length = amount .final rs + amount .transit rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    unfold charges amount at *
    cases h : r.kind <;> simp [counted,ofKind,h] at * <;> omega

theorem exitCount (c : Place) (seen : List Msg) (n : Nat)
    (ok : exits c seen n = true) : (seen.filter fresh).length = n := by
  induction seen generalizing n with
  | nil => simp [exits] at ok
  | cons m ms ih =>
    rw [exits] at ok
    split at ok
    · contradiction
    rename_i safe
    have rest : (ms.filter fresh).length = if fresh m then n-1 else n := by
      generalize ht : (if fresh m then n-1 else n) = r at *
      simp only at ok
      split at ok
      · simp at ok
        rw [ok.1]
        exact ok.2.symm
      · exact ih _ ok
    cases f : fresh m <;> simp [f] at * <;> omega

theorem prefixCount (c : Place) (xs : List Msg) (n : Nat)
    (ok : early c xs n = true) : (xs.filter fresh).length = n := by
  unfold early at ok
  split at ok
  · rename_i cut
    simp at cut ok
    simp [ok, cut.1]
  · exact exitCount _ _ _ ok

-- Count only examined entries, including a possible final stop.
theorem scanCount (c : Place) (xs : List Msg) (n : Nat)
    (ok : scan c xs n = true) : ((examined c xs n).filter fresh).length = n := by
  induction xs generalizing n with
  | nil => simpa [scan,examined] using (show n = 0 by simpa [scan] using ok).symm
  | cons m ms ih =>
    have h : ∀ r, (if r == 0 && m.key == c then true else
        if !m.now then r == 0 else scan c ms r) = true →
        ((if r == 0 && m.key == c then [] else
        if !m.now then [] else examined c ms r).filter fresh).length = r := by
      intro r good
      split
      · rename_i done
        simp at done
        simp [done.1]
      · rename_i cont
        simp only [ite_eq_right cont] at good
        split
        · rename_i stop
          simp [stop] at good
          simp [good]
        · rename_i run
          exact ih r (by simpa only [ite_eq_right run] using good)
    rw [scan] at ok
    rw [examined]
    by_cases test : (!checked c m) = true
    · simp [test] at ok
    simp only [ite_eq_right test] at ok ⊢
    change (if fresh m && n == 0 then false else _) = true at ok
    by_cases no : (fresh m && n == 0) = true
    · simp [no] at ok
    simp only [ite_eq_right no] at ok ⊢
    have r := h (if fresh m then n-1 else n) ok
    cases fr : fresh m <;> simp [fr] at no r ⊢ <;> omega

theorem visitedCount (c : Place) (xs : List Msg) (n : Nat)
    (ok : walk c xs n = true) : ((visits c xs n).filter fresh).length = n := by
  unfold walk at ok
  unfold visits
  split at ok
  · rename_i z
    simp at z; simp [z.1,z.2]
  · rename_i h
    simp only [ite_eq_right h]
    exact scanCount _ _ _ ok

-- Use only the prefix that returned success, even for an unknown tail.
def Closed (c : Place) (seen : List Msg) (n : Nat) : Prop :=
  early c seen n = true ∨ (walk c seen n = true ∧ visits c seen n = seen)

theorem atStop {c : Place} {seen : List Msg} {n : Nat}
    (ok : Closed c seen n) : (seen.filter fresh).length = n := by
  rcases ok with cut | ⟨full,allRead⟩
  · exact prefixCount _ _ _ cut
  · simpa only [allRead] using visitedCount _ _ _ full

theorem cover (wanted actual : List Record) (unique : wanted.Nodup)
    (mem : ∀ r ∈ wanted, r ∈ actual) (size : wanted.length = actual.length) :
    actual.Perm wanted := by
  induction wanted generalizing actual with
  | nil => simp [List.length_eq_zero_iff.mp size.symm]
  | cons r rs ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp unique
    have has := mem r (by simp)
    apply (List.perm_cons_erase has).trans
    apply List.Perm.cons
    apply ih _ distinct
    · intro q h
      have ne : q ≠ r := by intro eq; subst q; exact absent h
      exact (List.mem_erase_of_ne ne).mpr (mem q (by simp [h]))
    · rw [List.length_erase_of_mem has]
      simp at size
      omega

-- Lookups are required only for newly processed messages in this block.
structure Bound (seen : List Msg) (records : List Record) (receipt : Msg → Record)
    (time : Record → Nat) (envelope : Msg → Nat) : Prop where
  distinct : (seen.map Msg.key).Nodup
  found : ∀ m ∈ seen.filter fresh, receipt m ∈ charges records
  key : ∀ m ∈ seen.filter fresh, (receipt m).id = m.key.hash
  atTime : ∀ m ∈ seen.filter fresh, time (receipt m) = m.key.time
  exactEnvelope : ∀ m ∈ seen.filter fresh, (receipt m).envelope = envelope m

def consumed (seen : List Msg) (receipt : Msg → Record) := (seen.filter fresh).map receipt

theorem uniqueReceipts {seen rs f time env} (b : Bound seen rs f time env) :
    (consumed seen f).Nodup := by
  have unique := b.distinct
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at unique
  unfold consumed
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply (unique.filter fresh).imp_of_mem
  intro x y hx hy diff eq
  apply diff
  have h₁ : x.key.time = y.key.time := by rw [← b.atTime x hx,eq,b.atTime y hy]
  have h₂ : x.key.hash = y.key.hash := by rw [← b.key x hx,eq,b.key y hy]
  have eqKey : ∀ p q : Place, p.time = q.time → p.hash = q.hash → p = q := by
    rintro ⟨_,_⟩ ⟨_,_⟩ ht hk
    exact congr (congrArg Place.mk ht) hk
  exact eqKey x.key y.key h₁ h₂

theorem blockReceipts {seen rs f time env c} (b : Bound seen rs f time env)
    (ok : Closed c seen (charges rs).length) :
    (charges rs).Perm (consumed seen f) := by
  apply cover _ _ (uniqueReceipts b)
  · intro r hr
    obtain ⟨m,h,rfl⟩ := List.mem_map.mp hr
    exact b.found m h
  · simp [consumed,atStop ok]

theorem byKind {seen rs f time env c} (b : Bound seen rs f time env)
    (ok : Closed c seen (charges rs).length) (k : Kind) (h : k ≠ .other) :
    amount k rs = amount k (consumed seen f) := by
  have p := ((blockReceipts b ok).filter (ofKind k)).length_eq
  have eq : (charges rs).filter (ofKind k) = rs.filter (ofKind k) := by
    unfold charges
    rw [List.filter_filter]
    congr 1
    funext r
    cases h₁ : r.kind <;> cases k <;> simp_all [counted,ofKind]
  rw [eq] at p
  exact p

-- Even after a cutoff, every counted envelope is accounted for by the
-- checked prefix. The tail need not be available to compute this count.
theorem afterCut {seen rs f time env c} (b : Bound seen rs f time env)
    (ok : early c seen (charges rs).length = true) (tail : List Msg) :
    let read := visits c (seen ++ tail) (charges rs).length
    walk c (seen ++ tail) (charges rs).length = true ∧
    (charges rs).Perm (consumed read f) ∧
    ∀ r ∈ charges rs, ∃ m ∈ read.filter fresh,
      m.key.hash = r.id ∧ env m = r.envelope ∧ (f m).kind = r.kind := by
  obtain ⟨walked,eq⟩ := earlySound c seen tail _ ok
  have p := blockReceipts b (Or.inl ok)
  dsimp only
  rw [eq]
  refine ⟨walked,p,?_⟩
  intro r hr
  obtain ⟨m,h,rfl⟩ := List.mem_map.mp (p.mem_iff.mp hr)
  exact ⟨m,h,(b.key m h).symm,(b.exactEnvelope m h).symm,rfl⟩

-- A second block uses its own lookup even if the position is unchanged.
theorem twoBlocks {xs ys a d f g t u e h c q}
    (x : Bound xs a f t e) (y : Bound ys d g u h)
    (left : Closed c xs (charges a).length) (right : Closed q ys (charges d).length) :
    (charges (a ++ d)).Perm (consumed xs f ++ consumed ys g) := by
  unfold charges
  rw [List.filter_append]
  exact (blockReceipts x left).append (blockReceipts y right)

theorem countedAtCut {seen rs f time env c} (b : Bound seen rs f time env)
    (ok : early c seen (rs.foldl increment 0) = true) (tail : List Msg)
    (k : Kind) (kind : k ≠ .other) :
    amount k rs = amount k (consumed (visits c (seen ++ tail) (rs.foldl increment 0)) f) := by
  simp only [accumulated,Nat.zero_add] at ok ⊢
  rw [(earlySound c seen tail _ ok).2]
  exact byKind b (Or.inl ok) k kind

#print axioms accumulated
#print axioms countedAtCut
#print axioms splitCount
#print axioms exitCount
#print axioms prefixCount
#print axioms scanCount
#print axioms visitedCount
#print axioms atStop
#print axioms cover
#print axioms uniqueReceipts
#print axioms blockReceipts
#print axioms byKind
#print axioms afterCut
#print axioms twoBlocks

end QueueKinds
namespace QueueKinds.Sample
open QueueKinds NeighborQueue

def pos : Place := ⟨29000002, 0xbea5fdecaf924ed1a4cfdf983fc065de7f583e4ab662c68289fc0ed4b4c661e4⟩
def msg : Msg := ⟨pos,false,true,true⟩
def relay : Record := ⟨pos.hash,0x782fcbaf385c42af1395cae878799848342324e5f08169a26b943bb8d68f1d0a,.transit⟩
def arrival : Record := ⟨pos.hash,0x42ef184e391368c91c3de27b88c983edda8a3211c4b275ab117f6fc0520fd4ff,.final⟩

theorem single (r : Record) (key : r.id = pos.hash) (kind : r.kind ≠ .other) :
    Bound [msg] [r] (fun _ => r) (fun _ => pos.time) (fun _ => r.envelope) := by
  constructor <;> simp [charges,counted,kind,key,msg,fresh]

theorem cut (r : Record) (kind : r.kind ≠ .other) :
    early pos [msg] (charges [r]).length = true := by
  simp [charges,counted,kind]
  decide

theorem forwardThenReceive :
    (charges [relay,arrival]).Perm
      (consumed [msg] (fun _ => relay) ++ consumed [msg] (fun _ => arrival)) := by
  exact twoBlocks (single relay rfl (by decide)) (single arrival rfl (by decide))
    (Or.inl (cut relay (by decide))) (Or.inl (cut arrival (by decide)))

theorem perBlockOnly :
    ([msg].map Msg.key).Nodup ∧ ¬([msg,msg].map Msg.key).Nodup ∧
    relay.id = arrival.id ∧ relay.envelope ≠ arrival.envelope ∧
    amount .transit [relay,arrival] = 1 ∧ amount .final [relay,arrival] = 1 ∧
    (charges [relay,arrival]).length = 2 := by decide

#guard (charges [relay,⟨0,0,.other⟩,arrival]).length == 2
#guard early pos [msg,msg] 2 == true
#guard early pos [msg,msg] 1 == false
#guard early pos [⟨⟨pos.time+1,0⟩,false,false,false⟩] 0 == true
#guard (charges [relay,arrival]).length != ([relay.id,arrival.id].eraseDups).length

#print axioms single
#print axioms cut
#print axioms forwardThenReceive
#print axioms perBlockOnly
end QueueKinds.Sample
