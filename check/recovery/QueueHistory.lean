import NeighborQueue

namespace QueueHistory
open NeighborQueue

-- A history belongs to a single processing domain. Keys are opaque.
structure Block where
  claim : Place
  items : List Msg
  actual : List Nat

def Accepted (b : Block) : Prop :=
  (∀ m ∈ b.items, legal b.claim m) ∧ b.items.Pairwise earlier ∧
  walk b.claim b.items b.actual.length = true ∧
  ∃ timeOf : Nat → Nat,
    ∀ m ∈ visits b.claim b.items b.actual.length, checked b.claim m = true → m.got = true →
      m.key.hash ∈ b.actual ∧ m.key.time = timeOf m.key.hash

theorem oneBlock {b : Block} (ok : Accepted b) : b.actual.Perm (due b.items) := by
  obtain ⟨law,ord,accept,timeOf,found⟩ := ok
  exact visitedPaid b.claim b.items b.actual law ord accept timeOf found

theorem dueAppend (xs ys : List Msg) : due (xs ++ ys) = due xs ++ due ys := by
  simp [due]

theorem manyBlocks {bs : List Block} (ok : ∀ b ∈ bs, Accepted b) :
    (bs.flatMap Block.actual).Perm (due (bs.flatMap Block.items)) := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at ok
    rw [List.flatMap_cons,List.flatMap_cons,dueAppend]
    exact (oneBlock ok.1).append (ih ok.2)

-- Missing observations leave the flag unchanged. A reappearance must
-- carry the last observed status. A processed key cannot roll back.
def carry (key : Nat) (flag : Bool) : List Msg → Option Bool
  | [] => some flag
  | m :: ms =>
    if m.key.hash != key then carry key flag ms
    else if m.old == flag && (!flag || m.now) then carry key m.now ms
    else none

theorem cut (key : Nat) (flag : Bool) (xs ys : List Msg) :
    carry key flag (xs ++ ys) = (carry key flag xs).bind (fun v => carry key v ys) := by
  induction xs generalizing flag with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.cons_append,carry]
    split <;> simp only [ih]
    split <;> simp

theorem balance (key : Nat) (xs : List Msg) (first last : Bool)
    (chain : carry key first xs = some last) :
    first.toNat + (due xs).count key = last.toNat := by
  induction xs generalizing first with
  | nil => simp [carry] at chain; simp [due,chain]
  | cons m ms ih =>
    rw [carry] at chain
    split at chain
    · rename_i other
      have prev := ih first chain
      simp at other
      cases f : fresh m <;> simp [due,f,other] at prev ⊢ <;> omega
    · rename_i same
      simp at same
      split at chain
      · rename_i good
        have prev := ih m.now chain
        cases first <;> cases old : m.old <;> cases now : m.now <;>
          simp [old,now,due,fresh,same] at good prev ⊢ <;> omega
      · contradiction

theorem importBalance {bs : List Block} (ok : ∀ b ∈ bs, Accepted b)
    (key : Nat) (first last : Bool)
    (chain : carry key first (bs.flatMap Block.items) = some last) :
    first.toNat + (bs.flatMap Block.actual).count key = last.toNat := by
  rw [(manyBlocks ok).count_eq]
  exact balance key _ first last chain

theorem importOnce {bs : List Block} (ok : ∀ b ∈ bs, Accepted b)
    (key : Nat) (first last : Bool)
    (chain : carry key first (bs.flatMap Block.items) = some last) :
    (bs.flatMap Block.actual).count key ≤ 1 := by
  have eq := importBalance ok key first last chain
  cases last <;> simp at eq <;> omega

theorem paidCut {xs ys : List Block} (ok : ∀ b ∈ xs ++ ys, Accepted b)
    (key : Nat) (first last : Bool)
    (chain : carry key first ((xs ++ ys).flatMap Block.items) = some last)
    (paid : key ∈ xs.flatMap Block.actual) : key ∉ ys.flatMap Block.actual := by
  have bound := importOnce ok key first last chain
  rw [List.flatMap_append,List.count_append] at bound
  have nz : (xs.flatMap Block.actual).count key ≠ 0 := by
    exact fun h => List.count_eq_zero.mp h paid
  exact List.count_eq_zero.mp (by omega)

theorem paidExactly {bs : List Block} (ok : ∀ b ∈ bs, Accepted b)
    (key : Nat) (first last : Bool)
    (chain : carry key first (bs.flatMap Block.items) = some last) :
    key ∈ bs.flatMap Block.actual ↔ first = false ∧ last = true := by
  have eq := importBalance ok key first last chain
  have iff := List.count_eq_zero (a := key) (l := bs.flatMap Block.actual)
  cases first <;> cases last <;> simp at eq ⊢ <;> grind

def lookupTime (xs : List Msg) (key : Nat) : Nat :=
  ((xs.find? fun m => m.key.hash == key).map (fun m => m.key.time)).getD 0

instance (c : Place) (m : Msg) : Decidable (legal c m) := by
  unfold legal
  infer_instance

instance (a b : Msg) : Decidable (earlier a b) := by
  unfold earlier Place.upTo
  infer_instance

def audit (b : Block) : Bool :=
  b.items.all (fun m => decide (legal b.claim m)) &&
  decide (b.items.Pairwise earlier) &&
  walk b.claim b.items b.actual.length &&
  (visits b.claim b.items b.actual.length).all (fun m =>
    decide (checked b.claim m = true → m.got = true →
      m.key.hash ∈ b.actual ∧ m.key.time = lookupTime b.items m.key.hash))

theorem auditSound {b : Block} (h : audit b = true) : Accepted b := by
  simp only [audit,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,lookupTime b.items,h.2⟩

#print axioms oneBlock
#print axioms dueAppend
#print axioms manyBlocks
#print axioms cut
#print axioms balance
#print axioms importBalance
#print axioms importOnce
#print axioms paidCut
#print axioms paidExactly
#print axioms auditSound


def observed (bs : List Block) := (bs.flatMap Block.items).map (fun m => m.key.hash)

def settled (bs : List Block) : Bool :=
  bs.all audit && (observed bs).all (fun k => carry k false (bs.flatMap Block.items) == some true)

theorem settledExact {bs : List Block} (h : settled bs = true) (k : Nat) :
    (bs.flatMap Block.actual).count k = if k ∈ observed bs then 1 else 0 := by
  simp only [settled,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  have ok : ∀ b ∈ bs, Accepted b := fun b hb => auditSound (h.1 b hb)
  split
  · rename_i mem
    simpa using importBalance ok k false true (h.2 k mem)
  · rename_i missing
    apply List.count_eq_zero.mpr
    intro mem
    have hd := (manyBlocks ok).mem_iff.mp mem
    obtain ⟨m,hm,eq⟩ := List.mem_map.mp hd
    exact missing (List.mem_map.mpr ⟨m,(List.mem_filter.mp hm).1,eq⟩)

#print axioms settledExact

private def item (old now got : Bool) : Msg := ⟨⟨1,7⟩,old,now,got⟩
private def pending : Block := ⟨⟨0,0⟩,[item false false false],[]⟩
private def pay : Block := ⟨⟨1,7⟩,[item false true true],[7]⟩
private def again : Block := ⟨⟨1,7⟩,[item true true false],[]⟩
private def gap : Block := ⟨⟨0,0⟩,[],[]⟩

#guard settled [pending,pay,gap,again]
#guard settled [gap,gap]
#guard !settled [pending,gap]
#guard !settled [pay,gap,pay]
#guard !settled [pay,pending]
#guard !settled [again]
#guard !audit {pay with actual := [8]}
#guard !audit {pay with actual := [7,7]}
#guard !audit {pay with items := [item false true true,item false true true]}
#guard carry 7 true [item true true false] == some true

end QueueHistory
