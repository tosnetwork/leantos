import PairedHistory

namespace PairedHistory.Effects

-- The projections use one opaque label per internal message. The catalog
-- supplies the mapping from transactions to internal sends and receipts.
abbrev Events := Block → List String

def waiting (sent received : List String) :=
  sent.filter (fun id => !received.contains id)

def outstanding (send receive : Events) (h : History) :=
  waiting (h.flatMap send) (h.flatMap receive)

-- The order here is emission order. A native queue may use another order.
-- Membership comparison admits different queue enumerations.
def reflects (send receive : Events) (h : History) (queue : List String) :=
  let pending := outstanding send receive h
  queue.Nodup ∧ ∀ id, id ∈ queue ↔ id ∈ pending

def agrees (send receive : Events) (h : History) (queue : List String) : Bool :=
  let pending := outstanding send receive h
  decide queue.Nodup && queue.all pending.contains && pending.all queue.contains

theorem agreesIff (emit accept : Events) (h : History) (queue : List String) :
    agrees emit accept h queue = true ↔ reflects emit accept h queue := by
  simp only [agrees,reflects,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem]
  exact ⟨fun ⟨⟨n,f⟩,g⟩ => ⟨n,fun i => ⟨f i,g i⟩⟩,
    fun ⟨n,p⟩ => ⟨⟨n,fun i => (p i).mp⟩,fun i => (p i).mpr⟩⟩

theorem partition (sent received : List String) (unique : sent.Nodup)
    (once : received.Nodup) (origin : received ⊆ sent) :
    (waiting sent received ++ received).Nodup ∧
    ∀ id, id ∈ sent ↔ id ∈ waiting sent received ∨ id ∈ received := by
  constructor
  · refine List.nodup_append.mpr ⟨unique.filter _,once,?_⟩
    intro a ha b hb eq
    subst b
    simp [waiting,hb] at ha
  · intro id
    simp [waiting]
    by_cases h : id ∈ received
    · simp [h,origin h]
    · simp [h]

variable {book : History} {x : Pair} {c r changes last : History} {ys : List Pair}
    {send receive : Events} {q q' : List String}

-- A message emitted and paid in the same increment need never appear
-- on either side of the restart boundary.
theorem carry (start : readPair book x = some (c,r))
    (ok : collect book x r ys = some (changes,last)) (emit accept : Events) :
    outstanding emit accept last =
      waiting (outstanding emit accept c) (changes.flatMap accept) ++
      waiting (changes.flatMap emit) (last.flatMap accept) := by
  rw [← (trace start ok).1]
  simp [outstanding,waiting,List.filter_append,List.filter_filter,Bool.not_or,Bool.and_comm]

theorem noRequeue (start : readPair book x = some (c,r))
    (ok : collect book x r ys = some (changes,last))
    (seen : reflects send receive last q') {id : String} (paid : id ∈ c.flatMap receive) :
    id ∉ q' := by
  rw [seen.2,← (trace start ok).1]
  simp [outstanding,waiting,paid,-List.mem_flatMap]

theorem removedIffPaid (start : readPair book x = some (c,r))
    (ok : collect book x r ys = some (changes,last))
    (before : reflects send receive c q) (after : reflects send receive last q')
    {id : String} (queued : id ∈ q) :
    id ∉ q' ↔ id ∈ changes.flatMap receive := by
  have prior := (before.2 id).mp queued
  simp [outstanding,waiting,-List.mem_flatMap] at prior
  rw [after.2,← (trace start ok).1]
  simp [outstanding,waiting,prior.1,prior.2,-List.mem_flatMap]
  exact fun h _ => h

theorem paidOnce (start : readPair book x = some (c,r))
    (ok : collect book x r ys = some (changes,last))
    (before : reflects send receive c q) (after : reflects send receive last q')
    (unique : (book.flatMap receive).Nodup)
    {id : String} (queued : id ∈ q) (gone : id ∉ q') :
    (changes.flatMap receive).count id = 1 := by
  have paid := (removedIffPaid start ok before after queued).mp gone
  exact (List.nodup_append.mp (traceFresh start ok receive unique)).2.1.count_of_mem paid

-- Dropping one label and introducing another with the same queue size
-- cannot establish continuity. Check the identifiers at both endpoints.
theorem observedPartition (start : readPair book x = some (c,r))
    (ok : collect book x r ys = some (changes,last))
    (seen : reflects send receive last q')
    (unique : (book.flatMap send).Nodup) (once : (book.flatMap receive).Nodup)
    (origin : last.flatMap receive ⊆ last.flatMap send) :
    (q' ++ last.flatMap receive).Nodup ∧
    ∀ id, id ∈ last.flatMap send ↔ id ∈ q' ∨ id ∈ last.flatMap receive := by
  have fresh (project : Events) (u : (book.flatMap project).Nodup) :
      (last.flatMap project).Nodup := by
    rw [← (trace start ok).1,List.flatMap_append]
    exact traceFresh start ok project u
  obtain ⟨nd,part⟩ := partition _ _ (fresh send unique) (fresh receive once) origin
  obtain ⟨_,right,apart⟩ := List.nodup_append.mp nd
  exact ⟨List.nodup_append.mpr ⟨seen.1,right,fun a ha => apart a ((seen.2 a).mp ha)⟩,
    fun id => by rw [seen.2];exact part id⟩

#print axioms agreesIff
#print axioms partition
#print axioms carry
#print axioms noRequeue
#print axioms removedIffPaid
#print axioms paidOnce
#print axioms observedPartition

end PairedHistory.Effects

namespace PairedHistory.Effects
private def emitted (b : Block) := if b.id.1 == 1 then ["m","n"] else ["p","r"]
private def pendingBlock : Block := ⟨(1,0,1,"a"),[("s",3)],[],["n","m"]⟩
private def paidBlock : Block := ⟨(2,0,2,"b"),[("t",7)],["m","p"],["n","r"]⟩
private def book := [pendingBlock,paidBlock]

#guard agrees emitted Block.delivered [pendingBlock] pendingBlock.queued
#guard agrees emitted Block.delivered book paidBlock.queued
#guard !(agrees emitted Block.delivered book ["r","r","n"])
#guard !(agrees emitted Block.delivered book ["n","m"])
#guard !(agrees emitted Block.delivered book ["n"])
#guard outstanding emitted Block.delivered book == ["n","r"]
end PairedHistory.Effects
