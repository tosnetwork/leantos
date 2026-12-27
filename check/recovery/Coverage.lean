import Schedule
import QueueReadback

namespace PairedHistory.Readback
open Effects NeighborQueue
abbrev View := PairedHistory.Block → QueueReadback.Block
abbrev Label := Nat → String

def scanned (label : Label) (v : QueueReadback.Block) :=
  (QueueReadback.seen v.prefixRead).map (fun m => label m.key.hash)
def declared (label : Label) (v : QueueReadback.Block) :=
  (QueueReadback.importsOf v).map (fun r => label r.id)
def nonFresh (label : Label) (v : QueueReadback.Block) :=
  ((QueueReadback.seen v.prefixRead).filter (fun m => !NeighborQueue.fresh m)).map (fun m => label m.key.hash)

theorem matchNew (label : Label) {v : QueueReadback.Block}
    (h : QueueReadback.admitted v = true) :
    (declared label v).Perm
      (((QueueReadback.seen v.prefixRead).filter NeighborQueue.fresh).map (fun m => label m.key.hash)) := by
  have inputs := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  have perm := (QueueReadback.receiptChain (c := v.claim) (n := v.counter)
    (vs := v.prefixRead) (rows := v.descriptors) h).2.2.map (fun r => label r.id)
  refine perm.trans (List.Perm.of_eq ?_)
  rw [QueueKinds.consumed,List.map_map]
  exact List.map_congr_left fun m hm => congrArg label ((QueueReadback.bound inputs).key m hm)

theorem decomposition (label : Label) {v : QueueReadback.Block}
    (h : QueueReadback.admitted v = true) :
    (declared label v ++ nonFresh label v).Perm (scanned label v) := by
  have p := (List.filter_append_perm NeighborQueue.fresh (QueueReadback.seen v.prefixRead)).map
    (fun m => label m.key.hash)
  rw [List.map_append] at p
  exact ((matchNew label h).append_right _).trans p

variable (label : Label) (view : View) (emit pay : Events)
-- Link each visited prefix to its block. Every non-fresh visit must already
-- have a payment in the prior history, including any stopping visit.
def checkedBlocks : List String → History → Bool
 | _,[] => true
 | prev,b::bs =>
    let desc := declared label (view b)
    QueueReadback.admitted (view b) &&
    desc.all (pay b).contains &&
    (pay b).all (desc ++ emit b).contains &&
    (nonFresh label (view b)).all prev.contains &&
    checkedBlocks (prev ++ pay b) bs

def scans (h : History) := h.flatMap (fun b => scanned label (view b))

theorem bounds (prev : List String) (h : History)
    (ok : checkedBlocks label view emit pay prev h = true) :
    scans label view h ⊆ prev ++ h.flatMap pay ∧
      h.flatMap pay ⊆ scans label view h ++ h.flatMap emit := by
  induction h generalizing prev with
  | nil => simp [scans]
  | cons b bs ih =>
    simp only [checkedBlocks,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at ok
    obtain ⟨⟨⟨⟨a,d⟩,p⟩,old⟩,tail⟩ := ok
    obtain ⟨left,right⟩ := ih _ tail
    have row := decomposition label a
    simp only [scans,List.flatMap_cons,List.subset_def,List.mem_append] at left right ⊢
    simp only [List.mem_append] at p
    constructor
    · intro i hi
      rcases hi with now|later
      · rcases List.mem_append.mp (row.mem_iff.mpr now) with paid|seen
        · exact .inr (.inl (d _ paid))
        · exact .inl (old _ seen)
      · rcases left later with (h|h)|h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
    · intro i hi
      rcases hi with now|later
      · rcases p _ now with paid|localPay
        · exact .inl (.inl (row.mem_iff.mp (List.mem_append_left _ paid)))
        · exact .inr (.inl localPay)
      · rcases right later with h|h
        · exact .inl (.inr h)
        · exact .inr (.inr h)

theorem coverage {c changes : History} {q}
    (ok : checkedBlocks label view emit pay (c.flatMap pay) changes = true)
    (first : agrees emit pay c q = true)
    (unique : (c.flatMap emit ++ changes.flatMap emit).Nodup) :
    ∀ m ∈ q, m ∈ scans label view changes ↔ m ∈ changes.flatMap pay := by
  intro m queued
  have pending := ((agreesIff _ _ _ _).mp first).2 m |>.mp queued
  simp [outstanding,waiting,-List.mem_flatMap] at pending
  obtain ⟨a,b⟩ := bounds label view emit pay _ _ ok
  exact ⟨fun seen => (List.mem_append.mp (a seen)).resolve_left pending.2,
    fun paid => (List.mem_append.mp (b paid)).resolve_right
      (fun later => (List.nodup_append.mp unique).2.2 m pending.1 m later rfl)⟩

#print axioms matchNew
#print axioms decomposition
#print axioms bounds
#print axioms coverage
end PairedHistory.Readback

namespace PairedHistory.Readback
open Effects
variable {label : Label} {view : View} {emit pay : Events}

theorem cut (prev : List String) (a b : History) :
    checkedBlocks label view emit pay prev (a ++ b) = true ↔
      checkedBlocks label view emit pay prev a = true ∧
      checkedBlocks label view emit pay (prev ++ a.flatMap pay) b = true := by
  induction a generalizing prev with
  | nil => simp [checkedBlocks]
  | cons x xs ih =>
    simp only [List.cons_append,checkedBlocks,List.flatMap_cons,Bool.and_eq_true,
      ih,List.append_assoc,and_assoc]

theorem checkedCost {book x c r ys changes last src q q'}
    (start : readPair book x = some (c,r))
    (ok : collect book x r ys = some (changes,last))
    (first : agrees emit (credited src) c q = true)
    (final : agrees emit (credited src) last q' = true)
    (unique : (book.flatMap emit).Nodup)
    (once : (book.flatMap (credited src)).Nodup)
    (valid : checkedBlocks label view emit (credited src) [] book = true)
    (p : Block → Bool) :
    let tx := additions p c last
    let rows := linked src tx (takeOnce q (scans label view changes))
    let old := linked src tx (waiting q q')
    rows.Perm old ∧ rows.length = (waiting q q').length ∧
      (rows.map Prod.snd).sum = (old.map Prod.snd).sum := by
  obtain ⟨e,tail,h⟩ := trace start ok
  rw [← h] at valid once
  have prefixOK := ((cut [] last tail).mp valid).1
  rw [← e] at prefixOK
  have seg := ((cut [] c changes).mp prefixOK).2
  have observed := coverage label view emit (credited src) (c := c) (changes := changes)
    seg first (traceFresh start ok emit unique)
  rw [List.flatMap_append] at once
  exact scheduleCost start ok first final observed p (List.nodup_append.mp once).1
#print axioms cut
#print axioms checkedCost
end PairedHistory.Readback

namespace PairedHistory.Readback.CoverageExample
open Effects

-- The first block pays 2 immediately and leaves 1 outstanding. The
-- next traversal sees 2 again before it reaches the new payment for 1.
private def initial : Block := ⟨(1,0,1,"first"),[("old",5)],["2"],["1"]⟩
private def later : Block := ⟨(2,1,1,"last"),[("new",7)],["1"],[]⟩
private def book := [initial,later]
private def source : Source
  | "old" => some "2"
  | "new" => some "1"
  | _ => none
private def send : Events := fun b => if b.id.1 = 1 then ["1","2"] else []
private def emptyView : QueueReadback.Block := ⟨⟨0,0⟩,[],[],0⟩
private def imported : QueueReadback.Block :=
  ⟨⟨9,1⟩,[(⟨1,4,.final⟩,9)],
   [(⟨⟨6,2⟩,true,true,false⟩,3),(⟨⟨9,1⟩,false,true,true⟩,4)],1⟩
private def view : View := fun b => if b.id.1 = 1 then emptyView else imported
private def accept := checkedBlocks toString view send (credited source)
private def snap (n : Nat) : Pair :=
  let h := through book n
  ⟨0,0,n,n,n,n,n,n,h.map (fun b => (b.id,2^22)),h.map (fun b => (b.id,2^10))⟩

#guard accept [] book
#guard accept ["2"] [later]
#guard !accept [] [later]
#guard !accept ["2"] [{later with tx := []}]
#guard !accept ["2"] [{later with tx := [("new",7),("old",5)]}]
#guard !checkedBlocks toString (fun _ => emptyView) send (credited source) ["2"] [later]
#guard !checkedBlocks toString (fun _ => {imported with counter := 0}) send (credited source) ["2"] [later]
#guard !QueueReadback.admitted {imported with descriptors := [(⟨1,3,.final⟩,9)]}
#guard scans toString view [later] = ["2","1"]
#guard takeOnce ["1"] (scans toString view [later]) = ["1"]

example :
    let tx := additions (fun _ => true) [initial] book
    let rows := linked source tx (takeOnce ["1"] (scans toString view [later]))
    let old := linked source tx (waiting ["1"] [])
    rows.Perm old ∧ rows.length = (waiting ["1"] []).length ∧
      (rows.map Prod.snd).sum = (old.map Prod.snd).sum := by
  apply checkedCost (book := book) (x := snap 1) (r := [initial])
    (ys := [snap 1,snap 2]) (emit := send)
  all_goals decide

end PairedHistory.Readback.CoverageExample
