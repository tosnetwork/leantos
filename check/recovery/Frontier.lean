import Once
namespace PairedHistory.Readback
open Effects

-- Classification need only be correct on the physically present labels.
def live (skip : String → Bool) (physical : List String) :=
  physical.filter (fun m => !skip m)

structure Audit (sent paid physical : List String) (skip : String → Bool) : Prop where
  unique : sent.Nodup
  once : paid.Nodup
  origin : paid ⊆ sent
  localCheck : ∀ m ∈ physical, skip m = paid.contains m
  order : (live skip physical).Sublist sent
  balance : (live skip physical).length + paid.length = sent.length

theorem exactFrontier {sent paid physical skip} (a : Audit sent paid physical skip) :
    live skip physical = waiting sent paid := by
  obtain ⟨nd,mem⟩ := partition sent paid a.unique a.once a.origin
  have p : (waiting sent paid ++ paid).Perm sent := by
    apply (List.perm_ext_iff_of_nodup nd a.unique).mpr
    simpa only [List.mem_append] using fun i => (mem i).symm
  have len := p.length_eq
  rw [List.length_append] at len
  have fixed : waiting (live skip physical) paid = live skip physical := by
    apply List.filter_eq_self.mpr
    intro m hm
    obtain ⟨present,kept⟩ := List.mem_filter.mp hm
    rw [← a.localCheck m present]; exact kept
  have sub : (waiting (live skip physical) paid).Sublist (waiting sent paid) :=
    a.order.filter _
  rw [fixed] at sub
  exact sub.eq_of_length (Nat.add_right_cancel (a.balance.trans len.symm))

variable {send : Events} {src : Source} {q q' : List String} {s t : String → Bool}
  {book x c r ys changes last}

theorem admits {h : History}
    (a : Audit (h.flatMap send) (h.flatMap (credited src)) q s) :
    agrees send (credited src) h (live s q) = true := by
  apply (agreesIff _ _ _ _).mpr
  rw [exactFrontier a]
  exact ⟨a.unique.filter _,fun _ => Iff.rfl⟩

variable (start : readPair book x = some (c,r))
    (ok : collect book x r ys = some (changes,last))
    (first : Audit (c.flatMap send) (c.flatMap (credited src)) q s)
    (final : Audit (last.flatMap send) (last.flatMap (credited src)) q' t)
include start ok first final

theorem survivingOrder :
    live t q' = waiting (live s q) (changes.flatMap (credited src)) ++
      waiting (changes.flatMap send) (last.flatMap (credited src)) := by
  rw [exactFrontier final,exactFrontier first]
  exact carry start ok send (credited src)

theorem removedCharge (p : Block → Bool) {m : String} (visible : m ∈ live s q)
    (removed : m ∉ live t q') :
    ∃ tx : Tx, payments src m (service p c) = [] ∧
      payments src m (additions p c last) = [tx] ∧
      payments src m (service p last) = [tx] ∧ src tx.1 = some m :=
  receipt start ok p src send _ _ (admits first) (admits final) final.once visible removed

theorem staleCharge (p : Block → Bool) {m : String} (present : m ∈ q) (skip : s m = true) :
    m ∉ live t q' ∧ payments src m (additions p c last) = [] ∧
    ∃ tx, payments src m (service p c) = [tx] ∧ payments src m (service p last) = [tx] := by
  rw [first.localCheck m present,List.contains_iff_mem] at skip
  exact ⟨noRequeue start ok ((agreesIff _ _ _ _).mp (admits final)) skip,
    settled start ok p src m final.once skip⟩

#print axioms exactFrontier
#print axioms admits
#print axioms survivingOrder
#print axioms removedCharge
#print axioms staleCharge
end PairedHistory.Readback

namespace PairedHistory.Readback
def check (sent paid physical : List String) (skip : String → Bool) : Bool :=
  decide sent.Nodup && decide paid.Nodup && paid.all sent.contains &&
  physical.all (fun m => skip m == paid.contains m) &&
  decide ((live skip physical).Sublist sent) &&
  decide ((live skip physical).length + paid.length = sent.length)

theorem checkIff {sent paid physical skip} :
    check sent paid physical skip = true ↔ Audit sent paid physical skip := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    beq_iff_eq]
  exact ⟨fun ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ => ⟨a,b,fun {m} => c m,d,e,f⟩,
    fun z => ⟨⟨⟨⟨⟨z.unique,z.once⟩,fun _ hm => z.origin hm⟩,z.localCheck⟩,z.order⟩,z.balance⟩⟩
#print axioms checkIff
end PairedHistory.Readback
