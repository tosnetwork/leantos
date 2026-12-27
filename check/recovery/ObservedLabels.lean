import Coverage

namespace PairedHistory.Readback
open Effects NeighborQueue

-- Compare only identifiers seen in this catalog. A repeated visit of
-- the same identifier may reuse its label.
def importIds (v : QueueReadback.Block) :=
  (QueueReadback.importsOf v).map (fun r => r.id)

def observedIds (view : View) (book : History) :=
  book.flatMap fun b =>
    importIds (view b) ++ (QueueReadback.seen (view b).prefixRead).map (fun m => m.key.hash)

def separates (label : Label) (ids : List Nat) : Bool :=
  ids.all fun i => ids.all fun j => label i != label j || i == j

theorem separatesIff (label : Label) (ids : List Nat) :
    separates label ids = true ↔ ∀ i ∈ ids, ∀ j ∈ ids, label i = label j → i = j := by
  simp only [separates,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · intro h i hi j hj eq
    exact (h i hi j hj).resolve_left (by simp [eq])
  · intro h i hi j hj
    by_cases e : label i = label j
    · exact .inr (h i hi j hj e)
    · exact .inl e

theorem distinctImports {v : QueueReadback.Block} (ok : QueueReadback.admitted v = true) :
    (importIds v).Nodup := by
  have inputs := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have p := (QueueReadback.receiptChain (c := v.claim) (n := v.counter)
    (vs := v.prefixRead) (rows := v.descriptors) ok).2.2.map (fun r => r.id)
  apply p.nodup_iff.mpr
  have e : (QueueKinds.consumed (QueueReadback.seen v.prefixRead)
      (QueueReadback.receipt v.descriptors)).map (fun r => r.id) =
      due (QueueReadback.seen v.prefixRead) := by
    rw [QueueKinds.consumed,List.map_map]
    exact List.map_congr_left fun m hm => (QueueReadback.bound inputs).key m hm
  rw [e]
  exact QueueReadback.distinctDue inputs

variable {label : Label} {view : View} {book : History} {src : Source} {emit : Events}

theorem importedObserved {b : Block} (hb : b ∈ book) {i : Nat}
    (hi : i ∈ importIds (view b)) : i ∈ observedIds view book :=
  List.mem_flatMap.mpr ⟨b,hb,List.mem_append_left _ hi⟩

theorem blockChecks {prev : List String} {b : Block}
    (ok : checkedBlocks label view emit (credited src) prev book = true) (hb : b ∈ book) :
    QueueReadback.admitted (view b) = true ∧ declared label (view b) ⊆ credited src b := by
  induction book generalizing prev with
  | nil => contradiction
  | cons a rest ih =>
    simp only [checkedBlocks,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at ok
    rcases List.mem_cons.mp hb with e|tail
    · subst b
      exact ⟨ok.1.1.1.1,fun {_} => ok.1.1.1.2 _⟩
    · exact ih ok.2 tail

theorem creditedOnce {b : Block} {m : String} (hb : b ∈ book)
    (once : (book.flatMap (credited src)).Nodup) (paid : m ∈ credited src b) :
    ∃ tx : Tx, payments src m b.tx = [tx] ∧ payments src m (ledger book) = [tx] ∧
      src tx.1 = some m := by
  have present : m ∈ book.flatMap (credited src) := List.mem_flatMap.mpr ⟨b,hb,paid⟩
  have one : (payments src m (ledger book)).length = 1 := by
    rw [countPayments]
    exact once.count_of_mem present
  obtain ⟨tx,e⟩ := List.length_eq_one_iff.mp one
  have sub : b.tx.Sublist (ledger book) := by
    obtain ⟨u,v,e⟩ := List.append_of_mem hb
    rw [ledger,e,List.flatMap_append,List.flatMap_cons]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have part := sub.filter (fun t => src t.1 == some m)
  change (payments src m b.tx).Sublist (payments src m (ledger book)) at part
  rw [e] at part
  have positive : (payments src m b.tx).length = 1 := by
    have le := part.length_le
    have h := countPayments src m [b]
    simp only [ledger,List.flatMap_cons,List.flatMap_nil,List.append_nil] at h
    have nz := List.count_pos_iff.mpr paid
    simp at le
    omega
  have eq := part.eq_of_length positive
  exact ⟨tx,eq,e,eq_of_beq (List.mem_filter.mp (show tx ∈ payments src m b.tx by simp [eq])).2⟩

def imports (view : View) (book : History) :=
  book.flatMap fun b => importIds (view b)

variable {prev : List String}
  (ok : checkedBlocks label view emit (credited src) prev book = true)
  (once : (book.flatMap (credited src)).Nodup)
  (sep : separates label (observedIds view book) = true)

include ok once in
theorem perImport {b : Block} (hb : b ∈ book) {i : Nat} (hi : i ∈ importIds (view b)) :
    ∃ tx : Tx, payments src (label i) b.tx = [tx] ∧
      payments src (label i) (ledger book) = [tx] ∧ src tx.1 = some (label i) := by
  obtain ⟨_,sub⟩ := blockChecks ok hb
  apply creditedOnce hb once
  apply sub
  simpa only [declared,importIds,List.map_map,Function.comp_def] using List.mem_map_of_mem (f := label) hi

include ok once sep in
theorem different {b c : Block} {i j : Nat}
    (hb : b ∈ book) (hi : i ∈ importIds (view b))
    (hc : c ∈ book) (hj : j ∈ importIds (view c)) (ne : i ≠ j) :
    ∃ x y : Tx, payments src (label i) b.tx = [x] ∧
      payments src (label j) c.tx = [y] ∧ x.1 ≠ y.1 := by
  obtain ⟨x,hx,_,sx⟩ := perImport ok once hb hi
  obtain ⟨y,hy,_,sy⟩ := perImport ok once hc hj
  refine ⟨x,y,hx,hy,?_⟩
  intro eq
  apply ne
  apply (separatesIff _ _).mp sep i (importedObserved hb hi) j (importedObserved hc hj)
  exact Option.some.inj (sx.symm.trans ((congrArg src eq).trans sy))

include ok once sep in
theorem distinctLabels :
    ((imports view book).map label).Nodup ∧
    (imports view book).map label ⊆ book.flatMap (credited src) := by
  induction book generalizing prev with
  | nil => simp [imports]
  | cons b rest ih =>
    obtain ⟨adm,sub⟩ := blockChecks ok (List.mem_cons_self)
    have localSub : (importIds (view b)).map label ⊆ credited src b := by
      simpa only [declared,importIds,List.map_map,Function.comp_def] using sub
    have sepHere := (separatesIff _ _).mp sep
    have sepRest : separates label (observedIds view rest) = true := by
      apply (separatesIff _ _).mpr
      intro i hi j hj
      exact sepHere i (List.mem_append_right _ hi) j (List.mem_append_right _ hj)
    have here : ((importIds (view b)).map label).Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply (List.nodup_iff_pairwise_ne.mp (distinctImports adm)).imp_of_mem
      intro i j hi hj ne eq
      exact ne (sepHere _ (importedObserved List.mem_cons_self hi) _
        (importedObserved List.mem_cons_self hj) eq)
    rw [List.flatMap_cons,List.nodup_append] at once
    obtain ⟨nd,tail⟩ := ih (Bool.and_eq_true_iff.mp ok).2 once.2.1 sepRest
    rw [imports,List.flatMap_cons,List.map_append,List.nodup_append,List.flatMap_cons]
    refine ⟨⟨here,nd,?_⟩,?_⟩
    · intro i hi j hj
      exact once.2.2 i (localSub hi) j (tail hj)
    · intro i hi
      exact List.mem_append.mpr ((List.mem_append.mp hi).imp (fun h => localSub h) (fun h => tail h))

include ok once sep in
theorem assigned :
    let ids := imports view book
    let rows := linked src (ledger book) (ids.map label)
    rows.length = ids.length ∧ rows.map (fun t => src t.1) = ids.map (some ∘ label) ∧
      (rows.map Prod.fst).Nodup := by
  obtain ⟨nd,sub⟩ := distinctLabels ok once sep
  have project (ms : List String) (h : ms ⊆ book.flatMap (credited src)) :
      (linked src (ledger book) ms).map (fun t => src t.1) = ms.map some := by
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      obtain ⟨b,hb,paid⟩ := List.mem_flatMap.mp (h List.mem_cons_self)
      obtain ⟨tx,_,one,key⟩ := creditedOnce hb once paid
      have recEq := ih (fun {_} hy => h (List.mem_cons_of_mem _ hy))
      simp only [linked,List.flatMap_cons,one,List.map_cons,
        key,List.cons_append,List.nil_append] at recEq ⊢
      rw [recEq]
  have p := project _ sub
  have n := congrArg List.length p
  simp only [List.length_map] at n
  refine ⟨n,by simpa only [List.map_map] using p,?_⟩
  have mapped : (((imports view book).map label).map some).Nodup := by
    simpa [List.nodup_iff_pairwise_ne,List.pairwise_map] using nd
  rw [←p,List.nodup_iff_pairwise_ne,List.pairwise_map] at mapped
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact mapped.imp fun ne e => ne (congrArg src e)

namespace LabelExample

private def pair : QueueReadback.Block :=
  ⟨⟨9,2⟩,[(⟨1,4,.final⟩,8),(⟨2,5,.final⟩,9)],
    [(⟨⟨8,1⟩,false,true,true⟩,4),(⟨⟨9,2⟩,false,true,true⟩,5)],2⟩

private def one : Block := ⟨(1,1,1,"read"),[("x",5)],["1"],[]⟩
private def full : Block := { one with tx := [("y",7),("x",5)], delivered := ["2","1"] }
private def source : Source := fun x => if x == "x" then some "1" else some "2"

#guard checkedBlocks (fun _ => "1") (fun _ => pair) (fun _ => []) (credited source) [] [one]
#guard !separates (fun _ => "1") (observedIds (fun _ => pair) [one])
#guard !checkedBlocks toString (fun _ => pair) (fun _ => []) (credited source) [] [one]
#guard separates (fun _ => "1") [1,1]
#guard separates (fun i => if i == 2 then "2" else "1") (observedIds (fun _ => pair) [full])
#guard linked source (ledger [full]) ["1","2"] == [("x",5),("y",7)]

example :
    let ids := imports (fun _ => pair) [full]
    let rows := linked source (ledger [full]) (ids.map toString)
    rows.length = ids.length ∧ rows.map (fun t => source t.1) = ids.map (some ∘ toString) ∧
      (rows.map Prod.fst).Nodup := by
  apply assigned (emit := fun _ => []) (prev := []) (view := fun _ => pair)
    (label := toString) (book := [full]) (src := source)
  all_goals decide

end LabelExample
end PairedHistory.Readback

#print axioms PairedHistory.Readback.separatesIff
#print axioms PairedHistory.Readback.distinctImports
#print axioms PairedHistory.Readback.importedObserved
#print axioms PairedHistory.Readback.blockChecks
#print axioms PairedHistory.Readback.creditedOnce
#print axioms PairedHistory.Readback.perImport
#print axioms PairedHistory.Readback.different
#print axioms PairedHistory.Readback.distinctLabels
#print axioms PairedHistory.Readback.assigned
