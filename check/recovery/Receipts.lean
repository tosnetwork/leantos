import ObservedLabels

namespace PairedHistory.Readback.Receipts

structure Row where
  tx : Tx
  kind : String
  special : Bool
  inbound : String
  deriving DecidableEq

def credit (r : Row) : Option String :=
  if !r.special && (r.kind == "I" || r.kind == "F") then some r.inbound else none

def key (r : Row) := r.tx.1

def source (rows : List Row) : Source := fun k =>
  (rows.find? (fun r => key r == k)).bind credit

def owner (rows : List Row) (m : String) :=
  (rows.find? (fun r => credit r == some m)).map key

def consistent (rows : List Row) (book : History) : Bool :=
  rows.map Row.tx == ledger book && decide (rows.map key).Nodup &&
    rows.all fun r => (credit r).all fun m => owner rows m == some (key r)

variable {rows : List Row} {book : History}

theorem lookup {r : Row} (nd : (rows.map key).Nodup) (mem : r ∈ rows) :
    source rows (key r) = credit r := by
  induction rows with
  | nil => contradiction
  | cons a rs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with h|t
    · subst a
      simp [source]
    · have ne : key a ≠ key r := fun e => nd.1 (e.symm ▸ List.mem_map_of_mem t)
      simpa [source,ne] using ih nd.2 t

theorem unique (f : String → Option String) (nd : (rows.map key).Nodup)
    (back : ∀ r ∈ rows, ∀ m, credit r = some m → f m = some (key r)) :
    (rows.filterMap credit).Nodup := by
  induction rows with
  | nil => simp
  | cons a rs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    have tail := ih nd.2 (fun r h => back r (List.mem_cons_of_mem _ h))
    cases c : credit a with
    | none => simpa [c] using tail
    | some m =>
      simp only [List.filterMap_cons,c,List.nodup_cons]
      refine ⟨?_,tail⟩
      intro mem
      obtain ⟨r,hr,e⟩ := List.mem_filterMap.mp mem
      apply nd.1
      exact List.mem_map.mpr ⟨r,hr,Option.some.inj ((back r
        (List.mem_cons_of_mem _ hr) m e).symm.trans (back a List.mem_cons_self m c))⟩

theorem project (ok : consistent rows book = true) :
    book.flatMap (credited (source rows)) = rows.filterMap credit ∧
    (book.flatMap (credited (source rows))).Nodup := by
  simp only [consistent,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    Option.all_eq_true] at ok
  have eq (part : List Row) (sub : part ⊆ rows) :
      (part.map Row.tx).filterMap (fun t => source rows t.1) = part.filterMap credit := by
    induction part with
    | nil => rfl
    | cons r tail ih =>
      have same := lookup ok.1.2 (sub List.mem_cons_self)
      rw [List.map_cons,List.filterMap_cons,List.filterMap_cons,
        ih (fun {_} h => sub (List.mem_cons_of_mem _ h))]
      simp only [key] at same
      rw [same]
  have e := eq rows (fun {_} h => h)
  rw [ok.1.1,ledger,List.filterMap_flatMap] at e
  change book.flatMap (credited (source rows)) = _ at e
  rw [e]
  exact ⟨rfl,unique (owner rows) ok.1.2 ok.2⟩

theorem ordered {label : Label} {view : View} {emit : Effects.Events} {prev : List String}
    (ok : consistent rows book = true)
    (blocks : checkedBlocks label view emit (credited (source rows)) prev book = true)
    (sep : separates label (observedIds view book) = true) :
    let ids := imports view book
    let selected := linked (source rows) (ledger book) (ids.map label)
    selected.length = ids.length ∧
      selected.map (fun t => source rows t.1) = ids.map (some ∘ label) ∧
      (selected.map Prod.fst).Nodup :=
  assigned blocks (project ok).2 sep

theorem origin {k m : String} (hit : source rows k = some m) :
    ∃ r ∈ rows, key r = k ∧ credit r = some m := by
  obtain ⟨r,found,c⟩ := Option.bind_eq_some_iff.mp hit
  have eq := List.find?_some found
  exact ⟨r,List.mem_of_find?_eq_some found,eq_of_beq eq,c⟩

theorem receipt {label : Label} {view : View} {emit : Effects.Events} {prev : List String}
    {b : Block} {i : Nat} (ok : consistent rows book = true)
    (blocks : checkedBlocks label view emit (credited (source rows)) prev book = true)
    (hb : b ∈ book) (hi : i ∈ importIds (view b)) :
    ∃ r ∈ rows, credit r = some (label i) ∧
      payments (source rows) (label i) b.tx = [r.tx] ∧
      payments (source rows) (label i) (ledger book) = [r.tx] := by
  obtain ⟨t,localPay,allPay,src⟩ := perImport blocks (project ok).2 hb hi
  obtain ⟨r,mem,k,c⟩ := origin src
  have line : r.tx ∈ ledger book := by
    rw [←eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1]
    exact List.mem_map_of_mem mem
  have hit : r.tx ∈ payments (source rows) (label i) (ledger book) := by
    exact List.mem_filter.mpr ⟨line,beq_iff_eq.mpr ((congrArg (source rows) k).trans src)⟩
  rw [allPay,List.mem_singleton] at hit
  exact ⟨r,mem,c,by rw [hit,localPay],by rw [hit,allPay]⟩

private def block : Block := ⟨(1,1,1,"a"),[("x",5),("y",7)],["m","n"],[]⟩
private def x : Row := ⟨("x",5),"F",false,"m"⟩
private def y : Row := ⟨("y",7),"I",false,"n"⟩

#guard consistent [x,y] [block]
#guard !consistent [y,x] [block]
#guard !consistent [x,{y with tx := ("y",8)}] [block]
#guard !consistent [x,{y with inbound := "m"}] [block]
#guard !consistent [x,{y with tx := ("x",7)}] [{block with tx := [("x",5),("x",7)]}]
#guard source [x,y] "x" == some "m"
#guard source [x,y] "y" == some "n"
#guard source [x,y] "absent" == none
#guard source [{x with special := true},y] "x" == none
#guard source [{x with kind := "E"},y] "x" == none

end PairedHistory.Readback.Receipts
#print axioms PairedHistory.Readback.Receipts.lookup
#print axioms PairedHistory.Readback.Receipts.unique
#print axioms PairedHistory.Readback.Receipts.project
#print axioms PairedHistory.Readback.Receipts.ordered
#print axioms PairedHistory.Readback.Receipts.origin
#print axioms PairedHistory.Readback.Receipts.receipt
