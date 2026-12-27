import Prefix

namespace PairedHistory.Readback.Receipts.Reopen

structure Snapshot where
  book : History
  rows : List Row
  deriving DecidableEq

def accepted (x y : Snapshot) : Bool :=
  consistent y.rows y.book &&
  y.book.take x.book.length == x.book &&
  y.rows.take (ledger x.book).length == x.rows

def scan (x : Snapshot) : List Snapshot → Option (Snapshot × List Row)
  | [] => if consistent x.rows x.book then some (x,[]) else none
  | y::ys => do
    if !accepted x y then none else
    let (z,rest) ← scan y ys
    return (z,y.rows.drop (ledger x.book).length ++ rest)

variable {x y z : Snapshot} {ys : List Snapshot} {extra : List Row}

theorem repeated (ok : consistent x.rows x.book = true) :
    accepted x x = true := by
  have h := ok
  simp only [consistent,Bool.and_eq_true,beq_iff_eq] at h
  simp [accepted,ok,←h.1.1]

theorem retry (ok : consistent x.rows x.book = true) :
    scan x (x::ys) = scan x ys := by
  have h := ok
  simp only [consistent,Bool.and_eq_true,beq_iff_eq] at h
  rw [scan]
  cases eq : scan x ys <;> simp [repeated ok,←h.1.1]

-- Any one read may be repeated in place, including on a rejected run.
theorem duplicate (x y : Snapshot) (before after : List Snapshot) :
    scan x (before ++ y::y::after) = scan x (before ++ y::after) := by
  induction before generalizing x with
  | nil =>
    by_cases step : accepted x y = true
    · have valid : consistent y.rows y.book = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp step).1).1
      simp only [List.nil_append]
      conv => lhs; rw [scan,retry valid]
      conv => rhs; rw [scan]
    · simp [scan,step]
  | cons a as ih =>
    simp only [List.cons_append]
    conv => lhs; rw [scan,ih]
    conv => rhs; rw [scan]

theorem advance (ok : accepted x y = true) :
    consistent x.rows x.book = true ∧
    ∃ t, y.book = x.book ++ t ∧
      y.rows = x.rows ++ y.rows.drop (ledger x.book).length := by
  simp only [accepted,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨last,cut⟩,rowCut⟩ := ok
  have eq : y.book = x.book ++ y.book.drop x.book.length := by
    conv => rhs; lhs; rw [←cut]
    exact (List.take_append_drop _ _).symm
  have same : y.rows = x.rows ++ y.rows.drop (ledger x.book).length := by
    rw [←rowCut,List.take_append_drop]
  rw [eq] at last
  have prior := (resume _ _ _ last).1
  rw [rowCut] at prior
  exact ⟨prior,_,eq,same⟩

theorem path (ok : scan x ys = some (z,extra)) :
    consistent x.rows x.book = true ∧ consistent z.rows z.book = true ∧
    z.rows = x.rows ++ extra ∧ ∃ t, z.book = x.book ++ t := by
  induction ys generalizing x extra with
  | nil =>
    simp only [scan] at ok
    split at ok
    · rename_i h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      exact ⟨h,h,by simp,[],by simp⟩
    contradiction
  | cons y ys ih =>
    rw [scan] at ok
    by_cases step : accepted x y = true
    · obtain ⟨valid,t,h,r⟩ := advance step
      cases hscan : scan y ys with
      | none => simp [step,hscan] at ok
      | some pair =>
        obtain ⟨a,b⟩ := pair
        simp [step,hscan] at ok
        obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨_,final,rows,u,blocks⟩ := ih hscan
        exact ⟨valid,final,by rw [rows,←List.append_assoc,←r],t++u,by rw [blocks,h,List.append_assoc]⟩
    · simp [step] at ok

theorem unchanged (ok : scan x ys = some (z,extra)) (same : z.book.length = x.book.length) :
    z = x ∧ extra = [] := by
  obtain ⟨a,b,c,t,d⟩ := path ok
  rw [d,List.length_append] at same
  have size : t.length = 0 := by omega
  rw [List.eq_nil_of_length_eq_zero size,List.append_nil] at d
  simp only [consistent,Bool.and_eq_true,beq_iff_eq] at a b
  have len : z.rows.map Row.tx = x.rows.map Row.tx := by rw [b.1.1,d,a.1.1]
  have l := congrArg List.length len
  simp [c] at l
  rw [l,List.append_nil] at c
  exact ⟨by cases z; cases x; simp_all,l⟩

def paid (x : Snapshot) := x.book.flatMap (credited (source x.rows))

theorem effects (ok : scan x ys = some (z,extra)) :
    paid z = paid x ++ extra.filterMap credit ∧
    (paid z).Nodup ∧
    (∀ m ∈ paid x, m ∉ extra.filterMap credit) ∧
    ((x.rows.map key) ++ extra.map key).Nodup ∧
    charges z.book = charges x.book + (extra.map (fun r => r.tx.2)).sum := by
  obtain ⟨a,b,c,_⟩ := path ok
  obtain ⟨old,_⟩ := project a
  obtain ⟨new,nd⟩ := project b
  unfold paid
  have add := new
  conv at add => rhs; rw [c,List.filterMap_append,←old]
  have dis := nd
  rw [add] at dis
  simp only [consistent,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a b
  have ks := b.1.2
  rw [c,List.map_append] at ks
  refine ⟨add,nd,fun m h g => (List.nodup_append.mp dis).2.2 m h m g rfl,ks,?_⟩
  change ((ledger z.book).map Prod.snd).sum = ((ledger x.book).map Prod.snd).sum + _
  rw [←b.1.1,←a.1.1,c]
  simp [Function.comp_def]

namespace Examples

private def payment : Row := ⟨("t",3),"I",false,"m"⟩
private def skipped : Row := ⟨("u",4),"I",true,"s"⟩
private def receipt : Row := ⟨("v",5),"F",false,"n"⟩
private def a : Block := ⟨(1,0,1,"a"),[payment.tx,skipped.tx],["m"],["n"]⟩
private def b : Block := ⟨(2,0,2,"b"),[receipt.tx],["n"],[]⟩
private def first : Snapshot := ⟨[a],[payment,skipped]⟩
private def last : Snapshot := ⟨[a,b],[payment,skipped,receipt]⟩
private def altered : Snapshot := ⟨[a],[{payment with kind := "F"},skipped]⟩
private def emptyQueue : Snapshot := ⟨[{a with queued := []}],[payment,skipped]⟩

#guard scan first [] == some (first,[])
#guard scan first [first,first] == some (first,[])
#guard scan first [first,last,last] == some (last,[receipt])
#guard paid last == ["m","n"]
#guard charges last.book == 12
#guard consistent altered.rows altered.book
#guard paid altered == paid first
#guard (scan first [altered,altered]).isNone
#guard (scan first [emptyQueue]).isNone
#guard (scan last [first]).isNone
#guard (scan first [last,first]).isNone
#guard (scan {first with rows := [payment]} []).isNone
#guard (scan first [{last with rows := [payment,skipped,{receipt with inbound := "m"}]}]).isNone

end Examples

end PairedHistory.Readback.Receipts.Reopen
#print axioms PairedHistory.Readback.Receipts.Reopen.repeated
#print axioms PairedHistory.Readback.Receipts.Reopen.retry
#print axioms PairedHistory.Readback.Receipts.Reopen.duplicate
#print axioms PairedHistory.Readback.Receipts.Reopen.advance
#print axioms PairedHistory.Readback.Receipts.Reopen.path
#print axioms PairedHistory.Readback.Receipts.Reopen.unchanged
#print axioms PairedHistory.Readback.Receipts.Reopen.effects
