import ImportBatches
import QueueValue

namespace PairedHistory.Readback.Inclusion.TransitBalance
open FeePool
open QueueValue (Parcel Delta total principal fees)

-- The transit list contains undelivered parcels only. A delivered parcel
-- can still be in a physical queue until a later cleanup.
def moves (rows : List Entry) (start finish : Nat) :=
  start + (rows.map Entry.outgoing).sum = finish + (rows.map Entry.incoming).sum

theorem compose {xs ys : List Entry} {a b c : Nat}
    (x : moves xs a b) (y : moves ys b c) : moves (xs ++ ys) a c := by
  simp only [moves,List.map_append,List.sum_append] at *
  omega

theorem exports {bits : Nat} {ds : List Delta}
    (ok : ∀ d ∈ ds, QueueValue.test bits d = true) :
    ((ds.map Delta.entry).map Entry.outgoing).sum = total (ds.flatMap Delta.sent) ∧
    ((ds.map Delta.entry).map Entry.incoming).sum = total (ds.flatMap Delta.finals) := by
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons d ds ih =>
    rw [List.forall_mem_cons] at ok
    obtain ⟨x,y⟩ := ih ok.2
    have row := ok.1
    simp only [QueueValue.test,Bool.and_eq_true,decide_eq_true_eq] at row
    obtain ⟨_,_,_,_,_,_,inc,out,_⟩ := row
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,x,y,inc,out,total,
      List.map_append,List.sum_append,and_self]

theorem parcels {bits : Nat} {ds : List Delta} {start finish : List Parcel}
    (ok : ∀ d ∈ ds, QueueValue.test bits d = true)
    (matched : (start ++ ds.flatMap Delta.sent).Perm (finish ++ ds.flatMap Delta.finals)) :
    moves (ds.map Delta.entry) (total start) (total finish) := by
  obtain ⟨x,y⟩ := exports ok
  rw [moves,x,y]
  simpa only [total,List.map_append,List.sum_append] using QueueValue.amount matched

theorem chain {bits : Nat} {a b : Point} {xs : List Entry}
    (ok : ValueFlow.run bits a xs = some b) :
    value a + (xs.map Entry.incoming).sum + (xs.map created).sum + (xs.map imported).sum =
      value b + (xs.map Entry.outgoing).sum := by
  have h := (flow ((ValueFlow.allRows ..).mp ok).2).2
  have eq : (xs.map inflow).sum =
      (xs.map Entry.incoming).sum + (xs.map created).sum + (xs.map imported).sum := by
    clear h ok
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,inflow,created,imported] at *
      omega
  omega

variable {s t a b : Point} {ms : List Main} {ss rest : List Entry} {bits : Nat}

-- Opening shard fees cancel against the same amount in the closing pool.
-- The master is charged only for the covered prefix.
theorem balance {start finish : Nat}
    (master : ValueFlow.run bits s (ms.map Prod.fst) = some t)
    (shard : ValueFlow.run bits a ss = some b)
    (paid : batches ms ss = some rest)
    (transit : moves (ms.map Prod.fst ++ ss) start finish) :
    value t + b.accounts + finish + gross rest =
      value s + a.accounts + start + ((ms.map Prod.fst).map created).sum +
        (ss.map created).sum + (ss.map imported).sum + (ss.map recovered).sum := by
  have m := chain master
  have w := chain shard
  have h := outstanding shard paid
  simp only [moves,List.map_append,List.sum_append] at transit
  unfold value at *
  omega

theorem complete {ds : List Delta} {start finish : List Parcel}
    (master : ValueFlow.run bits s (ms.map Prod.fst) = some t)
    (shard : ValueFlow.run bits a ss = some b)
    (paid : batches ms ss = some rest)
    (rows : ds.map Delta.entry = ms.map Prod.fst ++ ss)
    (ok : ∀ d ∈ ds, QueueValue.test bits d = true)
    (matched : (start ++ ds.flatMap Delta.sent).Perm (finish ++ ds.flatMap Delta.finals)) :
    value t + b.accounts + principal finish + fees finish + gross rest =
      value s + a.accounts + principal start + fees start +
      ((ms.map Prod.fst).map created).sum + (ss.map created).sum +
      (ss.map imported).sum + (ss.map recovered).sum := by
  have x := parcels ok matched
  rw [rows] at x
  have h := balance master shard paid x
  rw [QueueValue.split,QueueValue.split] at h
  omega

theorem omitIff {start finish : Nat}
    (master : ValueFlow.run bits s (ms.map Prod.fst) = some t)
    (shard : ValueFlow.run bits a ss = some b)
    (paid : batches ms ss = some rest)
    (transit : moves (ms.map Prod.fst ++ ss) start finish) :
    value t + b.accounts + finish =
      value s + a.accounts + start + ((ms.map Prod.fst).map created).sum +
      (ss.map created).sum + (ss.map imported).sum + (ss.map recovered).sum ↔
      gross rest = 0 := by
  have h := balance master shard paid transit
  omega

private def parcel : Parcel := ⟨"m","env",8,2,1⟩
private def point : Point := ⟨0,"b","s",10,0⟩
private def send : Entry := ⟨point,⟨1,"c","t",0,3⟩,0,10,⟨[],0,3,3,0,0,3,0⟩,[],["m"]⟩

#guard decide (ValueFlow.run 120 point [send] = some send.next)
#guard decide (batches [] [send] = some [send])
#guard gross [send] == 3
#guard total [parcel] == send.outgoing
#guard principal [parcel] != send.outgoing

#print axioms compose
#print axioms exports
#print axioms parcels
#print axioms chain
#print axioms balance
#print axioms complete
#print axioms omitIff
end PairedHistory.Readback.Inclusion.TransitBalance
