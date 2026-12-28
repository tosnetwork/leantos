import DeliveryWindow

namespace PairedHistory.Readback.Inclusion.WindowLedger
open FeePool DeliveryWindow DeliveryOrder
open QueueValue (State Parcel Delta total)

variable {bits : Nat} {ms : List Main} {ss pending rest : List Entry}

-- Only the new shard rows advance the state. Older unimported rows
-- contribute to the batch, but their fees must never be charged twice.
theorem carry {a b : Point}
    (shard : ValueFlow.run bits a ss = some b)
    (paid : batches ms (pending ++ ss) = some rest) :
    gross pending + b.fees + (ss.map recovered).sum =
      gross rest + a.fees + ((ms.map Prod.fst).map imported).sum := by
  obtain ⟨front,eq,amount⟩ := paidPrefix paid
  have flow := replay shard
  have h := congrArg gross eq
  rw [grossAppend,grossAppend,amount] at h
  unfold gross at *
  omega

theorem balance {s t a b : Point} {start finish : Nat}
    (master : ValueFlow.run bits s (ms.map Prod.fst) = some t)
    (shard : ValueFlow.run bits a ss = some b)
    (paid : batches ms (pending ++ ss) = some rest)
    (moved : TransitBalance.moves (ms.map Prod.fst ++ ss) start finish) :
    value t + b.accounts + finish + gross rest =
      value s + a.accounts + start + gross pending +
        ((ms.map Prod.fst).map created).sum + (ss.map created).sum +
        (ss.map imported).sum + (ss.map recovered).sum := by
  have m := TransitBalance.chain master
  have w := TransitBalance.chain shard
  have h := carry shard paid
  simp only [TransitBalance.moves,List.map_append,List.sum_append] at moved
  unfold value at *
  omega

def active (history : List Delta) (queue : List Parcel) :=
  total (live queue (history.flatMap Delta.finals))

theorem interval {s t a b : State} {xs ys zs leftRows rightRows : List Delta}
    (order : everyCut (xs ++ ys ++ zs) = true)
    (start : physical xs (s.2 ++ a.2)) (finish : physical (xs ++ ys) (t.2 ++ b.2))
    (grouped : ys.Perm (leftRows ++ rightRows))
    (checked : ∀ d ∈ leftRows ++ rightRows, QueueValue.test bits d = true)
    (left : QueueValue.linked s leftRows t) (right : QueueValue.linked a rightRows b)
    (rows : (leftRows ++ rightRows).map Delta.entry = ms.map Prod.fst ++ ss)
    (master : ValueFlow.run bits s.1 (ms.map Prod.fst) = some t.1)
    (shard : ValueFlow.run bits a.1 ss = some b.1)
    (paid : batches ms (pending ++ ss) = some rest) :
    value t.1 + b.1.accounts + active (xs ++ ys) (t.2 ++ b.2) + gross rest =
      value s.1 + a.1.accounts + active xs (s.2 ++ a.2) + gross pending +
        ((ms.map Prod.fst).map created).sum + (ss.map created).sum +
        (ss.map imported).sum + (ss.map recovered).sum := by
  have moved := TransitBalance.parcels checked (transit order start finish grouped checked left right)
  rw [rows] at moved
  exact balance master shard paid moved

#print axioms carry
#print axioms balance
#print axioms interval
end PairedHistory.Readback.Inclusion.WindowLedger
