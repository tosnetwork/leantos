import DeliveryOrder
namespace PairedHistory.Readback.Inclusion.DeliveryWindow
open QueueValue (Parcel Delta)
open DeliveryOrder

def physical (xs : List Delta) (q : List Parcel) :=
  (xs.flatMap Delta.sent).Perm (q ++ xs.flatMap Delta.removed)

def waiting (xs : List Delta) (q : List Parcel) :=
  stale q (xs.flatMap Delta.finals)

theorem window (xs ys zs : List Delta) (q r : List Parcel)
    (order : everyCut (xs ++ ys ++ zs) = true)
    (start : physical xs q) (finish : physical (xs ++ ys) r) :
    QueueCleanup.cleanup (waiting xs q) (waiting (xs ++ ys) r) ys := by
  have a := cuts xs (ys ++ zs) (by simpa only [List.append_assoc] using order)
  have b := cuts (xs ++ ys) zs order
  have first : QueueCleanup.cleanup [] (waiting xs q) xs := by
    rw [QueueCleanup.cleanup,List.nil_append]
    exact classify a start
  apply (QueueCleanup.resume first).mpr
  rw [QueueCleanup.cleanup,List.nil_append]
  exact classify b finish

theorem regroup {xs ys : List Delta} {old new : List Parcel}
    (h : xs.Perm ys) (ok : QueueCleanup.cleanup old new xs) :
    QueueCleanup.cleanup old new ys := by
  exact ((h.flatMap_right Delta.finals).append_left old).symm.trans
    (ok.trans ((h.flatMap_right Delta.removed).append_left new))

#print axioms window
-- Use chronological prefixes for the audit and group the window by chain
-- only when applying the individual queue transitions.
theorem transit {bits : Nat} {s t a b : QueueValue.State}
    {xs ys zs ms ss : List Delta}
    (order : everyCut (xs ++ ys ++ zs) = true)
    (start : physical xs (s.2 ++ a.2)) (finish : physical (xs ++ ys) (t.2 ++ b.2))
    (grouped : ys.Perm (ms ++ ss))
    (checked : ∀ d ∈ ms ++ ss, QueueValue.test bits d = true)
    (left : QueueValue.linked s ms t) (right : QueueValue.linked a ss b) :
    (live (s.2 ++ a.2) (xs.flatMap Delta.finals) ++ (ms ++ ss).flatMap Delta.sent).Perm
      (live (t.2 ++ b.2) ((xs ++ ys).flatMap Delta.finals) ++
        (ms ++ ss).flatMap Delta.finals) := by
  have h := regroup grouped (window xs ys zs _ _ order start finish)
  exact (QueueCleanup.matching checked left right (partition _ _) (partition _ _)).mp h

#print axioms transit
#print axioms regroup
end PairedHistory.Readback.Inclusion.DeliveryWindow
