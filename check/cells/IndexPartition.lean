import Prefixes

namespace Cells.Prefixes.IndexPartition
open Layered (Item wire entries)

-- The width of each slice is supplied independently of the index.
-- A zero width is allowed at this arithmetic layer only.
def ranges (cache : Bool) (refs : List Nat) (limit : Nat) :
    Nat → Nat → List Nat → List Nat → Prop
  | _, p, [], [] => p = limit
  | i, p, e::es, w::ws =>
    p ≤ stop cache e ∧ stop cache e ≤ limit ∧ stop cache e - p = w ∧
    marker cache refs i e ∧ ranges cache refs limit (i+1) (stop cache e) es ws
  | _, _, _, _ => False

def table (cache : Bool) (refs : List Nat) : Nat → Nat → List Nat → List Nat
  | _, _, [] => []
  | i, p, w::ws =>
    (if cache then 2*(p+w) + (decide (refs.count i > 1)).toNat else p+w) ::
      table cache refs (i+1) (p+w) ws

theorem partition (cache : Bool) (refs : List Nat) (limit i p : Nat) (es ws : List Nat) :
    ranges cache refs limit i p es ws ↔
    p + ws.sum = limit ∧ es = table cache refs i p ws := by
  induction ws generalizing i p es with
  | nil => cases es <;> simp [ranges,table]
  | cons w ws ih =>
    cases es with
    | nil => simp [ranges,table]
    | cons e es =>
      simp only [ranges,table,List.sum_cons,List.cons.injEq,← decodeEntry,ih]
      constructor
      · rintro ⟨lo,_,size,tag,tail,rest⟩
        have eq : stop cache e = p+w := by omega
        exact ⟨by omega,⟨eq,tag⟩,by rwa [← eq]⟩
      · rintro ⟨len,⟨eq,tag⟩,rest⟩
        exact ⟨by omega,by omega,by omega,tag,by omega,by rwa [eq]⟩

variable {cache : Bool} {refs es xs ys bs : List Nat} {limit i p w : Nat}

theorem unique (a : ranges cache refs limit i p es xs)
    (b : ranges cache refs limit i p es ys) : xs = ys := by
  induction es generalizing i p xs ys with
  | nil => cases xs <;> cases ys <;> simp_all [ranges]
  | cons e es ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨_,_,hx,_,ax⟩ := a
        obtain ⟨_,_,hy,_,by'⟩ := b
        rw [← hx, ← hy, ih ax by']

-- Recover the boundaries at any cut without resetting the global reference
-- counts or renumbering cells in the suffix.
theorem splitAt (a : ranges cache refs limit i p es (xs ++ ys)) :
    ranges cache refs (p + xs.sum) i p (es.take xs.length) xs ∧
    ranges cache refs limit (i + xs.length) (p + xs.sum) (es.drop xs.length) ys := by
  induction xs generalizing p i es with
  | nil => simp [ranges]; exact a
  | cons x xs ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨lo,_,size,tag,rest⟩ := a
      obtain ⟨first,last⟩ := ih rest
      have eq : p + (x + xs.sum) = stop cache e + xs.sum := by omega
      simp only [List.length_cons,List.sum_cons,List.take_succ_cons,List.drop_succ_cons,eq]
      exact ⟨⟨lo,by omega,size,tag,first⟩,by rw [show i + (xs.length+1) = i+1+xs.length by omega];exact last⟩

def widths (w : Nat) (items : List Item) := items.map (fun x => (wire w x).length)

theorem encoding (items : List Item) :
    table cache refs i p (widths w items) = entries cache w refs i p items ∧
    (widths w items).sum = (items.flatMap (wire w)).length := by
  induction items generalizing i p with
  | nil => simp [table,entries,widths]
  | cons a items ih =>
    obtain ⟨eq,len⟩ := ih (i:=i+1) (p:=p+(wire w a).length)
    simp only [widths] at *
    simp only [List.map_cons,table,entries,List.sum_cons,List.flatMap_cons,List.length_append,eq,len,and_self]

theorem readers (data : Inverse.Bytes bs) (items : List Item) :
    (bounded cache w refs i p limit es bs items ∨ streaming cache w refs i p limit es bs items) ↔
    (∀ a ∈ items, Layered.valid w a) ∧
      ranges cache refs limit i p es (widths w items) ∧
      ∃ tail, bs = items.flatMap (wire w) ++ tail := by
  rw [randomAccess data, sequential data, or_self, partition,
    (encoding (cache:=cache) (refs:=refs) (i:=i) (p:=p) (w:=w) items).1,
    (encoding (cache:=cache) (refs:=refs) (i:=i) (p:=p) (w:=w) items).2]
  unfold written
  grind

-- A nonzero start and cell number exercise both the offset and the cache bit.
#guard table true [4,4,5] 4 5 [2,3] == [15,20]
#guard table false [4,4,5] 4 5 [2,3] == [7,10]
#guard table true [4,4,5] 5 7 [3] == [20]

#print axioms partition
#print axioms unique
#print axioms splitAt
#print axioms encoding
#print axioms readers
end Cells.Prefixes.IndexPartition
