import Preflight

namespace Cells.SharedGraph.Multiple.IndexedBody
open Layered (Item entries)
open Descriptor (body)
open VectorCount (seed Bounds fitsCounts)
open Prefixes (stop)
open Window (ends)

-- Read low bits against the counters returned by the very same body scan.
def marks (cache : Bool) (counts : List UInt32) : Nat → List Nat → Bool
  | _, [] => true
  | i, e::es =>
    (!cache || e%2 == (decide ((counts[i]?.getD 0).toNat > 1)).toNat) &&
      marks cache counts (i+1) es

def checkRows (cache : Bool) (w n : Nat) (rs tab bs : List Nat) := do
  let r ← Preflight.loadBody w n true (tab.map (stop cache)) rs bs
  if marks cache r.2 0 tab then some r else none

def read (cache : Bool) (w z n : Nat) (rs raw : List Nat) := do
  let (tab,bs) ← Wide.takeMany z n raw
  checkRows cache w n rs tab bs

variable {w z i pos : Nat} {cache : Bool} {cs : List Item} {rs refs tab raw : List Nat}

theorem markers {counts : List UInt32}
    (same : ∀ j, (counts[j]?.getD 0).toNat = refs.count j) :
    (tab.map (stop cache) = ends pos (Descriptor.sizes w cs) ∧ marks cache counts i tab = true) ↔
      tab = entries cache w refs i pos cs := by
  induction cs generalizing tab i pos with
  | nil => cases tab <;> simp [entries,ends,Descriptor.sizes,marks]
  | cons a xs ih =>
    cases tab with
    | nil => simp [entries,ends,Descriptor.sizes]
    | cons e es =>
      simp only [entries,List.cons.injEq,←Prefixes.decodeEntry,List.map_cons,Descriptor.sizes,
        ends,marks,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,same]
      rw [←ih]
      cases cache <;> simp [Prefixes.marker,Descriptor.sizes,and_assoc,and_left_comm,and_comm]

theorem table (limit : rs.length < 2^32) (small : w ≤ 4)
    (ok : ∀ c ∈ cs, Layered.valid w c) :
    (∃ r, checkRows cache w cs.length rs tab (body w cs) = some r) ↔
      tab = entries cache w (rs ++ edgeList cs) 0 0 cs ∧ Bounds rs cs ∧ fitsCounts rs cs := by
  have h := Preflight.accepted (cs:=cs) limit small ok true (tab.map (stop cache))
  simp only [ite_true] at h
  by_cases valid : Bounds rs cs ∧ fitsCounts rs cs
  · obtain ⟨t,_,init,_,count,_⟩ := VectorCount.released valid.1 valid.2
    have same : ∀ j, (t.val.toList[j]?.getD 0).toNat = (rs ++ edgeList cs).count j := by
      intro j
      rw [Array.getElem?_toList]
      exact count j
    rw [←markers (counts:=t.val.toList) same]
    simp only [checkRows,Preflight.exact small ok,ite_true,init]
    cases bits : marks cache t.val.toList 0 tab <;> split <;> simp_all
  · have no : Preflight.loadBody w cs.length true (tab.map (stop cache)) rs (body w cs) = none := by
      cases p : Preflight.loadBody w cs.length true (tab.map (stop cache)) rs (body w cs) with
      | none => rfl
      | some r => exact False.elim (valid (h.mp ⟨r,p⟩).2)
    simp [checkRows,no,valid]

theorem accepted (limit : rs.length < 2^32) (small : w ≤ 4)
    (ok : ∀ c ∈ cs, Layered.valid w c) (bytes : Inverse.Bytes raw)
    (data : raw.drop (cs.length*z) = body w cs) :
    (∃ r, read cache w z cs.length rs raw = some r) ↔
      raw = Layered.tableBytes cache w z rs cs ++ body w cs ∧
      (∀ e ∈ entries cache w (rs ++ edgeList cs) 0 0 cs, e < 256^z) ∧
      Bounds rs cs ∧ fitsCounts rs cs := by
  constructor
  · rintro ⟨r,h⟩
    unfold read at h
    obtain ⟨⟨es,bs⟩,q,s⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨len,fit,eq,_⟩ := Inverse.listRead bytes q
    have size : (Wide.many z es).length = cs.length*z := by rw [Frames.manyLength,len]
    rw [eq,←size,List.drop_left] at data
    subst bs
    obtain ⟨rfl,bounds⟩ := (table (cache:=cache) (tab:=es) limit small ok).mp ⟨r,s⟩
    exact ⟨eq,fit,bounds⟩
  · rintro ⟨rfl,fit,bounds⟩
    have q := Wide.sequence z _ (body w cs) fit
    rw [Prefixes.countEntries] at q
    change Wide.takeMany z cs.length (Layered.tableBytes cache w z rs cs ++ body w cs) = _ at q
    unfold read
    rw [q]
    exact (table limit small ok).mpr ⟨rfl,bounds⟩

theorem reported {result : List Nat × List UInt32}
    (limit : rs.length < 2^32) (small : w ≤ 4)
    (ok : ∀ c ∈ cs, Layered.valid w c) (bytes : Inverse.Bytes raw)
    (data : raw.drop (cs.length*z) = body w cs)
    (yes : read cache w z cs.length rs raw = some result) :
    result.1 = ends 0 (Descriptor.sizes w cs) ∧ result.2.length = cs.length ∧
    ∀ j, (result.2[j]?.getD 0).toNat = (rs ++ edgeList cs).count j := by
  obtain ⟨rfl,fit,g,room⟩ := (accepted (cache:=cache) limit small ok bytes data).mp ⟨result,yes⟩
  obtain ⟨t,_,init,_,count,_⟩ := VectorCount.released g room
  have q := Wide.sequence z _ (body w cs) fit
  rw [Prefixes.countEntries] at q
  change Wide.takeMany z cs.length (Layered.tableBytes cache w z rs cs ++ body w cs) = _ at q
  unfold read at yes
  rw [q] at yes
  simp only [Option.bind_eq_bind,Option.bind_some,checkRows,Preflight.exact small ok,
    ite_true,init] at yes
  split at yes
  · simp at yes
    obtain ⟨_,rfl⟩ := yes
    refine ⟨rfl,by simpa using t.property,?_⟩
    intro j
    simp only [Array.getElem?_toList]
    exact count j
  contradiction

theorem short (small : w ≤ 4) (ok : ∀ c ∈ cs, Layered.valid w c)
    (bytes : Inverse.Bytes raw) (data : raw.drop (cs.length*z) = body w cs)
    (n : Nat) (lt : n < raw.length) :
    read cache w z cs.length rs (raw.take n) = none := by
  have v : Inverse.Bytes (raw.take n) := fun b m => bytes b (List.mem_of_mem_take m)
  unfold read
  cases q : Wide.takeMany z cs.length (raw.take n) with
  | none => rfl
  | some p =>
    obtain ⟨es,bs⟩ := p
    obtain ⟨len,_,eq,_⟩ := Inverse.listRead v q
    have size : (Wide.many z es).length = cs.length*z := by rw [Frames.manyLength,len]
    have el := congrArg List.length eq
    rw [List.length_take_of_le (Nat.le_of_lt lt),List.length_append,size] at el
    have shorter : n-cs.length*z < (body w cs).length := by
      rw [←data,List.length_drop]
      omega
    have h := congrArg (List.drop (cs.length*z)) eq
    rw [List.drop_take,data,←size,List.drop_left,size] at h
    rw [←h]
    simp [checkRows,Preflight.short small ok _ _ _ shorter]

#guard read true 1 1 2 [0,0] [9,13,2,0,1,1,0,0] = some ([4,6],[2,2])
#guard read true 1 1 2 [0] [8,13,2,0,1,1,0,0] = some ([4,6],[1,2])
#guard read true 1 2 2 [0] [0,8,0,13,2,0,1,1,0,0] = some ([4,6],[1,2])
#guard read false 1 1 2 [0] [4,6,2,0,1,1,0,0] = some ([4,6],[1,2])
#guard read true 1 1 2 [0] [9,13,2,0,1,1,0,0] = none
#guard read true 1 1 2 [0] [8,12,2,0,1,1,0,0] = none
#guard read true 1 1 2 [0] [6,13,2,0,1,1,0,0] = none
#guard read true 1 1 2 [0] [8,13,2,0,1,1,0] = none
#guard read true 1 1 2 [0] [8] = none
end Cells.SharedGraph.Multiple.IndexedBody
#print axioms Cells.SharedGraph.Multiple.IndexedBody.markers
#print axioms Cells.SharedGraph.Multiple.IndexedBody.table
#print axioms Cells.SharedGraph.Multiple.IndexedBody.accepted
#print axioms Cells.SharedGraph.Multiple.IndexedBody.reported
#print axioms Cells.SharedGraph.Multiple.IndexedBody.short
