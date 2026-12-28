import WindowLedger

namespace PairedHistory.Readback.Inclusion.ImportCut
open FeePool

-- Keep the suffix that has not yet been named by a master tip.
def scan (old : Tip) : List Main → List Entry → Option (List Entry)
  | [], ss => some ss
  | (m,d)::ms, ss =>
    let covered := fun e : Entry => decide (e.next.height ≤ d.1)
    let now := ss.takeWhile covered
    let later := ss.dropWhile covered
    if (now.getLast?.map (fun e => tip e.next)).getD old = d ∧ old.1 ≤ d.1 ∧
        (∀ e ∈ later, d.1 < e.next.height) ∧ imported m = gross now then
      scan d ms later
    else none

variable {old : Tip} {ms ns : List Main} {ss pending rest : List Entry}

theorem paid (ok : scan old ms ss = some pending) :
    batches ms ss = some pending := by
  induction ms generalizing old ss with
  | nil => exact ok
  | cons x ms ih =>
    obtain ⟨m,d⟩ := x
    rw [scan] at ok
    dsimp only at ok
    split at ok
    · rename_i h
      rw [batches]
      dsimp only
      rw [ite_eq_left h.2.2.2]
      exact ih ok
    contradiction

private theorem later (xs ys : List Entry) (n : Nat)
    (high : ∀ e ∈ ys, n < e.next.height) :
    let p := fun e : Entry => decide (e.next.height ≤ n)
    (xs ++ ys).takeWhile p = xs.takeWhile p ∧
    (xs ++ ys).dropWhile p = xs.dropWhile p ++ ys := by
  induction xs with
  | nil =>
    cases ys with
    | nil => simp
    | cons y ys => simp [List.takeWhile,List.dropWhile, Nat.not_le.mpr (high y (by simp))]
  | cons x xs ih =>
    by_cases h : x.next.height ≤ n <;>
      simp [List.takeWhile,List.dropWhile,h,ih.1,ih.2]

theorem extend (ok : scan old ms ss = some pending) (fresh : List Entry)
    (high : ∀ m ∈ ms, ∀ e ∈ fresh, m.2.1 < e.next.height) :
    batches ms (ss ++ fresh) = some (pending ++ fresh) := by
  induction ms generalizing old ss with
  | nil => simp [scan] at ok; subst ss; rfl
  | cons x ms ih =>
    obtain ⟨m,d⟩ := x
    rw [scan] at ok
    dsimp only at ok
    split at ok
    · rename_i h
      obtain ⟨a,b⟩ := later ss fresh d.1 (high (m,d) (by simp))
      rw [batches]
      dsimp only
      rw [a,b,ite_eq_left h.2.2.2]
      exact ih ok (fun x hx => high x (List.mem_cons_of_mem _ hx))
    contradiction

theorem interval {fresh : List Entry}
    (opening : scan old ms ss = some pending)
    (closing : scan old (ms ++ ns) (ss ++ fresh) = some rest)
    (high : ∀ m ∈ ms, ∀ e ∈ fresh, m.2.1 < e.next.height) :
    batches ns (pending ++ fresh) = some rest := by
  have h := paid closing
  rw [FeePool.resume,extend opening fresh high] at h
  exact h

#print axioms paid
theorem closed (ok : scan old ms ss = some []) :
    ∃ bs, gather old ms ss = some bs := by
  induction ms generalizing old ss with
  | nil => simp [scan] at ok; subst ss; exact ⟨[],rfl⟩
  | cons x ms ih =>
    obtain ⟨m,d⟩ := x
    rw [scan] at ok
    dsimp only at ok
    split at ok
    · rename_i h
      obtain ⟨bs,eq⟩ := ih ok
      rw [gather]
      dsimp only
      rw [ite_eq_left ⟨h.1,h.2.1,List.all_eq_true.mpr (fun e he => decide_eq_true (h.2.2.1 e he))⟩,eq]
      exact ⟨_,rfl⟩
    contradiction

private def p : Point := ⟨0,"a","s",0,0⟩
private def row : Entry := ⟨p,⟨1,"b","t",0,0⟩,0,0,⟨[],0,0,0,0,0,0,0⟩,[],[]⟩
#guard scan (tip p) [(row,tip p)] [row] == some [row]
#guard scan (tip p) [(row,tip row.next)] [row] == some []
#guard (scan (tip p) [(row,1,"other")] [row]).isNone
#guard (scan (tip p) [(row,1,"b")] []).isNone
#guard (scan (tip p) [(row,0,"other")] [row]).isNone

#print axioms closed
#print axioms extend
#print axioms interval
end PairedHistory.Readback.Inclusion.ImportCut
