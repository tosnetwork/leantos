import ShuffleStream

namespace Machine.ShuffleBudget
open ShuffleProgram ShuffleBits

-- The first semantic stop, with the charge for the exception or implicit return.
def finish : List Event → Nat → (Nat → Nat) → Nat → Nat → Report Nat
  | [], n, get, c, k => ⟨0,c+5,k+1,(List.range n).map get⟩
  | e::es, n, get, c, k =>
    match e.action with
    | none => ⟨6,c+e.fee+50,k+2,[]⟩
    | some s =>
      if n < need s then ⟨2,c+e.fee+50,k+2,[]⟩
      else finish es (width s n) (fun i => get (slot s i)) (c+e.fee) (k+1)

theorem bounds (es : List Event) (n c k : Nat) (get : Nat → Nat) :
    c+5 ≤ (finish es n get c k).gas ∧
    (finish es n get c k).gas ≤ c+charge es+50 ∧
    (finish es n get c k).code ≠ 14 := by
  induction es generalizing n c k get with
  | nil => simp [finish,charge]
  | cons e es ih =>
    have add : charge (e::es) = e.fee + charge es := by simp [charge]
    rw [add,finish]
    cases e.action with
    | none => simp; omega
    | some s =>
      simp only
      split
      · simp; omega
      · have h := ih (width s n) (c+e.fee) (k+1) (fun i => get (slot s i))
        exact ⟨by omega, by omega,h.2.2⟩

def matchesBudget (g : Nat) (target actual : Report Nat) : Prop :=
  if g < target.gas then actual.code = 14 ∧ g < actual.gas ∧ actual.gas ≤ target.gas ∧ actual.stack = []
  else actual = target

theorem budget (es : List Event) (g n c k : Nat) (get : Nat → Nat) :
    matchesBudget g (finish es n get c k) (execute g es n get c k) := by
  induction es generalizing n c k get with
  | nil => simp only [execute,run,finish,matchesBudget]; split <;> simp_all
  | cons e es ih =>
    by_cases pay : g < c + e.fee

    · have more : c + e.fee ≤ (finish (e::es) n get c k).gas := by
        rw [finish]
        cases e.action with
        | none => simp
        | some s =>
          simp only
          split
          · simp
          · exact Nat.le_trans (Nat.le_add_right _ _) (bounds _ _ _ _ _).1
      simp [execute,pay,matchesBudget,Nat.lt_of_lt_of_le pay more,more]
    · rw [execute,ite_eq_right pay,finish]
      cases e.action with
      | none => simp only [matchesBudget,fault]; split <;> simp_all
      | some s =>
        simp only
        split
        · simp only [matchesBudget,fault]; split <;> simp_all
        · exact ih _ _ _ _

theorem threshold (es : List Event) (g n c k : Nat) (get : Nat → Nat) :
    (execute g es n get c k).code = 14 ↔ g < (finish es n get c k).gas := by
  have h := budget es g n c k get
  unfold matchesBudget at h
  split at h
  · exact iff_of_true h.1 (by assumption)
  · rw [h]
    exact iff_of_false (bounds es n c k get).2.2 (by assumption)

theorem stable (es : List Event) (g n c k : Nat) (get : Nat → Nat)
    (enough : (finish es n get c k).gas ≤ g) :
    execute g es n get c k = finish es n get c k := by
  have h := budget es g n c k get
  simpa [matchesBudget, Nat.not_lt.mpr enough] using h

theorem firstBudget (es : List Event) (n c k : Nat) (get : Nat → Nat) :
    let r := finish es n get c k
    execute r.gas es n get c k = r ∧
    (execute (r.gas-1) es n get c k).code = 14 ∧
    (execute (r.gas-1) es n get c k).gas = r.gas := by
  have h := budget es ((finish es n get c k).gas-1) n c k get
  have b := (bounds es n c k get).1
  unfold matchesBudget at h
  split at h
  · exact ⟨stable _ _ _ _ _ _ (Nat.le_refl _), h.1, by omega⟩
  · omega

theorem decoded (bs : List Bool) (es : List Event) (g n c k : Nat) (get : Nat → Nat)
    (ok : decodeBits bs = some es) :
    ∃ r, ShuffleStream.live g bs n get c k = some r ∧
      (r.code = 14 ↔ g < (finish es n get c k).gas) ∧
      ((finish es n get c k).gas ≤ g → r = finish es n get c k) := by
  exact ⟨_,ShuffleStream.agreement (bs.length+1) g n c k get bs es ok,
    threshold es g n c k get,stable es g n c k get⟩

private def sample (bytes : List Nat) (bits n g c k : Nat) := do
  let bs := (bytes.flatMap octet).take bits
  let es ← decodeBits bs
  let r ← ShuffleStream.live g bs n id c k
  return ((finish es n id c k).gas,r.code,r.gas,r.steps,r.stack)

-- Empty return with nonzero starting counters.
#guard sample [] 0 1 11 7 3 = some (12,14,12,5,[])
#guard sample [] 0 1 12 7 3 = some (12,0,12,4,[0])
-- A short copy and a wide exchange. An unpaid first body stops below the threshold.
#guard sample [0x20,0x11,2] 24 2 17 0 0 = some (49,14,18,2,[])
#guard sample [0x20,0x11,2] 24 2 48 0 0 = some (49,14,49,4,[])
#guard sample [0x20,0x11,2] 24 2 49 0 0 = some (49,0,49,3,[1,0,0])
-- The first underflow wins over the later incomplete instruction.
#guard sample [1,0x11] 16 0 67 0 0 = some (68,14,68,3,[])
#guard sample [1,0x11] 16 0 68 0 0 = some (68,2,68,2,[])
-- With operands the truncated wide instruction is reached instead.
#guard sample [1,0x11] 16 2 93 0 0 = some (94,14,94,4,[])
#guard sample [1,0x11] 16 2 94 0 0 = some (94,6,94,3,[])
#guard sample [1,0x11] 16 2 120 0 0 = some (94,6,94,3,[])
-- A failed whole-stream decode gives no threshold through this interface.
#guard sample [1,0x40] 16 0 68 0 0 = none

end Machine.ShuffleBudget
#print axioms Machine.ShuffleBudget.bounds
#print axioms Machine.ShuffleBudget.budget
#print axioms Machine.ShuffleBudget.threshold
#print axioms Machine.ShuffleBudget.stable
#print axioms Machine.ShuffleBudget.firstBudget
#print axioms Machine.ShuffleBudget.decoded
