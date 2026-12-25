import Bridge
namespace Acceptance
open Pair Bridge
open Machine.Page (charge)

def actual (a b : List Nat) := 99 + a.sum + b.sum

theorem success (g : Nat) (a b : List Nat) :
    finish g (four g a b) = (0,actual a b,4) ↔ actual a b ≤ g := by
  have price : ((34::a) ++ [26] ++ (34::b) ++ [5]).sum = actual a b := by
    simp only [List.sum_append,List.sum_cons,List.sum_nil,actual]; omega
  rw [classify]
  have h := covered g 0 ((34::a) ++ [26] ++ (34::b) ++ [5])
  rw [price,Nat.zero_add] at h
  by_cases enough : actual a b ≤ g
  · have eq := paid g 0 ((34::a) ++ [26] ++ (34::b) ++ [5]) (by omega)
    rw [price,Nat.zero_add] at eq
    rw [eq,ite_eq_right (Nat.not_lt.mpr enough)]
    exact iff_of_true rfl enough
  · have low := Nat.lt_of_not_ge (mt h.mp enough)
    rw [ite_eq_left low]
    simp [enough]

theorem costBound (p seen : Plan) (ok : valid p) :
    ∀ c ∈ walk seen p, c ≤ 20000 := by
  induction p generalizing seen with
  | nil => simp [walk]
  | cons x xs ih =>
    intro c hc
    rw [walk,List.mem_cons] at hc
    rcases hc with e | e
    · have h := ok x (by simp)
      rw [e,fee]
      split
      · split <;> omega
      · omega
    · apply ih _ _ _ e
      exact fun y hy => ok y (by simp [hy])

theorem phaseBound (g k : Nat) (s : Meter) (cs : List Nat)
    (ok : ∀ c ∈ cs, c ≤ 20000) (prior : s.1 ≤ g+20000) :
    (phase g k s cs).1 ≤ g+20000 := by
  induction cs generalizing s with
  | nil => exact prior
  | cons c cs ih =>
    change (phase g k (advance g k s c) cs).1 ≤ _
    apply ih _ (fun x h => ok x (by simp [h]))
    have h := ok c (by simp)
    unfold advance;split <;> simp_all <;> omega

theorem bound (g : Nat) (p q : Plan) (vp : valid p) (vq : valid q) :
    (finish g (four g (walk [] p) (walk p q))).2.1 ≤ g+20000 := by
  have first : ∀ c ∈ (34::walk [] p), c ≤ 20000 := by
    intro c hc
    rcases List.mem_cons.mp hc with h|h
    · omega
    exact costBound p [] vp c h
  have second : ∀ c ∈ (34::walk p q), c ≤ 20000 := by
    intro c hc
    rcases List.mem_cons.mp hc with h|h
    · omega
    exact costBound q p vq c h
  have a := phaseBound g 2 (0,0) _ first (by simp)
  have b := phaseBound g 3 _ [26] (by simp) a
  have c := phaseBound g 4 _ _ second b
  have d := phaseBound g 5 _ [5] (by simp) c
  unfold finish
  split <;> exact d

-- This combines the executable stack and fee projections even with duplicates.
-- The stack in the instrumented reply is the planned stack, independent of gas.
theorem general {α : Type} [DecidableEq α] (g : Nat) (p q : Plan)
    (a b outA outB suffix : List α)
    (vp : valid p) (vq : valid q)
    (hx : 1 ≤ outA.length ∧ outA.length ≤ 16)
    (hy : 1 ≤ b.length ∧ b.length ≤ 16) :
    let z := Bridge.run g (p.map token) (q.map token) a b outA outB (a ++ (b ++ suffix))
    let total := actual (walk [] p) (walk p q)
    (z.1 = (0,total,4) ↔ 99 + (charges [] p).sum + (charges [] q).sum ≤ g + 75*z.2.2.1) ∧
    (g ≤ 100000 → z.1.2.1 ≤ 120000) ∧
    z.2.2.2 = some (outB ++ (outA ++ suffix)) := by
  have h := execution g p q [] blank empty vp vq
  dsimp only [Bridge.run] at *
  rw [List.append_nil] at h
  rw [h.1,success,compose _ _ _ _ _ hx hy]
  have discount := h.2.2
  have cap := bound g p q vp vq
  unfold actual
  exact ⟨by omega,by omega,rfl⟩

end Acceptance
