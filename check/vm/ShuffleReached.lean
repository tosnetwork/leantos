import ShuffleBudget

namespace Machine.ShuffleReached
open ShuffleProgram ShuffleBits ShuffleStream ShuffleBudget

-- Only an instruction reached before the first semantic fault needs a model.
def trace (bs : List Bool) (n : Nat) : Option (List Event) :=
  if _nz : bs = [] then some []
  else match _h : fetch bs with
    | none => none
    | some (e,rest) =>
      match e.action with
      | none => some [e]
      | some s =>
        if n < need s then some [e]
        else (trace rest (width s n)).map (e :: ·)
termination_by bs.length
decreasing_by exact shorter _nz _h

def agrees (es : Option (List Event)) (g n c k : Nat) (get : Nat → Nat)
    (result : Option (Report Nat)) : Prop :=
  match es with
  | none => ∀ r, result = some r → r.code = 14
  | some xs => result = some (execute g xs n get c k)

theorem interpret (bs : List Bool) (g n c k : Nat) (get : Nat → Nat) :
    agrees (trace bs n) g n c k get (live g bs n get c k) := by
  by_cases h : bs = []
  · subst bs;rw [trace,live];rfl
  rw [trace,dite_eq_right h]
  cases hx : fetch bs with
  | none =>
    have miss : live g bs n get c k = none := by
      rw [live,dite_eq_right h];split <;> simp_all
    simp [agrees,miss]
  | some p =>
    obtain ⟨e,rest⟩ := p
    rw [fetched _ _ _ _ _ _ _ _ h hx]
    simp only
    cases a : e.action with
    | none => simp [agrees,execute,a]; split <;> rfl
    | some s =>
      simp only
      by_cases bad : n < need s
      · simp [bad,agrees,execute,a]; split <;> rfl
      have ih := interpret rest g (width s n) (c+e.fee) (k+1) (fun i => get (slot s i))
      cases t : trace rest (width s n) with
      | none =>
        rw [t] at ih
        by_cases pay : g < c+e.fee
        · simp [bad,pay,agrees]
        · simpa [bad,pay,agrees] using ih
      | some xs =>
        rw [t] at ih
        simp only [agrees] at ih
        simp [bad,agrees,execute,a,ih]; split <;> rfl
termination_by bs.length
decreasing_by exact shorter h hx

theorem replay (bs : List Bool) (es : List Event) (g n c k : Nat) (get : Nat → Nat)
    (ok : trace bs n = some es) :
    live g bs n get c k = some (execute g es n get c k) := by
  simpa [ok,agrees] using interpret bs g n c k get

theorem attained (bs : List Bool) (g n c k : Nat) (get : Nat → Nat) (r : Report Nat)
    (seen : live g bs n get c k = some r) (paid : r.code ≠ 14) :
    ∃ es, trace bs n = some es ∧ ShuffleBudget.finish es n get c k = r ∧ r.gas ≤ g := by
  cases ok : trace bs n with
  | none =>
    have h := interpret bs g n c k get
    rw [ok] at h
    exact False.elim (paid (h r seen))
  | some es =>
    have eq := Option.some.inj ((replay bs es g n c k get ok).symm.trans seen)
    have bound : (ShuffleBudget.finish es n get c k).gas ≤ g :=
      Nat.le_of_not_lt (fun lt => paid (eq ▸ (threshold es g n c k get).mpr lt))
    have h := (stable es g n c k get bound).symm.trans eq
    exact ⟨es,rfl,h,h ▸ bound⟩

-- A single non-exhausted observation fixes the cutoff for all later tests,
-- even if the remainder cannot be scanned.
theorem repriced (bs : List Bool) (g n c k : Nat) (get : Nat → Nat) (r : Report Nat)
    (seen : live g bs n get c k = some r) (paid : r.code ≠ 14) (b : Nat) :
    ∃ t, live b bs n get c k = some t ∧
      (t.code = 14 ↔ b < r.gas) ∧ (r.gas ≤ b → t = r) := by
  obtain ⟨es,ok,eq,_⟩ := attained bs g n c k get r seen paid
  rw [← eq]
  exact ⟨_,replay bs es b n c k get ok,threshold es b n c k get,stable es b n c k get⟩

theorem boundary (bs : List Bool) (g n c k : Nat) (get : Nat → Nat) (r : Report Nat)
    (seen : live g bs n get c k = some r) (paid : r.code ≠ 14) :
    live r.gas bs n get c k = some r ∧
    ∃ t, live (r.gas-1) bs n get c k = some t ∧ t.code = 14 ∧ t.gas = r.gas := by
  obtain ⟨es,ok,eq,_⟩ := attained bs g n c k get r seen paid
  rw [← eq,replay bs es _ n c k get ok,replay bs es _ n c k get ok]
  have h := firstBudget es n c k get
  exact ⟨congrArg some h.1,_,rfl,h.2⟩

theorem modeled (bs : List Bool) (n c k : Nat) (get : Nat → Nat) :
    (∃ es, trace bs n = some es) ↔
    ∃ g r, live g bs n get c k = some r ∧ r.code ≠ 14 := by
  constructor
  · rintro ⟨es,ok⟩
    refine ⟨(ShuffleBudget.finish es n get c k).gas,ShuffleBudget.finish es n get c k,?_,(bounds es n c k get).2.2⟩
    rw [replay bs es _ n c k get ok,stable _ _ _ _ _ _ (Nat.le_refl _)]
  · rintro ⟨g,r,seen,paid⟩
    obtain ⟨es,ok,_⟩ := attained bs g n c k get r seen paid
    exact ⟨es,ok⟩

private def probe (bytes : List Nat) (n g : Nat) :=
  let bs := bytes.flatMap octet
  ((decodeBits bs).isSome,(trace bs n).map List.length,
   (live g bs n id 0 0).map (fun r => (r.code,r.gas)))

#guard probe [] 0 5 == (true, some 0, some (0,5))
#guard probe [0x40] 4 10 == (false, none, none)
#guard probe [0x00,0x40] 4 17 == (false, none, some (14,18))
#guard probe [0x00,0x40] 4 18 == (false, none, none)
#guard probe [0x3f,0xff] 4 67 == (false, some 1, some (14,68))
#guard probe [0x3f,0xff] 4 68 == (false, some 1, some (2,68))
#guard probe [0x3f,0xff] 16 68 == (false, none, none)
#guard probe [0x10,0x21,0x40] 16 76 == (false, some 1, some (6,76))
#guard probe [0x00,0x11,0xf0,0x40] 4 94 == (false, some 2, some (2,94))
#guard probe [0x00,0x11,0xf0,0x40] 4 93 == (false, some 2, some (14,94))
#guard probe [0x00,0x11] 4 94 == (true, some 2, some (6,94))
end Machine.ShuffleReached
#print axioms Machine.ShuffleReached.interpret
#print axioms Machine.ShuffleReached.replay
#print axioms Machine.ShuffleReached.attained
#print axioms Machine.ShuffleReached.repriced
#print axioms Machine.ShuffleReached.boundary
#print axioms Machine.ShuffleReached.modeled
