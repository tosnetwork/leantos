import Simplex.Witness
import Simplex.Protocol
import Cert

open Simplex
namespace Finality

variable {H : Type} {Y : Simplex.System H} {S : Y.State}

-- The state contains every signed vote in the finite observation horizon.
-- The views need not have the same order or even the same certificates.
structure View (S : Y.State) (c : Cand H) where
  ids : List Nat
  check : Certificates.passes Y.committee Y.committee.total ids
  signed : ∀ i : Fin Y.committee.n, i.val ∈ ids → S i (.finalize c)

theorem authenticated {a : Cand H} (v : View S a) : System.Cert S (.finalize a) :=
  (Certificates.quorum v.check).mono v.signed

-- A complete history lists parents from the start of this session.
inductive History (Y : Simplex.System H) : Cand H → List (Cand H) → Prop
  | root {c} (hp : Y.parentOf c = none) : History Y c [c]
  | child {c p xs} (hp : Y.parentOf c = some p) (prev : History Y p xs) :
      History Y c (xs ++ [c])

theorem unique {a : Cand H} {xs ys : List (Cand H)}
    (x : History Y a xs) (y : History Y a ys) : xs = ys := by
  induction x generalizing ys with
  | root hp => cases y <;> simp_all
  | child hp _ ih => cases y <;> simp_all; exact ih (by assumption)

theorem historyPrefix {a b : Cand H} {xs ys : List (Cand H)}
    (d : System.Descends Y a b) (x : History Y a xs) (y : History Y b ys) :
    xs <+: ys := by
  induction d generalizing ys with
  | refl => rw [unique x y]; exact List.prefix_refl _
  | child hp _ ih =>
    cases y with
    | root other => simp_all
    | child other prev =>
      have eq := Option.some.inj (hp.symm.trans other)
      subst eq
      obtain ⟨zs,hz⟩ := ih prev
      exact ⟨zs ++ [_], by rw [← List.append_assoc, hz]⟩

theorem safety (safe : Y.committee.SafeFaults Y.byz) (path : System.Reachable S)
    {a b : Cand H} (v : View S a) (w : View S b)
    {xs ys : List (Cand H)} (x : History Y a xs) (y : History Y b ys) :
    xs <+: ys ∨ ys <+: xs := by
  rcases Nat.le_total a.slot b.slot with h | h
  · exact Or.inl (historyPrefix (System.agreement safe path (authenticated v) (authenticated w) h) x y)
  · exact Or.inr (historyPrefix (System.agreement safe path (authenticated w) (authenticated v) h) y x)

end Finality
#print axioms Finality.authenticated
#print axioms Finality.unique
#print axioms Finality.historyPrefix
#print axioms Finality.safety

namespace Finality
open Simplex.Trace Simplex.Witness
theorem attainable :
    ∃ xs ys, History (equal 4 1).system a xs ∧ History (equal 4 1).system b ys ∧
      xs <+: ys ∧ System.Reachable twoSlots.state ∧
      Nonempty (View twoSlots.state a) ∧ Nonempty (View twoSlots.state b) := by
  have gate : Certificates.passes (equal 4 1).system.committee
      (equal 4 1).system.committee.total [0,1,2] := by
    apply (Certificates.exact_gate _ _ _).mpr
    unfold Committee.total Committee.weigh
    rw [← weighB_eq _ (fun _ => true) _ (fun _ => by simp)]
    decide
  refine ⟨[a],[a,b],.root rfl,.child rfl (.root rfl),⟨[b],rfl⟩,
    finalizes_two_slots.2.1, ⟨⟨[0,1,2],gate,?_⟩⟩, ⟨⟨[0,1,2],gate,?_⟩⟩⟩
  all_goals
    intro i hi
    change Fin 4 at i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h
    · have he : i = 0 := Fin.ext h
      subst i
      unfold Votes.state twoSlots all3
      repeat' first | exact List.Mem.head _ | apply List.Mem.tail
    · have he : i = 1 := Fin.ext h
      subst i
      unfold Votes.state twoSlots all3
      repeat' first | exact List.Mem.head _ | apply List.Mem.tail
    · have he : i = 2 := Fin.ext h
      subst i
      unfold Votes.state twoSlots all3
      repeat' first | exact List.Mem.head _ | apply List.Mem.tail

theorem boundary :
    System.Reachable split.state ∧ System.Cert split.state (.finalize a) ∧
    System.Cert split.state (.finalize a') ∧ ¬ ([a] <+: [a'] ∨ [a'] <+: [a]) := by
  obtain ⟨h,x,y,_,_⟩ := one_third_breaks_safety
  exact ⟨h,x,y,by decide⟩

end Finality
#print axioms Finality.attainable
#print axioms Finality.boundary
