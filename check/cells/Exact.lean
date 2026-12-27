import Resident
namespace Cells.SharedGraph.Multiple
open Layered (Item)
open Cells.Union (Child)
variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs : List Child}
  {raw dst rs : List Nat} {back : Bool}

def retainedBytes (cost : Nat → Nat) (done pending : List Nat) :=
  (done.map (fun i => if i ∈ pending then cost i else 0)).sum

theorem noOther (cost : Nat → Nat) (done pending refs : List Nat) (i : Nat)
    (absent : i ∉ done) :
    retainedBytes cost done (pending ++ i::refs) = retainedBytes cost done (pending ++ refs) := by
  unfold retainedBytes
  congr 1
  apply List.map_congr_left
  intro j hj
  have ne : j ≠ i := by rintro rfl;exact absent hj
  simp [ne]

theorem delta (cost : Nat → Nat) (done pending refs : List Nat) (i : Nat)
    (nd : done.Nodup) (built : i ∈ done) :
    retainedBytes cost done (pending ++ i::refs) =
      retainedBytes cost done (pending ++ refs) + if i ∈ pending ++ refs then 0 else cost i := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem built
  obtain ⟨_,n,d⟩ := List.nodup_append.mp nd
  have la := noOther cost a pending refs i (fun hi => d i hi i (by simp) rfl)
  have lb := noOther cost b pending refs i (List.nodup_cons.mp n).1
  unfold retainedBytes at *
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,la,lb]
  have t : i ∈ pending ++ i::refs := by simp
  rw [ite_eq_left t]
  split <;> omega

theorem oneCredit (cost : Nat → Nat) (done pending refs : List Nat) (i : Nat)
    (nd : done.Nodup) (built : i ∈ done) :
    credit cost (uses (pending ++ i::refs),retainedBytes cost done (pending ++ i::refs)) i =
      (uses (pending ++ refs),retainedBytes cost done (pending ++ refs)) := by
  have count : uses (pending ++ i::refs) i = uses (pending ++ refs) i + 1 := by
    simp [uses,List.count_append];omega
  have swap : release (uses (pending ++ i::refs)) i = uses (pending ++ refs) := by
    funext j
    by_cases e : i = j
    · subst j;simp [release,count]
    · simp [release,uses,List.count_append,e]
  simp only [credit,swap,count,delta cost done pending refs i nd built]
  by_cases keep : i ∈ pending ++ refs
  · have pos : 0 < uses (pending ++ refs) i := List.count_pos_iff.mpr keep
    rw [ite_eq_left keep,ite_eq_right (by omega),Nat.add_zero]
  · have zero : uses (pending ++ refs) i = 0 := List.count_eq_zero.mpr keep
    rw [ite_eq_right keep,ite_eq_left (by omega),Nat.add_sub_cancel]

theorem exactCredits (cost : Nat → Nat) (done pending refs : List Nat)
    (nd : done.Nodup) (built : refs ⊆ done) :
    refs.foldl (credit cost)
      (uses (pending ++ refs),retainedBytes cost done (pending ++ refs)) =
      (uses pending,retainedBytes cost done pending) := by
  induction refs with
  | nil => simp
  | cons i refs ih =>
    rw [List.foldl_cons,oneCredit cost done pending refs i nd (built (by simp))]
    exact ih (fun _ h => built (List.mem_cons_of_mem _ h))

def pendingUses (rs : List Nat) (todo : List Item) := rs ++ todo.reverse.flatMap (fun x => x.1.refs)
def frontier (todo : List Item) (done : List Nat) :=
  ∀ x j, (x,j) ∈ todo.reverse.zipIdx → ∀ k ∈ x.1.refs, j < k ∧ (k < todo.length ∨ k ∈ done)
def projected (cost : Nat → Nat) (rs : List Nat) (done : List Nat) : List Item → List Nat
  | [] => []
  | _::rest =>
    let held := rest.length :: done
    retainedBytes cost held (pendingUses rs rest) :: projected cost rs held rest

theorem sweep (cost : Nat → Nat) (rs done : List Nat) (todo : List Item)
    (nd : done.Nodup) (apart : ∀ i ∈ done, todo.length ≤ i)
    (good : frontier todo done) (cover : ∀ i, i < todo.length → i ∈ pendingUses rs todo) :
    usage cost (uses (pendingUses rs todo)) (retainedBytes cost done (pendingUses rs todo)) todo =
      projected cost rs done todo := by
  induction todo generalizing done with
  | nil => rfl
  | cons x rest ih =>
    have e : pendingUses rs (x::rest) = pendingUses rs rest ++ x.1.refs := by simp [pendingUses]
    have m : (x,rest.length) ∈ (x::rest).reverse.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by simp)
    have later (k) (hk:k∈x.1.refs) := good x _ m k hk
    have built : x.1.refs ⊆ done := by
      intro k hk
      obtain ⟨a,b⟩ := later k hk
      simp only [List.length_cons] at b
      exact b.resolve_left (by omega)
    have use (i) (hi : i ≤ rest.length) : i ∈ pendingUses rs rest := by
      have p := cover i (by simp;omega)
      rw [e,List.mem_append] at p
      exact p.resolve_right (fun u => by have lt := (later i u).1;omega)
    have outside : rest.length ∉ done := by intro y;have z := apart _ y;simp at z;omega
    have sub : frontier rest (rest.length::done) := by
      intro y j hj k hk
      have t : (y,j) ∈ (x::rest).reverse.zipIdx := by
        rw [List.reverse_cons,List.zipIdx_append]
        exact List.mem_append_left _ hj
      obtain ⟨lt,p⟩ := good _ _ t _ hk
      simp only [List.length_cons] at p
      refine ⟨lt,?_⟩
      rw [List.mem_cons]
      rcases p with lo | mem
      · by_cases q : k < rest.length
        · exact Or.inl q
        · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr mem)
    have sep : ∀ i ∈ rest.length::done, rest.length ≤ i := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · exact Nat.le_refl _
      · have t:=apart i h
        simp only [List.length_cons] at t
        omega
    have now : retainedBytes cost (rest.length :: done) (pendingUses rs rest) =
        retainedBytes cost done (pendingUses rs rest) + cost rest.length := by
      simp [retainedBytes,use _ (Nat.le_refl _),Nat.add_comm]
    have tail := ih _ (List.nodup_cons.mpr ⟨outside,nd⟩) sep sub (fun i hi => use i (Nat.le_of_lt hi))
    rw [now] at tail
    rw [usage,e,exactCredits cost done _ _ nd built,projected]
    simp only [now,tail]

theorem exactTrace (w : Nat) (valid : Depth.Valid (cs.map Normal.key)) (live : Mixed.Live (cs.map Normal.key) rs) :
    traceBytes w rs cs = projected (billed w cs) rs [] cs.reverse := by
  have good : frontier cs.reverse [] := by
    intro x j hj k hk
    rw [List.reverse_reverse] at hj
    have m : (Normal.key x,j) ∈ (cs.map Normal.key).zipIdx := by
      rw [List.zipIdx_map];exact List.mem_map.mpr ⟨(x,j),hj,rfl⟩
    have z := valid _ m k hk
    exact ⟨z.1,Or.inl (by simpa using z.2)⟩
  have cover (i) (hi : i < cs.reverse.length) : i ∈ pendingUses rs cs.reverse := by
    simp only [pendingUses,List.reverse_reverse]
    have r:=live i (by simpa using hi)
    cases r with
    | root p => exact List.mem_append_left _ p
    | edge _ e ref =>
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? e)
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,ref⟩)
  have eq:=sweep (billed w cs) rs [] cs.reverse (by simp) (by simp) good cover
  simpa only [traceBytes,pendingUses,List.reverse_reverse,retainedBytes,List.map_nil,List.sum_nil] using eq

theorem exactOutput (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (ok : structural h back lim raw = some dst) :
    ∃ ss out ys, let x:=comesFrom ss out
      let tr:=projected (billed x.w out) ss [] out.reverse
      (∀ dir, decode h dir lim dst = some (ss,out,ys)) ∧
      traceBytes x.w ss out = tr ∧
      ∀ cap, accepted cap (traceBytes x.w ss out) = true ↔ cap = 0 ∨ peak tr ≤ cap := by
  obtain ⟨ss,out,ys,_,_,g,l,_,_,p,_⟩ := produced bytes read ok
  have z := exactTrace (comesFrom ss out).w g.valid l
  exact ⟨ss,out,ys,p,z,fun cap => by rw [z,passIff]⟩
end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.noOther
#print axioms Cells.SharedGraph.Multiple.delta
#print axioms Cells.SharedGraph.Multiple.oneCredit
#print axioms Cells.SharedGraph.Multiple.exactCredits
#print axioms Cells.SharedGraph.Multiple.sweep
#print axioms Cells.SharedGraph.Multiple.exactTrace
#print axioms Cells.SharedGraph.Multiple.exactOutput

open Cells.SharedGraph in
#guard Multiple.retainedBytes id [1,2,3] [3,3] == 3
open Cells.SharedGraph in
#guard Multiple.retainedBytes id [1,2,3] [] == 0
