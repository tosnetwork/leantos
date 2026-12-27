import CheckedStream
namespace Cells.SharedGraph.Multiple.CheckedStream
open Inverse (Bytes)
open Reencode (Packet)
open CheckedFrame

-- Stop before the first incomplete or rejected frame.
def drain : Nat → List Nat → List Packet × List Nat
  | 0,bs => ([],bs)
  | k+1,bs =>
    match readChecked bs with
    | none => ([],bs)
    | some (p,t) => let v := drain k t; (p::v.1,v.2)

variable {k n : Nat} {bs t s : List Nat} {ps : List Packet}

theorem stopped (e : drain k bs = (ps,t)) :
    ps.length ≤ k ∧ takeFrames ps.length bs = some (ps,t) ∧
      (ps.length = k ∨ readChecked t = none) := by
  induction k generalizing ps bs with
  | zero =>
    simp [drain] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨Nat.le_refl _,rfl,Or.inl rfl⟩
  | succ k ih =>
    cases h : readChecked bs with
    | none =>
      simp [drain,h] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨Nat.zero_le _,rfl,Or.inr h⟩
    | some x =>
      rcases x with ⟨p,r⟩
      cases g : drain k r with
      | mk qs u =>
        simp [drain,h,g] at e
        obtain ⟨rfl,rfl⟩ := e
        obtain ⟨l,a,z⟩ := ih g
        exact ⟨Nat.succ_le_succ l,step.mpr ⟨p,r,qs,h,a,rfl⟩,by simpa using z⟩

theorem tooMany (e : drain k bs = (ps,t)) (le : n ≤ k) (lt : ps.length < n) :
    takeFrames n bs = none := by
  obtain ⟨_,yes,z⟩ := stopped e
  have bad := z.resolve_left (by omega)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_lt lt
  rw [hm]
  cases result : takeFrames (ps.length + m + 1) bs with
  | none => rfl
  | some v =>
    rcases v with ⟨xs,u⟩
    rw [Nat.add_assoc] at result
    obtain ⟨l,r,w,a,c,_⟩ := (splitAt _ _).mp result
    rw [yes] at a
    cases a
    obtain ⟨_,_,_,h,_,_⟩ := step.mp c
    rw [bad] at h
    contradiction

theorem success (e : drain k bs = (ps,t)) :
    takeFrames k bs = if ps.length = k then some (ps,t) else none := by
  obtain ⟨l,yes,_⟩ := stopped e
  split
  · next h => exact h ▸ yes
  · exact tooMany e (Nat.le_refl _) (by omega)

theorem bounded (e : drain k bs = (ps,t)) (nle : n ≤ k) :
    (takeFrames n bs).isSome = true ↔ n ≤ ps.length := by
  constructor
  · intro h
    apply Classical.byContradiction; intro z
    rw [tooMany e nle (by omega)] at h
    contradiction
  · intro h
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h
    have ok := (stopped e).2.1
    rw [hm] at ok
    obtain ⟨l,r,u,a,_,_⟩ := (splitAt _ _).mp ok
    simp [a]

theorem continueAt (b : Bytes bs) (m : Bytes s) (e : drain k bs = (ps,t)) :
    drain k (bs ++ s) =
      let v := drain (k-ps.length) (t ++ s); (ps ++ v.1,v.2) := by
  induction k generalizing bs ps with
  | zero =>
    simp [drain] at e
    obtain ⟨rfl,rfl⟩ := e
    rfl
  | succ k ih =>
    cases h : readChecked bs with
    | none =>
      simp [drain,h] at e
      obtain ⟨rfl,rfl⟩ := e
      simp
    | some x =>
      rcases x with ⟨p,r⟩
      cases g : drain k r with
      | mk qs u =>
        simp [drain,h,g] at e
        obtain ⟨rfl,rfl⟩ := e
        rw [drain,resume b m h]
        simp [ih (tailBytes b h) g]

-- Only the remaining request and the unread bytes move to the next call.
def gather (budget : Nat) (pending : List Nat) :
    List (List Nat) → List Packet × List Nat
  | [] => ([],pending)
  | chunk::rest =>
    let d := drain budget (pending ++ chunk)
    let r := gather (budget-d.1.length) d.2 rest
    (d.1 ++ r.1,r.2)

variable {chunks : List (List Nat)}

theorem joinChunks (left right : List (List Nat)) (budget : Nat) (pending : List Nat) :
    gather budget pending (left ++ right) =
      let d := gather budget pending left
      let r := gather (budget-d.1.length) d.2 right
      (d.1 ++ r.1,r.2) := by
  induction left generalizing budget pending with
  | nil => simp [gather]
  | cons c cs ih =>
    simp only [List.cons_append,gather,ih,List.append_assoc,List.length_append,Nat.sub_sub]

theorem fromBoundary (b : Bytes bs) (m : Bytes chunks.flatten)
    (e : drain k bs = (ps,t)) :
    drain k (bs ++ chunks.flatten) =
      let r := gather (k-ps.length) t chunks
      (ps ++ r.1,r.2) := by
  induction chunks generalizing bs t ps with
  | nil => simp [gather,e]
  | cons c cs ih =>
    rw [List.flatten_cons] at m ⊢
    have x : Bytes c := fun i h => m i (List.mem_append_left _ h)
    have y : Bytes cs.flatten := fun i h => m i (List.mem_append_right _ h)
    rw [← List.append_assoc,ih (StreamCut.appendBytes b x) y (continueAt b x e)]
    simp [gather,Nat.sub_sub]

theorem fragments (k : Nat) (m : Bytes chunks.flatten) :
    gather k [] chunks = drain k chunks.flatten := by
  have start : drain k [] = ([],[]) := by cases k <;> rfl
  simpa using (fromBoundary (by simp [Inverse.Bytes]) m start).symm

theorem accounting (h : Wires bs ps t) :
    (∃ consumed, bs = consumed ++ t ∧ 4 * ps.length ≤ consumed.length) := by
  induction h with
  | done => exact ⟨[],by simp,by simp⟩
  | @more u p r qs z legal parsed tail ih =>
    obtain ⟨prefixBytes,rfl,bound⟩ := ih
    refine ⟨wrap u ++ prefixBytes,by simp,?_⟩
    rw [List.length_append,(wireSize legal).2,List.length_cons]
    omega

theorem limits (m : Bytes chunks.flatten) (e : gather k [] chunks = (ps,t)) :
    ps.length ≤ k ∧ (enc ps).length + t.length = chunks.flatten.length ∧
    4 * ps.length + t.length ≤ chunks.flatten.length ∧
    chunks.flatten.drop (enc ps).length = t := by
  rw [fragments k m] at e
  obtain ⟨bound,ok,_⟩ := stopped e
  obtain ⟨raw,split,lower⟩ := accounting (sound m ok).2
  have size := (encoded m ok).2.1
  rw [List.length_append] at size
  have h := congrArg List.length split
  rw [List.length_append] at h
  refine ⟨bound,size,by omega,?_⟩
  rw [split,show (enc ps).length = raw.length by omega,List.drop_left]

theorem fresh {left right : List (List Nat)} {qs : List Packet}
    (m : Bytes (left ++ right).flatten)
    (before : gather k [] left = (ps,t))
    (next : gather (k-ps.length) t right = (qs,s)) :
    drain k (left ++ right).flatten = (ps ++ qs,s) ∧
      (enc ps).length + (enc qs).length + s.length = (left ++ right).flatten.length ∧
      qs.length ≤ k-ps.length := by
  have joined : gather k [] (left ++ right) = (ps ++ qs,s) := by
    rw [joinChunks,before]
    simp [next]
  obtain ⟨f,g,_⟩ := limits m joined
  have cat : ∀ xs, enc (xs ++ qs) = enc xs ++ enc qs := by
    intro xs
    induction xs <;> simp [enc, *]
  rw [cat,List.length_append] at g
  rw [List.length_append] at f
  exact ⟨(fragments k m).symm.trans joined,g,by omega⟩

theorem exhausted (chunks : List (List Nat)) (pending : List Nat) :
    gather 0 pending chunks = ([],pending ++ chunks.flatten) := by
  induction chunks generalizing pending <;> simp [gather,drain, *]

theorem idle (m : Bytes chunks.flatten) (e : gather k [] chunks = (ps,t)) :
    gather (k-ps.length) t [[]] = ([],t) := by
  have more : Bytes (chunks ++ [[]]).flatten := by simpa using m
  have j := joinChunks chunks [[]] k []
  rw [fragments k more,e] at j
  rw [fragments k m] at e
  cases g : gather (k-ps.length) t [[]] with
  | mk ys u =>
    simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
      e,g,Prod.mk.injEq] at j
    have h := congrArg List.length j.1
    simp at h
    rw [h,←j.2]

private def firstWire := wrap [181,238,156,114,25,1,2,2,2,6,0,0,2,0,1,1,0,0]
private def lastWire := wrap [181,238,156,114,161,1,2,2,0,6,0,0,9,13,2,0,1,1,0,0]
private def chunksA := [firstWire.take 3,[],firstWire.drop 3 ++ lastWire.dropLast,[]]
private def countTail (n : Nat) (xs : List (List Nat)) :=
  let r := gather n [] xs
  (r.1.length,r.2)

#guard countTail 2 chunksA == (1,lastWire.dropLast)
#guard countTail 2 (chunksA ++ [[],lastWire.drop 23,[99]]) == (2,[99])
#guard countTail 1 (chunksA ++ [lastWire.drop 23]) == (1,lastWire)
#guard countTail 0 chunksA == (0,firstWire ++ lastWire.dropLast)
#guard countTail 2 [firstWire,[],firstWire] == (2,[])
#guard countTail 3 [firstWire,[],[],[]] == (1,[])
#guard countTail 2 [[0],firstWire] == (0,0::firstWire)
end Cells.SharedGraph.Multiple.CheckedStream
#print axioms Cells.SharedGraph.Multiple.CheckedStream.stopped
#print axioms Cells.SharedGraph.Multiple.CheckedStream.tooMany
#print axioms Cells.SharedGraph.Multiple.CheckedStream.success
#print axioms Cells.SharedGraph.Multiple.CheckedStream.bounded
#print axioms Cells.SharedGraph.Multiple.CheckedStream.continueAt
#print axioms Cells.SharedGraph.Multiple.CheckedStream.joinChunks
#print axioms Cells.SharedGraph.Multiple.CheckedStream.fromBoundary
#print axioms Cells.SharedGraph.Multiple.CheckedStream.fragments
#print axioms Cells.SharedGraph.Multiple.CheckedStream.accounting
#print axioms Cells.SharedGraph.Multiple.CheckedStream.limits
#print axioms Cells.SharedGraph.Multiple.CheckedStream.fresh
#print axioms Cells.SharedGraph.Multiple.CheckedStream.exhausted
#print axioms Cells.SharedGraph.Multiple.CheckedStream.idle
