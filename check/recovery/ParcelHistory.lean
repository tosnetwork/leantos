import QueueValue

namespace PairedHistory.Readback.Inclusion.QueueValue

variable {bits : Nat} {xs ys : List Delta} {s u v w : State}

theorem history (ok : ∀ d ∈ xs, test bits d = true) (link : linked s xs u) :
    (s.2 ++ xs.flatMap Delta.sent).Perm (u.2 ++ xs.flatMap Delta.removed) := by
  induction xs generalizing s with
  | nil => simp [linked] at link; subst s; exact .refl _
  | cons d ds ih =>
    rw [linked] at link
    obtain ⟨rfl,rest⟩ := link
    have a := (queue (ok d List.mem_cons_self)).append_right (ds.flatMap Delta.sent)
    have b := (ih (fun x h => ok x (List.mem_cons_of_mem _ h)) rest).append_right d.removed
    simp only [List.flatMap_cons,List.append_assoc] at a b ⊢
    exact a.trans (((List.perm_append_comm).append_left d.post).trans
      (b.trans ((List.perm_append_comm).append_left u.2)))

theorem regroup (a b c d : List Parcel) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simpa only [List.append_assoc] using (List.perm_append_comm_assoc b c d).append_left a

theorem combined (ok : ∀ d ∈ xs ++ ys, test bits d = true)
    (l : linked s xs u) (r : linked v ys w) :
    (s.2 ++ v.2 ++ (xs ++ ys).flatMap Delta.sent).Perm
      (u.2 ++ w.2 ++ (xs ++ ys).flatMap Delta.removed) := by
  have a := history (fun d h => ok d (List.mem_append_left _ h)) l
  have b := history (fun d h => ok d (List.mem_append_right _ h)) r
  rw [List.flatMap_append,List.flatMap_append]
  exact (regroup _ _ _ _).trans ((a.append b).trans (regroup _ _ _ _))

-- Every removed parcel is found. The count bound excludes extra receipts.
theorem matching {out paid : List Parcel} (keys : (out.map Parcel.msg).Nodup)
    (cover : ∀ p ∈ out, p ∈ paid) (bound : paid.length ≤ out.length) :
    out.Perm paid := by
  induction out generalizing paid with
  | nil =>
    have h : paid = [] := List.length_eq_zero_iff.mp (by simpa using bound)
    subst paid
    exact .nil
  | cons p ps ih =>
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (cover p List.mem_cons_self)
    simp only [List.map_cons,List.nodup_cons] at keys
    apply List.perm_cons_append_cons
    apply ih keys.2
    · intro q h
      have neq : q ≠ p := by
        intro e
        subst q
        exact keys.1 (List.mem_map_of_mem h)
      have found := cover q (List.mem_cons_of_mem _ h)
      simpa only [List.mem_append,List.mem_cons,neq,false_or] using found
    · simp only [List.length_append,List.length_cons] at bound ⊢
      omega

def unique (ps : List Parcel) := (ps.map Parcel.msg).Nodup

-- A local check excludes collisions with live keys, but a removed key
-- could otherwise be used by a later block.
def noReissue : List Delta → Prop
  | [] => True
  | d :: ds =>
    (∀ m ∈ d.removed.map Parcel.msg, m ∉ (ds.flatMap Delta.sent).map Parcel.msg) ∧
    noReissue ds

theorem freshIff (ok : ∀ d ∈ xs, test bits d = true) (link : linked s xs u) :
    unique (s.2 ++ xs.flatMap Delta.sent) ↔ unique u.2 ∧ noReissue xs := by
  induction xs generalizing s with
  | nil => simp [linked] at link; subst s; simp [noReissue]
  | cons d ds ih =>
    rw [linked] at link
    obtain ⟨rfl,rest⟩ := link
    have h := ok d List.mem_cons_self
    have step := (queue h).trans List.perm_append_comm
    have tail := ih (fun x m => ok x (List.mem_cons_of_mem _ m)) rest
    have localKeys : unique (d.removed ++ d.post) := by
      simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
      exact (step.map Parcel.msg).nodup_iff.mp h.2.2.2.1
    unfold unique at *
    rw [List.map_append,List.nodup_append] at localKeys
    simp only [List.flatMap_cons,noReissue]
    rw [← List.append_assoc,((step.append_right _).map Parcel.msg).nodup_iff,List.append_assoc,
      List.map_append,List.nodup_append,tail]
    refine ⟨fun h => ⟨h.2.1.1,?_,h.2.1.2⟩, fun h => ⟨localKeys.1,⟨h.1,h.2.2⟩,?_⟩⟩
    · intro m hm mem
      exact h.2.2 m hm m (by rw [List.map_append]; exact List.mem_append_right _ mem) rfl
    · intro m hm n hn eq
      subst n
      rw [List.map_append,List.mem_append] at hn
      exact hn.elim (fun z => localKeys.2.2 m hm m z rfl) (h.2.1 m hm)

theorem twoFresh (ok : ∀ d ∈ xs ++ ys, test bits d = true)
    (l : linked s xs u) (r : linked v ys w)
    (a : unique u.2 ∧ noReissue xs) (b : unique w.2 ∧ noReissue ys)
    (disjoint : ∀ m ∈ (s.2 ++ xs.flatMap Delta.sent).map Parcel.msg,
      m ∉ (v.2 ++ ys.flatMap Delta.sent).map Parcel.msg) :
    unique (s.2 ++ v.2 ++ (xs ++ ys).flatMap Delta.sent) := by
  have x := (freshIff (fun d h => ok d (List.mem_append_left _ h)) l).mpr a
  have y := (freshIff (fun d h => ok d (List.mem_append_right _ h)) r).mpr b
  unfold unique
  rw [List.flatMap_append,((regroup _ _ _ _).map Parcel.msg).nodup_iff,List.map_append,
    List.nodup_append]
  exact ⟨x,y,fun m h n k e => disjoint m h (e.symm ▸ k)⟩

theorem receipts {initial finalQueue out paid : List Parcel}
    (flow : initial.Perm (finalQueue ++ out)) (fresh : unique initial)
    (cover : ∀ p ∈ out, p ∈ paid) (bound : paid.length ≤ out.length) :
    out.Perm paid ∧ initial.Perm (finalQueue ++ paid) ∧ unique (finalQueue ++ paid) := by
  have h := (flow.map Parcel.msg).nodup_iff.mp fresh
  rw [List.map_append] at h
  have m := matching (List.nodup_append.mp h).2.1 cover bound
  have f := flow.trans (m.append_left finalQueue)
  exact ⟨m,f,(f.map Parcel.msg).nodup_iff.mp fresh⟩

theorem settlement (ok : ∀ d ∈ xs ++ ys, test bits d = true)
    (l : linked s xs u) (r : linked v ys w)
    (fresh : unique (s.2 ++ v.2 ++ (xs ++ ys).flatMap Delta.sent))
    (cover : ∀ p ∈ (xs ++ ys).flatMap Delta.removed, p ∈ (xs ++ ys).flatMap Delta.finals)
    (bound : ((xs ++ ys).flatMap Delta.finals).length ≤ ((xs ++ ys).flatMap Delta.removed).length) :
    (s.2 ++ v.2 ++ (xs ++ ys).flatMap Delta.sent).Perm
        (u.2 ++ w.2 ++ (xs ++ ys).flatMap Delta.finals) ∧
    unique (u.2 ++ w.2 ++ (xs ++ ys).flatMap Delta.finals) ∧
    funds u + funds w + sum debits (xs++ys) + fees ((xs++ys).flatMap Delta.finals) =
      funds s + funds v + sum recovery (xs++ys) := by
  obtain ⟨m,f,k⟩ := receipts (combined ok l r) fresh cover bound
  exact ⟨f,k,pair ok l r m⟩

namespace HistoryExamples

private def old : Parcel := ⟨"m","e",7,2,1⟩
private def newItem : Parcel := ⟨"n","f",4,1,2⟩
private def retire : Delta :=
  ⟨⟨⟨0,"a","s",10,0⟩,⟨1,"b","t",10,0⟩,0,0,⟨[],0,0,0,0,0,0,0⟩,[],[]⟩,
   [old],[],[],[],[old],[],[],0⟩
private def sendNext (p : Parcel) : Delta :=
  ⟨⟨retire.entry.next,⟨2,"c","u",5,0⟩,0,5,⟨[],0,0,0,0,0,0,0⟩,[],[p.msg]⟩,
   [],[p],[],[p],[],[],[],0⟩
private def receiveItem (p : Parcel) : Delta :=
  ⟨⟨⟨0,"d","x",0,0⟩,⟨1,"e","y",7,2⟩,9,0,⟨[],0,2,2,0,2,0,0⟩,[p.msg],[]⟩,
   [],[],[],[],[],[p],[],0⟩

private def second := sendNext newItem
private def reuse := sendNext { newItem with msg := old.msg }
private def credit := receiveItem old
private def changed := receiveItem { old with env := "other" }
private def supply (d : Delta) := retire.prior ++ [retire,d,credit].flatMap Delta.sent

#guard [retire,second,credit].all (test 120)
#guard [retire,second,credit].all (test 256)
#guard (retire.entry.next,retire.post) == (second.entry.prior,second.prior)
#guard decide (((supply second).map Parcel.msg).Nodup)
#guard decide ((supply second).Perm (second.post ++ credit.finals))
#guard after second + after credit + fees credit.finals == before retire + before credit
#guard after second + after credit != before retire + before credit
#guard test 120 reuse
#guard !decide (((supply reuse).map Parcel.msg).Nodup)
#guard test 120 changed
#guard retire.removed.map Parcel.msg == changed.finals.map Parcel.msg
#guard !decide (retire.removed.Perm changed.finals)
#guard !decide (retire.removed.Perm (credit.finals ++ credit.finals))

end HistoryExamples

end PairedHistory.Readback.Inclusion.QueueValue
#print axioms PairedHistory.Readback.Inclusion.QueueValue.history
#print axioms PairedHistory.Readback.Inclusion.QueueValue.regroup
#print axioms PairedHistory.Readback.Inclusion.QueueValue.combined
#print axioms PairedHistory.Readback.Inclusion.QueueValue.matching
#print axioms PairedHistory.Readback.Inclusion.QueueValue.freshIff
#print axioms PairedHistory.Readback.Inclusion.QueueValue.twoFresh
#print axioms PairedHistory.Readback.Inclusion.QueueValue.receipts
#print axioms PairedHistory.Readback.Inclusion.QueueValue.settlement
