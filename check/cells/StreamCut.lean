import PlainFrame

namespace Cells.SharedGraph.Multiple.StreamCut
open Prefixes (Fields)
open Inverse (Bytes)

abbrev Batch := List Consumed.Result × List Nat

def run (bs : List Nat) : Batch :=
  match PlainFrame.next bs with
  | none => ([],bs)
  | some (y,t) =>
    if t.length < bs.length then
      let out := run t
      (y :: out.1,out.2)
    else ([],bs)
termination_by bs.length

def used (ys : List Consumed.Result) := (ys.map fun y => y.1.total).sum

variable {bs t rest : List Nat} {y : Consumed.Result}

theorem decrease (b : Bytes bs) (a : PlainFrame.next bs = some (y,t)) :
    t.length < bs.length ∧ Bytes t := by
  obtain ⟨size,pos⟩ := PlainFrame.position b a
  constructor
  · unfold Fields.total Fields.cursor at size
    omega
  · rw [pos]
    exact Inverse.dropBytes b _

theorem stop (no : PlainFrame.next bs = none) : run bs = ([],bs) := by
  rw [run,no]

theorem step (b : Bytes bs) (a : PlainFrame.next bs = some (y,t)) :
    run bs = (y :: (run t).1,(run t).2) := by
  rw [run,a]
  simp only [(decrease b a).1,↓reduceIte]

theorem maximal {bs : List Nat} (b : Bytes bs) :
    Bytes (run bs).2 ∧ PlainFrame.next (run bs).2 = none ∧
      used (run bs).1 + (run bs).2.length = bs.length ∧
      bs.drop (used (run bs).1) = (run bs).2 := by
  cases a : PlainFrame.next bs with
  | none => simp [stop a,b,a,used]
  | some val =>
    obtain ⟨z,u⟩ := val
    obtain ⟨small,valid⟩ := decrease b a
    obtain ⟨len,pos⟩ := PlainFrame.position b a
    obtain ⟨v,last,total,tail⟩ := maximal valid
    rw [step b a]
    have sum : used (z :: (run u).1) = z.1.total + used (run u).1 := by simp [used]
    refine ⟨v,last,?_,?_⟩
    · simp only [sum]; omega
    · simp only [sum,←List.drop_drop,←pos,tail]
termination_by bs.length

def push (s : Batch) (chunk : List Nat) : Batch :=
  let r := run (s.2 ++ chunk)
  (s.1 ++ r.1,r.2)

theorem resume {bs : List Nat} (b : Bytes bs) (more : Bytes rest) :
    push (run bs) rest = run (bs ++ rest) := by
  cases a : PlainFrame.next bs with
  | none => simp [stop a,push]
  | some val =>
    obtain ⟨z,u⟩ := val
    obtain ⟨small,valid⟩ := decrease b a
    have whole : Bytes (bs ++ rest) := fun i hi =>
      (List.mem_append.mp hi).elim (b i) (more i)
    rw [step b a,step whole (PlainFrame.stable b a more),← resume valid more]
    rfl
termination_by bs.length

theorem appendBytes (b : Bytes bs) (c : Bytes t) : Bytes (bs ++ t) :=
  fun i m => (List.mem_append.mp m).elim (b i) (c i)

theorem fragments (chunks : List (List Nat)) (b : Bytes bs)
    (valid : ∀ c ∈ chunks, Bytes c) :
    chunks.foldl push (run bs) = run (bs ++ chunks.flatten) := by
  induction chunks generalizing bs with
  | nil => simp
  | cons c cs ih =>
    have v := valid c (by simp)
    rw [List.foldl_cons,resume b v,ih (appendBytes b v) (fun l h => valid l (by simp [h]))]
    simp

theorem complete (b : Bytes bs) (a : PlainFrame.next bs = some (y,[]))
    (more : Bytes rest) : run (bs ++ rest) = (y :: (run rest).1,(run rest).2) := by
  have h := PlainFrame.stable b a more
  rw [List.nil_append] at h
  exact step (appendBytes b more) h

theorem splitAtByte (b : Bytes bs) (i : Nat) :
    push (run (bs.take i)) (bs.drop i) = run bs := by
  have left : Bytes (bs.take i) := fun k h => b k (List.mem_of_mem_take h)
  rw [resume left (Inverse.dropBytes b i),List.take_append_drop]

theorem kept (b : Bytes bs) (more : Bytes rest) :
    (run bs).1 <+: (run (bs ++ rest)).1 := by
  rw [← resume b more]
  exact ⟨(run ((run bs).2 ++ rest)).1,rfl⟩

theorem truncated {ys : List Consumed.Result} (b : Bytes bs) (clean : run bs = (ys,[]))
    (more : Bytes rest) (a : PlainFrame.next rest = some (y,[])) (i : Nat)
    (short : i < rest.length) :
    run (bs ++ rest.take i) = (ys,rest.take i) := by
  have v : Bytes (rest.take i) := fun k h => more k (List.mem_of_mem_take h)
  rw [← resume b v,clean]
  simp [push,stop (PlainFrame.partialFrame more a i short)]

private def p := [181,238,156,114,1,1,2,2,0,6,0,0,2,0,1,1,0,0]
private def q := [181,238,156,114,161,1,2,2,0,6,0,0,9,13,2,0,1,1,0,0]
private def observe (chunks : List (List Nat)) :=
  let s := chunks.foldl push (run [])
  (s.1.map (fun y => y.1.total),s.2)
#guard observe [] = ([],[])
#guard observe [p,q.take 19] = ([18],q.take 19)
#guard observe [p,q.take 19,[],q.drop 19,p] = ([18,20,18],[])
#guard observe [p,q,[0],p] = ([18,20],0::p)
#guard observe ((q ++ p ++ q).map (fun n => [n])) = ([20,18,20],[])

end Cells.SharedGraph.Multiple.StreamCut
#print axioms Cells.SharedGraph.Multiple.StreamCut.decrease
#print axioms Cells.SharedGraph.Multiple.StreamCut.stop
#print axioms Cells.SharedGraph.Multiple.StreamCut.step
#print axioms Cells.SharedGraph.Multiple.StreamCut.maximal
#print axioms Cells.SharedGraph.Multiple.StreamCut.resume
#print axioms Cells.SharedGraph.Multiple.StreamCut.appendBytes
#print axioms Cells.SharedGraph.Multiple.StreamCut.fragments
#print axioms Cells.SharedGraph.Multiple.StreamCut.complete
#print axioms Cells.SharedGraph.Multiple.StreamCut.splitAtByte
#print axioms Cells.SharedGraph.Multiple.StreamCut.kept
#print axioms Cells.SharedGraph.Multiple.StreamCut.truncated
