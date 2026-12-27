import NativeOutput
namespace Cells.SharedGraph.Multiple
open Layered (Item Wire)
open Cells.Union (Child)
variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs : List Child}
  {raw dst rs : List Nat} {back : Bool} {ws : List Wire}

-- The stack is indexed by the original row number minus the next offset.
-- The log is indexed in callback order, including duplicate source slots.
abbrev RowState := List Child × List Child

def loadNext (h : Roots.Hash) (back : Bool) (lim : Nat) (s : RowState) (job : Wire × Nat) :
    Option RowState := do
  let inputs ← Layered.children (job.2+1) s.1 job.1.refs
  let v ← Layered.step h back lim job.1 inputs
  return (v::s.1,s.2 ++ [v])

def reversePass (h : Roots.Hash) (back : Bool) (lim base : Nat) (ws : List Wire) :=
  (ws.zipIdx base).reverse.foldlM (loadNext h back lim) ([],[])

theorem passEq (h : Roots.Hash) (back : Bool) (lim base : Nat) (ws : List Wire) :
    reversePass h back lim base ws =
      (Layered.build h back lim base ws).map (fun ys => (ys,ys.reverse)) := by
  induction ws generalizing base with
  | nil => rfl
  | cons w ws ih =>
    unfold reversePass at *
    rw [List.zipIdx_cons,List.reverse_cons,List.foldlM_append,ih,Layered.build]
    cases Layered.build h back lim (base+1) ws with
    | none => rfl
    | some ys =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,List.foldlM_cons,
        List.foldlM_nil,loadNext,Option.pure_def]
      cases Layered.children (base+1) ys w.refs with
      | none => rfl
      | some inputs =>
        simp only [Option.bind_some]
        cases Layered.step h back lim w inputs <;> simp

theorem passComplete (read : decode h back lim raw = some (rs,cs,xs)) :
    ∃ wires, cs.mapM Layered.project = some wires ∧ wires.length = xs.length ∧
      ∀ dir, reversePass h dir lim 0 wires = some (xs,xs.reverse) := by
  have len := (keys read).2.1
  obtain ⟨⟨_,_⟩,_,e⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨_,_⟩,_,e⟩ := Option.bind_eq_some_iff.mp e
  dsimp only at e
  split at e
  · contradiction
  next =>
    obtain ⟨w,p,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨_,b,e⟩ := Option.bind_eq_some_iff.mp e
    cases e
    refine ⟨w,p,by simpa [len] using (Normal.projectAt p).1,?_⟩
    intro dir
    rw [passEq]
    have same : Layered.build h dir lim 0 w = some xs := by
      cases dir <;> cases back <;> simpa only [Layered.agree] using b
    rw [same];rfl

theorem suffixJobs (base n : Nat) (ws : List Wire) :
    (ws.zipIdx base).drop n = (ws.drop n).zipIdx (base+n) := by
  induction n generalizing ws base with
  | zero => simp
  | succ n ih =>
    cases ws with
    | nil => simp
    | cons w ws =>
      rw [List.zipIdx_cons,List.drop_succ_cons,List.drop_succ_cons,ih]
      rw [show base+1+n = base+n.succ by omega]

theorem suffixBuild {base : Nat} (ok : Layered.build h back lim base ws = some xs) (n : Nat) :
    Layered.build h back lim (base+n) (ws.drop n) = some (xs.drop n) := by
  induction n generalizing ws base xs with
  | zero => simpa using ok
  | succ n ih =>
    cases ws with
    | nil => simp [Layered.build] at ok;subst xs;rfl
    | cons w ws =>
      rw [Layered.build] at ok
      obtain ⟨ys,r,o⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,o⟩ := Option.bind_eq_some_iff.mp o
      obtain ⟨_,_,o⟩ := Option.bind_eq_some_iff.mp o
      cases o
      rw [List.drop_succ_cons,List.drop_succ_cons,show base+n.succ = base+1+n by omega]
      exact ih r

def partialPass (h : Roots.Hash) (back : Bool) (lim : Nat) (ws : List Wire) (n : Nat) :=
  (ws.zipIdx.reverse.take n).foldlM (loadNext h back lim) ([],[])

theorem prefixEq (p : reversePass h back lim 0 ws = some (xs,xs.reverse))
    (len : ws.length = xs.length) (n : Nat) :
    partialPass h back lim ws n = some (xs.drop (xs.length-n),xs.reverse.take n) := by
  rw [passEq] at p
  obtain ⟨ys,r,e⟩ := Option.map_eq_some_iff.mp p
  have s := (Prod.mk.inj e).1
  subst ys
  unfold partialPass
  rw [List.take_reverse,List.length_zipIdx,len,suffixJobs,Nat.zero_add]
  change reversePass h back lim _ _ = _
  have u := suffixBuild r (xs.length - n)
  rw [Nat.zero_add] at u
  rw [passEq,u]
  simp [List.take_reverse]

theorem fullReceipt (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (ok : structural h back lim raw = some dst) :
    ∃ ss out ys wires, out.mapM Layered.project = some wires ∧
      wires.length = ys.length ∧ wires.length ≤ cs.length ∧
      Layered.lookup ys ss = Layered.lookup xs rs ∧
      (∀ dir, decode h dir lim dst = some (ss,out,ys)) ∧
      (∀ dir, reversePass h dir lim 0 wires = some (ys,ys.reverse)) ∧
      ∀ dir n, partialPass h dir lim wires n =
        some (ys.drop (ys.length-n),ys.reverse.take n) := by
  obtain ⟨ss,out,ys,_,_,_,_,size,_,d,v⟩ := produced bytes read ok
  obtain ⟨w,p,len,r⟩ := passComplete (d false)
  exact ⟨ss,out,ys,w,p,len,by rw [(Normal.projectAt p).1];exact size,v,d,r,
    fun dir n => prefixEq (r dir) len n⟩
end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.passEq
#print axioms Cells.SharedGraph.Multiple.passComplete
#print axioms Cells.SharedGraph.Multiple.suffixJobs
#print axioms Cells.SharedGraph.Multiple.suffixBuild
#print axioms Cells.SharedGraph.Multiple.prefixEq
#print axioms Cells.SharedGraph.Multiple.fullReceipt

open Cells.SharedGraph in
#guard (Multiple.reversePass id true 3 0 [branchWire 1 []]).isNone
open Cells.SharedGraph in
#guard (Multiple.partialPass id false 3 [branchWire 1 []] 0).isSome
