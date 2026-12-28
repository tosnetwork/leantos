import ResumePosition

namespace PairedHistory.Readback.Inclusion.AppliedPrefix
open QueueValue (Delta State)
open BatchEndpoints

-- One marker for the anchor and one per candidate in chain order.
def markers (n m : Nat) := List.replicate (n+1) true ++ List.replicate m false

def recover (bits : Nat) (s : State) (xs : List Delta) (flags : List Bool) :
    Option (State × List Delta) :=
  let n := flags.count true - 1
  if n ≤ xs.length ∧ flags = markers n (xs.length - n) then
    (single bits s (xs.take n)).map (fun t => (t,xs.drop n))
  else none

variable {bits : Nat} {s t a b : State} {xs ys left right : List Delta}
  {flags other : List Bool}

theorem count (n m : Nat) : (markers n m).count true = n+1 := by
  simp [markers,List.count_append,List.count_replicate]

theorem exactPrefix :
    recover bits s xs flags = some (t,left) ↔
      ∃ front, xs = front ++ left ∧ flags = markers front.length left.length ∧
        single bits s front = some t := by
  constructor
  · unfold recover
    dsimp only
    split
    · rename_i h
      intro ok
      obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      refine ⟨_,(List.take_append_drop ..).symm,?_,hv⟩
      simpa only [List.length_take,List.length_drop,Nat.min_eq_left h.1] using h.2
    simp
  · rintro ⟨front,rfl,rfl,ok⟩
    simp [recover,count,ok]

theorem position (ok : recover bits s xs flags = some (t,left)) :
    t.1.height + 1 = s.1.height + flags.count true := by
  obtain ⟨front,_,rfl,h⟩ := exactPrefix.mp ok
  rw [count,ResumePosition.height h,Nat.add_assoc]

theorem validate (ok : recover bits s xs flags = some (t,left)) :
    ResumePosition.locate bits s t xs = some left := by
  obtain ⟨front,eq,_,h⟩ := exactPrefix.mp ok
  exact ResumePosition.found.mpr ⟨front,eq,h⟩

theorem paired {order continuation : List Bool}
    (first : recover bits s xs flags = some (t,left))
    (second : recover bits a ys other = some (b,right))
    (full : fits order xs.length ys.length = true)
    (remaining : fits continuation left.length right.length = true) :
    run bits continuation t b left right = run bits order s a xs ys :=
  ResumePosition.paired (validate first) (validate second) full remaining

private def p : Point := ⟨8,"a","x",0,0⟩
private def q : Point := ⟨9,"b","y",0,0⟩
private def row : Entry := ⟨p,q,0,0,⟨[],0,0,0,0,0,0,0⟩,[],[]⟩
private def d : Delta := ⟨row,[],[],[],[],[],[],[],0⟩
private def trial (fs : List Bool) :=
  (recover 120 (p,[]) [d,d] fs).map (fun x => (x.1.1.height,x.2.length))
#guard trial [true,false,false] == some (8,2)
#guard trial [true,true,false] == some (9,1)
#guard (trial [true,false,true]).isNone
#guard (trial [false,false,false]).isNone
#guard (trial [true,true]).isNone
#guard (trial [true,true,false,false]).isNone
#guard (trial [true,true,true]).isNone

#print axioms count
#print axioms exactPrefix
#print axioms position
#print axioms validate
#print axioms paired
end PairedHistory.Readback.Inclusion.AppliedPrefix
