import StreamCut

namespace Cells.SharedGraph.Multiple.PacketList
open Inverse (Bytes)
open Consumed (front normalize mask)
open Wide (emit)

variable {bs raw t u : List Nat} {y : Consumed.Result}

-- The three width-sized fields must all be present before clipping.
theorem clip (b : Bytes bs) (ok : normalize bs = some raw) (k : Nat)
    (room : 6+3*((raw[4]?.getD 0)%8) ≤ k) :
    normalize (bs.take k) = some (raw.take k) := by
  unfold normalize at ok
  split at ok
  · rename_i flag z xs
    obtain ⟨⟨n,s⟩,pn,p⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨r,q⟩,pr,h⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨⟨a,v⟩,pa,j⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at j
    split at j
    · rename_i le
      cases j
      have input : Bytes xs := Inverse.dropBytes b 6
      obtain ⟨cn,eqn,ds⟩ := Inverse.wordRead input pn
      obtain ⟨cr,eqr,dt⟩ := Inverse.wordRead ds pr
      obtain ⟨ca,eqa,_⟩ := Inverse.wordRead dt pa
      have low : mask flag % 8 = flag % 8 := by unfold mask;omega
      change 6+3*(mask flag % 8) ≤ k at room
      rw [low] at room
      rw [eqn,eqr,eqa]
      have take (c d : Nat) : (front c z (flag%8) n r d ++ v).take k =
          front c z (flag%8) n r d ++ v.take (k-(6+3*(flag%8))) := by
        have len : (front c z (flag%8) n r d).length = 6+3*(flag%8) := by
          simp [front,Frame.emitLength];omega
        rw [List.take_append,List.take_of_length_le (by rw [len];exact room),len]
      have old : front flag z (flag%8) n r a ++ v =
          181::238::156::114::flag::z::(emit (flag%8) n ++
            (emit (flag%8) r ++ (emit (flag%8) a ++ v))) := by simp [front]
      rw [←old,take,take]
      simp [front,normalize,Wide.word _ _ cn,Wide.word _ _ cr,Wide.word _ _ ca,le]
    contradiction
  contradiction

-- A structural predicate on the exact physical bytes, independent of first-frame acceptance.
def legal (bs : List Nat) : Prop :=
  Bytes bs ∧ ∃ v x cs, normalize bs = some v ∧
    (PlainFrame.Source x cs v [] ∨ IndexedFrame.Source x cs v)

theorem admitted (law : legal bs) : ∃ z, PlainFrame.next bs = some (z,[]) := by
  obtain ⟨b,v,x,cs,n,h⟩ := law
  rcases h with plain|idx
  · obtain ⟨r,p⟩ := (PlainFrame.accepted b).mpr ⟨v,cs,n,plain⟩
    exact ⟨(x,r),(PlainFrame.result b).mpr (.inl p)⟩
  · obtain ⟨r,p⟩ := IndexedFrame.complete (Consumed.unchanged b n).1 idx
    exact ⟨(x,r),(PlainFrame.result b).mpr (.inr ((Consumed.boundary b).mpr
      ⟨v,by simpa using n,p⟩))⟩

theorem extract (b : Bytes bs) (a : PlainFrame.next bs = some (y,t)) :
    legal (bs.take y.1.total) := by
  refine ⟨fun i h => b i (List.mem_of_mem_take h),?_⟩
  obtain ⟨x,r⟩ := y
  rcases (PlainFrame.result b).mp a with p|p
  · obtain ⟨v,cs,n,src⟩ := (PlainFrame.accepted b).mp ⟨r,p⟩
    obtain ⟨len,_,bound⟩ := PlainFrame.cursor src
    refine ⟨_,x,cs,clip b n x.total bound,.inl ?_⟩
    obtain ⟨shape,frame,other⟩ := src
    refine ⟨shape,?_,other⟩
    rw [frame,List.length_append] at len
    rw [frame,Nat.add_right_cancel len,List.take_left,List.append_nil]
  · obtain ⟨v,n,h⟩ := (Consumed.boundary b).mp p
    have vb : Bytes v := fun i m => (Consumed.unchanged b n).1 i (List.mem_append_left _ m)
    obtain ⟨size,room⟩ := Consumed.cursor vb h t
    obtain ⟨cs,src,_⟩ := IndexedFrame.source vb h
    have head := clip b n v.length room
    rw [List.take_left,←size] at head
    exact ⟨v,x,cs,head,.inr src⟩

def admittedList (ps : List (List Nat)) := ∀ p ∈ ps, legal p

theorem bytes {ps : List (List Nat)} (h : admittedList ps) : Bytes ps.flatten := by
  intro i hi
  obtain ⟨p,m,n⟩ := List.mem_flatten.mp hi
  exact (h p m).1 i n

def cuts : List Consumed.Result → List Nat → List (List Nat)
  | [],_ => []
  | z::zs,s => s.take z.1.total :: cuts zs (s.drop z.1.total)

def blocks (bs : List Nat) := cuts (StreamCut.run bs).1 bs

theorem layout {bs : List Nat} (b : Bytes bs) :
    admittedList (blocks bs) ∧ (blocks bs).flatten ++ (StreamCut.run bs).2 = bs := by
  cases a : PlainFrame.next bs with
  | none => simp [blocks,StreamCut.stop a,cuts,admittedList]
  | some pair =>
    obtain ⟨z,s⟩ := pair
    obtain ⟨small,v⟩ := StreamCut.decrease b a
    obtain ⟨valid,eq⟩ := layout v
    have pos := (PlainFrame.position b a).2
    have step : blocks bs = bs.take z.1.total :: blocks s := by
      unfold blocks
      rw [StreamCut.step b a]
      simp only [cuts,←pos]
    rw [step,StreamCut.step b a]
    refine ⟨?_,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · exact extract b a
      · exact valid p h
    · simp only [List.flatten_cons,List.append_assoc,eq]
      rw [pos,List.take_append_drop]
termination_by bs.length

variable {ps qs : List (List Nat)}

theorem first (p : legal bs) (v : Bytes t) :
    blocks (bs ++ t) = bs :: blocks t ∧ (StreamCut.run (bs ++ t)).2 = (StreamCut.run t).2 := by
  obtain ⟨z,yes⟩ := admitted p
  have size := (PlainFrame.position p.1 yes).1
  rw [List.length_nil,Nat.add_zero] at size
  unfold blocks
  rw [StreamCut.complete p.1 yes v]
  simp only [cuts,size,List.take_left,List.drop_left,and_self]

theorem encoded (h : admittedList ps) (b : Bytes bs) :
    blocks (ps.flatten ++ bs) = ps ++ blocks bs ∧
    (StreamCut.run (ps.flatten ++ bs)).2 = (StreamCut.run bs).2 := by
  induction ps with
  | nil => simp
  | cons p more ih =>
    have rest : admittedList more := fun i m => h i (by simp [m])
    obtain ⟨ls,tail⟩ := ih rest
    obtain ⟨l,r⟩ := first (h p (by simp)) (StreamCut.appendBytes (bytes rest) b)
    simp only [List.flatten_cons,List.append_assoc,l,r,ls,tail,List.cons_append,and_self]

theorem inverse (h : admittedList ps) :
    blocks ps.flatten = ps ∧ (StreamCut.run ps.flatten).2 = [] := by
  have e : StreamCut.run [] = ([],[]) := StreamCut.stop rfl
  have k : blocks [] = [] := by simp [blocks,e,cuts]
  simpa [k,e] using encoded (bs:=[]) h (by simp [Bytes])

theorem unique (h : admittedList ps) (g : admittedList qs)
    (eq : ps.flatten = qs.flatten) : ps = qs := by
  rw [← (inverse h).1,eq,(inverse g).1]

theorem complete (b : Bytes bs) :
    (StreamCut.run bs).2 = [] ↔ ∃ ps, admittedList ps ∧ ps.flatten = bs := by
  constructor
  · intro h
    obtain ⟨good,eq⟩ := layout b
    rw [h,List.append_nil] at eq
    exact ⟨blocks bs,good,eq⟩
  · rintro ⟨ps,h,rfl⟩
    exact (inverse h).2

-- A complete byte prefix ends exactly between packets.
theorem boundary (h : admittedList ps) (split : ps.flatten = bs ++ t) :
    (StreamCut.run bs).2 = [] ↔ ∃ front back,
      ps = front ++ back ∧ bs = front.flatten ∧ t = back.flatten := by
  have data := bytes h
  rw [split] at data
  have a : Bytes bs := fun i m => data i (List.mem_append_left _ m)
  have b : Bytes t := fun i m => data i (List.mem_append_right _ m)
  constructor
  · intro done
    obtain ⟨start,ok,eq⟩ := (complete a).mp done
    rw [←eq] at split
    obtain ⟨one,two⟩ := inverse h
    rw [split,(encoded ok b).1] at one
    rw [split,(encoded ok b).2] at two
    have endEq := (layout b).2
    rw [two,List.append_nil] at endEq
    exact ⟨start,blocks t,one.symm,eq.symm,endEq.symm⟩
  · rintro ⟨front,back,rfl,rfl,rfl⟩
    exact (inverse (ps:=front) (fun i m => h i (List.mem_append_left _ m))).2

private def p := [181,238,156,114,1,1,2,2,0,6,0,0,2,0,1,1,0,0]
private def q := [181,238,156,114,161,1,2,2,0,6,0,0,9,13,2,0,1,1,0,0]
private def r := [181,238,156,114,25,1,1,1,1,2,0,0,0]
#guard blocks [] == []
#guard blocks (p ++ q ++ r) == [p,q,r]
#guard blocks (p ++ p ++ p) == [p,p,p]
#guard blocks (r ++ q.take 19) == [r]
#guard blocks (q ++ [0] ++ p) == [q]
#guard (StreamCut.run (q ++ r)).2 == []
#guard (StreamCut.run (q ++ [0])).2 == [0]

end Cells.SharedGraph.Multiple.PacketList
#print axioms Cells.SharedGraph.Multiple.PacketList.clip
#print axioms Cells.SharedGraph.Multiple.PacketList.admitted
#print axioms Cells.SharedGraph.Multiple.PacketList.extract
#print axioms Cells.SharedGraph.Multiple.PacketList.bytes
#print axioms Cells.SharedGraph.Multiple.PacketList.layout
#print axioms Cells.SharedGraph.Multiple.PacketList.first
#print axioms Cells.SharedGraph.Multiple.PacketList.encoded
#print axioms Cells.SharedGraph.Multiple.PacketList.inverse
#print axioms Cells.SharedGraph.Multiple.PacketList.unique
#print axioms Cells.SharedGraph.Multiple.PacketList.complete
#print axioms Cells.SharedGraph.Multiple.PacketList.boundary
