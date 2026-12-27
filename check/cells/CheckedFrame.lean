import Reencode

namespace Cells.SharedGraph.Multiple.CheckedFrame
open Inverse (Bytes)
open Reencode (Packet parse packet)
open Frame (checksum)

variable {bs raw t s : List Nat} {p : Packet}

-- Raise the checksum flag on a complete ordinary packet before computing the trailer.
def mark : List Nat → List Nat
  | a::b::c::d::f::rest => a::b::c::d::(f+64)::rest
  | _ => []

def lower : List Nat → Option (List Nat)
  | a::b::c::d::f::rest =>
    if f%128 ≥ 64 then some (a::b::c::d::(f-64)::rest) else none
  | _ => none

def wrap (xs : List Nat) := mark xs ++ checksum (mark xs)

def write (x : Packet) :=
  Layered.frame x.indexed true x.cache x.w x.z x.roots x.rows

-- Derive the cut from the plain reader. Compare against the original wire
-- prefix before normalization. The unread suffix is outside the checksum.
def readChecked (xs : List Nat) : Option (Packet × List Nat) := do
  let all ← lower xs
  let (y,rest) ← PlainFrame.next all
  if rest.take 4 = checksum (xs.take y.1.total) then
    let x ← parse (all.take y.1.total)
    return (x,rest.drop 4)
  else none

theorem wrote (x : Packet) : write x = wrap (Reencode.emit x) := by
  have f : Frame.flag x.indexed true x.w + x.cache.toNat*32 =
      Frame.flag x.indexed false x.w + x.cache.toNat*32 + 64 := by
    simp [Frame.flag];omega
  simp [write,wrap,Reencode.emit,Layered.frame,mark,f]

theorem header (h : PacketList.legal bs) :
    ∃ f xs, bs = 181::238::156::114::f::xs ∧ f < 256 ∧ f%128 < 64 := by
  obtain ⟨b,v,x,cs,n,src⟩ := h
  have clear : (v[4]?.getD 0)%128 < 64 := by
    rcases src with pl|ix
    · have w := pl.2.2.1.1.2.1
      rw [pl.2.1]
      simp [Layered.frame,Frame.flag];omega
    · have w := ix.2.2.1.1.2.1
      rw [ix.2.1]
      cases t : x.cache <;> simp [Layered.frame,Frame.flag] <;> omega
  unfold Consumed.normalize at n
  split at n
  · rename_i flag z xs
    obtain ⟨⟨_,_⟩,_,u⟩ := Option.bind_eq_some_iff.mp n
    obtain ⟨⟨_,_⟩,_,u⟩ := Option.bind_eq_some_iff.mp u
    obtain ⟨⟨_,_⟩,_,u⟩ := Option.bind_eq_some_iff.mp u
    dsimp only at u
    split at u
    · cases u
      refine ⟨flag,z::xs,rfl,b flag (by simp),?_⟩
      change Consumed.mask flag % 128 < 64 at clear
      unfold Consumed.mask at clear
      omega
    contradiction
  contradiction

theorem marked (h : PacketList.legal bs) (xs : List Nat) :
    lower (mark bs ++ xs) = some (bs ++ xs) ∧
    mark (bs ++ xs) = mark bs ++ xs ∧ (mark bs).length = bs.length ∧ Bytes (mark bs) := by
  have b := h.1
  obtain ⟨f,u,rfl,lt,c⟩ := header h
  have hi : (f+64)%128 ≥ 64 := by omega
  have small : f+64 < 256 := by omega
  simp [mark,lower,hi,small,Bytes] at b ⊢
  exact b.2

theorem trailer (xs : List Nat) : Bytes (checksum xs) ∧ (checksum xs).length = 4 := by
  unfold checksum
  refine ⟨?_,by simp [Frame.emitLength]⟩
  intro i m
  exact Wide.bytes _ _ i (List.mem_reverse.mp m)

theorem testTail (h : PacketList.legal bs) (b : Bytes t) (a : Reencode.parse bs = some p) :
    readChecked (mark bs ++ t) =
      if t.take 4 = checksum (mark bs) then some (p,t.drop 4) else none := by
  obtain ⟨y,ok⟩ := PacketList.admitted h
  have pos := (PlainFrame.position h.1 ok).1
  simp only [List.length_nil,Nat.add_zero] at pos
  obtain ⟨lo,_,len,_⟩ := marked h t
  have eq : (mark bs ++ t).take bs.length = mark bs := by rw [←len,List.take_left]
  simp [readChecked,lo,PlainFrame.stable h.1 ok b,pos,eq,a]

theorem accept (h : PacketList.legal bs) (b : Bytes t) (a : Reencode.parse bs = some p) :
    readChecked (wrap bs ++ t) = some (p,t) := by
  have c := trailer (mark bs)
  rw [wrap,List.append_assoc,testTail h (StreamCut.appendBytes c.1 b) a,←c.2,
    List.take_left,List.drop_left,ite_eq_left rfl]

theorem reject (h : PacketList.legal bs) (b : Bytes t) :
    readChecked (mark bs ++ t) = none ↔ t.take 4 ≠ checksum (mark bs) := by
  obtain ⟨p,a,_⟩ := Reencode.roundtrip h
  rw [testTail h b a]
  split <;> simp_all

theorem short (h : PacketList.legal bs) (b : Bytes t) (lt : t.length < 4) :
    readChecked (mark bs ++ t) = none := by
  apply (reject h b).mpr
  intro eq
  have len := congrArg List.length eq
  rw [List.length_take,(trailer _).2] at len
  omega

theorem lowered (b : Bytes bs) (lo : lower bs = some raw) : Bytes raw ∧ bs = mark raw := by
  unfold lower at lo
  split at lo
  · rename_i a b' c d f rest
    split at lo
    · cases lo
      have k : f-64+64 = f := by omega
      simp [Bytes,mark,k] at b ⊢
      obtain ⟨x,y,z,w,u,v⟩ := b
      exact ⟨x,y,z,w,by omega,v⟩
    contradiction
  contradiction

theorem exactWire (b : Bytes bs) : readChecked bs = some (p,t) ↔
    ∃ u, PacketList.legal u ∧ Reencode.parse u = some p ∧ bs = wrap u ++ t := by
  constructor
  · intro yes
    obtain ⟨all,lo,h⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨v,restore⟩ := lowered b lo
    obtain ⟨⟨y,r⟩,next,k⟩ := Option.bind_eq_some_iff.mp h
    let u := all.take y.1.total
    have good : PacketList.legal u := PacketList.extract v next
    have bytes := (StreamCut.decrease v next).2
    have eq : all = u ++ r := by
      rw [(PlainFrame.position v next).2]
      exact (List.take_append_drop _ _).symm
    obtain ⟨x,a,_⟩ := Reencode.roundtrip good
    rw [restore,eq,(marked good r).2.1,testTail good bytes a] at yes
    split at yes
    · rename_i pass
      cases yes
      refine ⟨u,good,a,?_⟩
      rw [restore,eq,(marked good r).2.1,wrap,←pass,List.append_assoc,List.take_append_drop]
    contradiction
  · rintro ⟨u,good,a,rfl⟩
    exact accept good (fun i m => b i (List.mem_append_right _ m)) a

theorem wireSize (h : PacketList.legal bs) :
    Bytes (wrap bs) ∧ (wrap bs).length = bs.length + 4 := by
  obtain ⟨_,_,len,v⟩ := marked h []
  obtain ⟨bytes,size⟩ := trailer (mark bs)
  exact ⟨StreamCut.appendBytes v bytes,by rw [wrap,List.length_append,len,size]⟩

theorem resume (b : Bytes bs) (m : Bytes s) (ok : readChecked bs = some (p,t)) :
    readChecked (bs ++ s) = some (p,t ++ s) := by
  obtain ⟨u,h,a,rfl⟩ := (exactWire b).mp ok
  rw [List.append_assoc]
  exact accept h (StreamCut.appendBytes (fun i e => b i (List.mem_append_right _ e)) m) a

theorem strictCut (h : PacketList.legal bs) (k : Nat) (lt : k < (wrap bs).length) :
    readChecked ((wrap bs).take k) = none := by
  obtain ⟨p,a,_⟩ := Reencode.roundtrip h
  have bytes := (wireSize h).1
  have complete : readChecked (wrap bs) = some (p,[]) := by
    simpa using accept h (t:=[]) (by simp [Bytes]) a
  cases q : readChecked ((wrap bs).take k) with
  | none => rfl
  | some value =>
    obtain ⟨x,r⟩ := value
    have part : Bytes ((wrap bs).take k) := fun i m => bytes i (List.mem_of_mem_take m)
    have more := resume part (Inverse.dropBytes bytes k) q
    rw [List.take_append_drop,complete] at more
    have eq := congrArg List.length (Prod.mk.inj (Option.some.inj more)).2
    rw [List.length_nil,List.length_append,List.length_drop] at eq
    omega

theorem canonical (h : PacketList.legal bs) (a : Reencode.parse bs = some p) :
    write p = wrap (Reencode.packet bs) ∧ Consumed.normalize bs = some (Reencode.emit p) := by
  have n := Reencode.packed h
  simp [wrote,Reencode.packet,a] at n ⊢
  exact n

theorem roundtrip (b : Bytes bs) (ok : readChecked bs = some (p,t)) :
    Bytes (write p ++ t) ∧ (write p ++ t).length = bs.length ∧
    readChecked (write p ++ t) = some (p,t) := by
  obtain ⟨u,h,a,rfl⟩ := (exactWire b).mp ok
  have tail : Bytes t := fun i m => b i (List.mem_append_right _ m)
  have good := (Reencode.preserved h).1
  rw [(canonical h a).1]
  refine ⟨StreamCut.appendBytes (wireSize good).1 tail,?_,accept good tail ((Reencode.graph h).trans a)⟩
  rw [List.length_append,List.length_append,(wireSize good).2,(wireSize h).2,
    (Reencode.preserved h).2.1]

private def plain := [181,238,156,114,1,1,2,2,0,6,0,0,2,0,1,1,0,0]
private def indexed := [181,238,156,114,161,1,2,2,0,6,0,0,9,13,2,0,1,1,0,0]
private def aliasPlain := [181,238,156,114,25,1,2,2,2,6,0,0,2,0,1,1,0,0]
private def aliasIndex := [181,238,156,114,177,1,2,2,1,6,0,0,9,13,2,0,1,1,0,0]
private def sample (xs : List Nat) :=
  (readChecked xs).map fun (x,r) => (write x,r)
#guard sample (wrap aliasPlain) == some (wrap plain,[])
#guard sample (wrap aliasIndex ++ wrap plain) == some (wrap indexed,wrap plain)
#guard sample (wrap indexed ++ [0]) == some (wrap indexed,[0])
#guard sample (mark aliasPlain ++ checksum (mark plain)) == none
#guard sample (mark indexed ++ [0,0,0,0]) == none
#guard sample ((wrap plain).take 21) == none
#guard sample plain == none
#guard sample [] == none
end Cells.SharedGraph.Multiple.CheckedFrame

#print axioms Cells.SharedGraph.Multiple.CheckedFrame.wrote
#print axioms Cells.SharedGraph.Multiple.CheckedFrame.header
#print axioms Cells.SharedGraph.Multiple.CheckedFrame.marked
#print axioms Cells.SharedGraph.Multiple.CheckedFrame.trailer
#print axioms Cells.SharedGraph.Multiple.CheckedFrame.testTail
#print axioms Cells.SharedGraph.Multiple.CheckedFrame.accept
#print axioms Cells.SharedGraph.Multiple.CheckedFrame.reject
#print axioms Cells.SharedGraph.Multiple.CheckedFrame.short
#print axioms Cells.SharedGraph.Multiple.CheckedFrame.lowered
#print axioms Cells.SharedGraph.Multiple.CheckedFrame.exactWire
#print axioms Cells.SharedGraph.Multiple.CheckedFrame.wireSize
#print axioms Cells.SharedGraph.Multiple.CheckedFrame.resume
#print axioms Cells.SharedGraph.Multiple.CheckedFrame.strictCut
#print axioms Cells.SharedGraph.Multiple.CheckedFrame.canonical
#print axioms Cells.SharedGraph.Multiple.CheckedFrame.roundtrip
