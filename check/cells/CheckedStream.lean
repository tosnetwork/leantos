import CheckedFrame
namespace Cells.SharedGraph.Multiple.CheckedStream
open Inverse (Bytes)
open Reencode (Packet)
open CheckedFrame

def takeFrames : Nat → List Nat → Option (List Packet × List Nat)
  | 0,bs => some ([],bs)
  | n+1,bs => do
    let (p,t) ← readChecked bs
    let (ps,r) ← takeFrames n t
    return (p::ps,r)

def enc : List Packet → List Nat
  | [] => []
  | p::ps => write p ++ enc ps

inductive Wires : List Nat → List Packet → List Nat → Prop
  | done (t) : Wires t [] t
  | more {u p bs ps t} : PacketList.legal u → Reencode.parse u = some p →
      Wires bs ps t → Wires (wrap u ++ bs) (p::ps) t

variable {bs t s : List Nat} {n : Nat} {ps : List Packet}

theorem tailBytes (b : Bytes bs) {p : Packet} (h : readChecked bs = some (p,t)) :
    Bytes t := by
  obtain ⟨u,_,_,rfl⟩ := (exactWire b).mp h
  exact fun i e => b i (List.mem_append_right _ e)

theorem step {k : Nat} :
    takeFrames (k+1) bs = some (ps,t) ↔
    ∃ p r qs, readChecked bs = some (p,r) ∧ takeFrames k r = some (qs,t) ∧ ps = p::qs := by
  rw [takeFrames]
  constructor
  · intro h
    obtain ⟨⟨p,r⟩,a,w⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨qs,v⟩,c,d⟩ := Option.bind_eq_some_iff.mp w
    change some (p::qs,v) = some (ps,t) at d
    cases d
    exact ⟨p,r,qs,a,c,rfl⟩
  · rintro ⟨p,r,qs,a,c,rfl⟩
    simp [a,c]

theorem sound (b : Bytes bs) (ok : takeFrames n bs = some (ps,t)) :
    ps.length = n ∧ Wires bs ps t := by
  induction n generalizing bs ps with
  | zero =>
    simp [takeFrames] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨rfl,.done _⟩
  | succ n ih =>
    obtain ⟨p,r,qs,a,c,rfl⟩ := step.mp ok
    obtain ⟨l,w⟩ := ih (tailBytes b a) c
    obtain ⟨u,h,g,rfl⟩ := (exactWire b).mp a
    exact ⟨by simp [l],.more h g w⟩

theorem complete (w : Wires bs ps t) (b : Bytes bs) :
    takeFrames ps.length bs = some (ps,t) := by
  induction w with
  | done => rfl
  | @more u p r qs t h a _ ih =>
    have e := (exactWire b).mpr (show ∃ v, PacketList.legal v ∧ Reencode.parse v = some p ∧ wrap u ++ r = wrap v ++ r from ⟨u,h,a,rfl⟩)
    exact step.mpr ⟨p,r,qs,e,ih (tailBytes b e),rfl⟩

theorem exact (b : Bytes bs) :
    takeFrames n bs = some (ps,t) ↔ ps.length = n ∧ Wires bs ps t := by
  refine ⟨sound b,?_⟩
  rintro ⟨rfl,w⟩
  exact complete w b

theorem extend (b : Bytes bs) (m : Bytes s) (ok : takeFrames n bs = some (ps,t)) :
    takeFrames n (bs ++ s) = some (ps,t ++ s) := by
  induction n generalizing bs ps with
  | zero => simp [takeFrames] at ok; simp [takeFrames,ok]
  | succ n ih =>
    obtain ⟨p,r,qs,a,c,rfl⟩ := step.mp ok
    exact step.mpr ⟨p,r ++ s,qs,resume b m a,ih (tailBytes b a) c,rfl⟩

theorem encoded (b : Bytes bs) (ok : takeFrames n bs = some (ps,t)) :
    Bytes (enc ps ++ t) ∧ (enc ps ++ t).length = bs.length ∧
    takeFrames n (enc ps ++ t) = some (ps,t) := by
  induction n generalizing bs ps with
  | zero =>
    simp [takeFrames] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨b,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨p,r,qs,a,c,rfl⟩ := step.mp ok
    obtain ⟨bytes,len,got⟩ := ih (tailBytes b a) c
    obtain ⟨u,h,g,rfl⟩ := (exactWire b).mp a
    have one : readChecked (wrap u) = some (p,[]) :=
      (exactWire (wireSize h).1).mpr ⟨u,h,g,by simp⟩
    obtain ⟨bw,lw,ow⟩ := CheckedFrame.roundtrip (wireSize h).1 one
    simp only [List.append_nil] at bw lw ow
    have ahead := resume bw bytes ow
    rw [enc,List.append_assoc]
    exact ⟨StreamCut.appendBytes bw bytes, by simp only [List.length_append] at len ⊢; omega,
      step.mpr ⟨p,enc qs ++ t,qs,ahead,got,rfl⟩⟩

def rewrite (k : Nat) (xs : List Nat) : List Nat :=
  match takeFrames k xs with
  | none => xs
  | some (ys,r) => enc ys ++ r

theorem preserve (n : Nat) (b : Bytes bs) :
    Bytes (rewrite n bs) ∧ (rewrite n bs).length = bs.length ∧
    takeFrames n (rewrite n bs) = takeFrames n bs := by
  unfold rewrite
  cases h : takeFrames n bs with
  | none => exact ⟨b,rfl,h⟩
  | some v =>
    rcases v with ⟨ys,r⟩
    exact encoded b h

theorem stable (n : Nat) (b : Bytes bs) :
    rewrite n (rewrite n bs) = rewrite n bs := by
  have h := (preserve n b).2.2
  unfold rewrite at *
  rw [h]
  cases e : takeFrames n bs <;> rfl

theorem splitAt (k m : Nat) :
    takeFrames (k+m) bs = some (ps,t) ↔
    ∃ l r u, takeFrames k bs = some (l,u) ∧ takeFrames m u = some (r,t) ∧ ps = l ++ r := by
  induction k generalizing bs ps with
  | zero =>
    simp [takeFrames]
    constructor
    · intro h; exact ⟨[],ps,bs,⟨rfl,rfl⟩,h,rfl⟩
    · rintro ⟨l,r,u,⟨rfl,rfl⟩,h,rfl⟩; exact h
  | succ k ih =>
    rw [Nat.succ_add,step]
    constructor
    · rintro ⟨p,v,ys,a,c,rfl⟩
      obtain ⟨l,r,u,x,y,rfl⟩ := ih.mp c
      exact ⟨p::l,r,u,step.mpr ⟨p,v,l,a,x,rfl⟩,y,rfl⟩
    · rintro ⟨l,r,u,x,y,rfl⟩
      obtain ⟨p,v,ys,a,c,rfl⟩ := step.mp x
      exact ⟨p,v,ys ++ r,a,ih.mpr ⟨ys,r,u,c,y,rfl⟩,rfl⟩

-- A noncanonical first frame followed by a complete or partial indexed frame.
private def original := wrap [181,238,156,114,25,1,2,2,2,6,0,0,2,0,1,1,0,0]
private def normalized := wrap [181,238,156,114,1,1,2,2,0,6,0,0,2,0,1,1,0,0]
private def indexedFrame := wrap [181,238,156,114,161,1,2,2,0,6,0,0,9,13,2,0,1,1,0,0]
private def partialInput := original ++ indexedFrame.dropLast
private def two := original ++ indexedFrame ++ [254,253]

#guard rewrite 0 two == two
#guard rewrite 1 partialInput == normalized ++ indexedFrame.dropLast
#guard (takeFrames 2 partialInput).isNone
#guard rewrite 2 partialInput == partialInput
#guard rewrite 2 two == normalized ++ indexedFrame ++ [254,253]
#guard (takeFrames 2 two).map (fun (ps,t) => (ps.length,t)) == some (2,[254,253])
#guard (takeFrames 3 two).isNone

end Cells.SharedGraph.Multiple.CheckedStream
#print axioms Cells.SharedGraph.Multiple.CheckedStream.tailBytes
#print axioms Cells.SharedGraph.Multiple.CheckedStream.step
#print axioms Cells.SharedGraph.Multiple.CheckedStream.sound
#print axioms Cells.SharedGraph.Multiple.CheckedStream.complete
#print axioms Cells.SharedGraph.Multiple.CheckedStream.exact
#print axioms Cells.SharedGraph.Multiple.CheckedStream.extend
#print axioms Cells.SharedGraph.Multiple.CheckedStream.encoded
#print axioms Cells.SharedGraph.Multiple.CheckedStream.preserve
#print axioms Cells.SharedGraph.Multiple.CheckedStream.stable
#print axioms Cells.SharedGraph.Multiple.CheckedStream.splitAt
