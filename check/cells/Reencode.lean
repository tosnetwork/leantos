import PacketList
import Reachable

namespace Cells.SharedGraph.Multiple.Reencode
open Inverse (Bytes)
open Consumed (normalize mask front)
open PacketList (admittedList)
open Prefixes (Fields)
open Layered (Item)

variable {bs raw t : List Nat} {ps : List (List Nat)} {y : Consumed.Result}

theorem fixed (b : Bytes bs) (ok : normalize bs = some raw) :
    normalize raw = some raw := by
  unfold normalize at ok
  split at ok
  · rename_i flag z xs
    obtain ⟨⟨n,s⟩,pn,p⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨r,q⟩,pr,h⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨⟨a,v⟩,pa,j⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at j
    split at j
    · cases j
      have input : Bytes xs := Inverse.dropBytes b 6
      obtain ⟨cn,_,ds⟩ := Inverse.wordRead input pn
      obtain ⟨cr,_,dt⟩ := Inverse.wordRead ds pr
      obtain ⟨ca,_,_⟩ := Inverse.wordRead dt pa
      have low : mask flag % 8 = flag % 8 := by unfold mask;omega
      have high : mask (mask flag) = mask flag := by unfold mask;omega
      have cz : 0 < 256^(flag%8) := by omega
      simp [front,normalize,low,high,Wide.word _ _ cn,Wide.word _ _ cr,Wide.word _ _ cz]
    contradiction
  contradiction

theorem reread (b : Bytes bs) (ok : normalize bs = some raw)
    (a : PlainFrame.next bs = some (y,[])) :
    PlainFrame.next raw = some (y,[]) := by
  have valid := (Consumed.unchanged b ok).1
  have same := fixed b ok
  rw [PlainFrame.result valid]
  rcases (PlainFrame.result b).mp a with h|h
  · left
    simpa [PlainFrame.read,ok,same] using h
  · right
    obtain ⟨v,n,i⟩ := (Consumed.boundary b).mp h
    rw [List.append_nil,ok] at n
    cases n
    exact (Consumed.boundary valid).mpr ⟨raw,by simpa using same,i⟩

structure Packet where
  indexed : Bool
  cache : Bool
  w : Nat
  z : Nat
  roots : List Nat
  rows : List Item

def emit (p : Packet) :=
  Layered.frame p.indexed false p.cache p.w p.z p.roots p.rows

-- Decode a whole physical packet. Preserve widths, row order and repeated roots.
def parse (s : List Nat) : Option Packet := do
  let ((x,_),[]) ← PlainFrame.next s | none
  let (rs,cs) ← Reachable.recover s x
  return ⟨x.idx,x.cache,x.w,x.z,rs,cs⟩

theorem roundtrip (h : PacketList.legal bs) :
    ∃ p, parse bs = some p ∧ normalize bs = some (emit p) := by
  obtain ⟨⟨x,r⟩,a⟩ := PacketList.admitted h
  have b := h.1
  have size := (PlainFrame.position b a).1
  simp only [List.length_nil,Nat.add_zero] at size
  rcases (PlainFrame.result b).mp a with f|f
  · obtain ⟨v,cs,n,shape,frame,_,_,fit,_⟩ := (PlainFrame.accepted b).mp ⟨r,f⟩
    rw [List.append_nil] at frame
    have md : x.idx = false := congrArg Fields.idx shape
    have c : x.cache = false := congrArg Fields.cache shape
    have len := (Consumed.unchanged b n).2.1
    refine ⟨⟨false,false,x.w,x.z,x.roots,cs⟩,?_,by rw [n,frame]; rfl⟩
    have get : Reachable.recover bs x = some (x.roots,cs) := by
      rw [Reachable.recover,n,md,c,size,←len,Option.getD_some,List.take_length,frame]
      exact Layered.roundtrip _ _ _ _ _ _ _ fit
    simp [parse,a,get,md,c]
  · obtain ⟨v,n,i⟩ := (Consumed.boundary b).mp f
    rw [List.append_nil] at n
    obtain ⟨valid,len,_⟩ := Consumed.unchanged b n
    obtain ⟨cs,⟨shape,frame,_,_,fit,_⟩,_⟩ := IndexedFrame.source valid i
    have md : x.idx = true := congrArg Fields.idx shape
    refine ⟨⟨true,x.cache,x.w,x.z,x.roots,cs⟩,?_,by rw [n,frame]; rfl⟩
    have get : Reachable.recover bs x = some (x.roots,cs) := by
      rw [Reachable.recover,n,md,size,←len,Option.getD_some,List.take_length,frame]
      exact Layered.roundtrip _ _ _ _ _ _ _ fit
    simp [parse,a,get,md]

def packet (bs : List Nat) := ((parse bs).map emit).getD []

theorem packed (h : PacketList.legal bs) : normalize bs = some (packet bs) := by
  obtain ⟨p,a,n⟩ := roundtrip h
  simp [packet,a,n]

theorem graph (h : PacketList.legal bs) : parse (packet bs) = parse bs := by
  obtain ⟨y,a⟩ := PacketList.admitted h
  have n := packed h
  have u := reread h.1 n a
  have v := fixed h.1 n
  simp [parse,a,u,Reachable.recover,n,v]

theorem same (h : PacketList.legal bs) (g : PacketList.legal t) :
    parse bs = parse t ↔ normalize bs = normalize t := by
  constructor
  · intro eq
    rw [packed h,packed g,packet,packet,eq]
  · intro eq
    rw [packed h,packed g] at eq
    rw [← graph h,← graph g,Option.some.inj eq]

theorem preserved (h : PacketList.legal bs) :
    PacketList.legal (packet bs) ∧ (packet bs).length = bs.length ∧
    packet (packet bs) = packet bs := by
  have n := packed h
  obtain ⟨b,len,_⟩ := Consumed.unchanged h.1 n
  have self := fixed h.1 n
  have idem : packet (packet bs) = packet bs := by
    change ((parse (packet bs)).map emit).getD [] = _
    rw [graph h]
    rfl
  obtain ⟨_,v,x,cs,p,src⟩ := h
  rw [n] at p
  cases p
  exact ⟨⟨b,_,x,cs,self,src⟩,len,idem⟩

theorem allLegal (h : admittedList ps) : admittedList (ps.map packet) := by
  intro q m
  obtain ⟨p,a,rfl⟩ := List.mem_map.mp m
  exact (preserved (h p a)).1

theorem sequence (h : admittedList ps) (b : Bytes bs) :
    StreamCut.run ((ps.map packet).flatten ++ bs) = StreamCut.run (ps.flatten ++ bs) := by
  induction ps with
  | nil => rfl
  | cons p more ih =>
    have ok := h p (by simp)
    have good : admittedList more := fun i hi => h i (by simp [hi])
    obtain ⟨z,a⟩ := PacketList.admitted ok
    have r := reread ok.1 (packed ok) a
    have before := StreamCut.appendBytes (PacketList.bytes good) b
    have after := StreamCut.appendBytes (PacketList.bytes (allLegal good)) b
    simp only [List.map_cons,List.flatten_cons,List.append_assoc,
      StreamCut.complete ok.1 a before,StreamCut.complete (preserved ok).1.1 r after,ih good]

-- Re-encode complete packets only and preserve the entire residual suffix.
def stream (s : List Nat) :=
  ((PacketList.blocks s).map packet).flatten ++ (StreamCut.run s).2

theorem reports (b : Bytes bs) : StreamCut.run (stream bs) = StreamCut.run bs := by
  obtain ⟨good,whole⟩ := PacketList.layout b
  rw [stream,sequence good (StreamCut.maximal b).1,whole]

theorem pieces (b : Bytes bs) :
    PacketList.blocks (stream bs) = (PacketList.blocks bs).map packet := by
  have part := (PacketList.layout b).1
  have tail := StreamCut.maximal b
  have nil : PacketList.blocks (StreamCut.run bs).2 = [] := by
    simp [PacketList.blocks,StreamCut.stop tail.2.1,PacketList.cuts]
  rw [stream,(PacketList.encoded (allLegal part) tail.1).1,nil,List.append_nil]

theorem stable (b : Bytes bs) :
    Bytes (stream bs) ∧ (stream bs).length = bs.length ∧ stream (stream bs) = stream bs := by
  have good := (PacketList.layout b).1
  have valid := StreamCut.appendBytes (PacketList.bytes (allLegal good)) (StreamCut.maximal b).1
  refine ⟨valid,?_,?_⟩
  · have len := (StreamCut.maximal valid).2.2.1
    change StreamCut.used (StreamCut.run (stream bs)).1 + (StreamCut.run (stream bs)).2.length = (stream bs).length at len
    rw [reports b] at len
    exact len.symm.trans (StreamCut.maximal b).2.2.1
  · have idem : ((PacketList.blocks bs).map packet).map packet = (PacketList.blocks bs).map packet := by
      rw [List.map_map]
      exact List.map_congr_left (fun p m => (preserved (good p m)).2.2)
    rw [stream,pieces b,reports b,idem]
    rfl

private def p := [181,238,156,114,1,1,2,2,0,6,0,0,2,0,1,1,0,0]
private def q := [181,238,156,114,161,1,2,2,0,6,0,0,9,13,2,0,1,1,0,0]
private def pp := [181,238,156,114,25,1,2,2,2,6,0,0,2,0,1,1,0,0]
private def qq := [181,238,156,114,177,1,2,2,1,6,0,0,9,13,2,0,1,1,0,0]
#guard packet pp == p
#guard packet qq == q
#guard stream (pp ++ qq ++ pp) == p ++ q ++ p
#guard stream (qq ++ pp.take 17) == q ++ pp.take 17
#guard stream (pp ++ [0] ++ qq) == p ++ [0] ++ qq
#guard stream (q ++ p) == q ++ p
#guard stream [] == []
#guard (parse (q ++ p)).isNone
end Cells.SharedGraph.Multiple.Reencode

#print axioms Cells.SharedGraph.Multiple.Reencode.fixed
#print axioms Cells.SharedGraph.Multiple.Reencode.reread
#print axioms Cells.SharedGraph.Multiple.Reencode.roundtrip
#print axioms Cells.SharedGraph.Multiple.Reencode.packed
#print axioms Cells.SharedGraph.Multiple.Reencode.graph
#print axioms Cells.SharedGraph.Multiple.Reencode.same
#print axioms Cells.SharedGraph.Multiple.Reencode.preserved
#print axioms Cells.SharedGraph.Multiple.Reencode.allLegal
#print axioms Cells.SharedGraph.Multiple.Reencode.sequence
#print axioms Cells.SharedGraph.Multiple.Reencode.reports
#print axioms Cells.SharedGraph.Multiple.Reencode.pieces
#print axioms Cells.SharedGraph.Multiple.Reencode.stable
