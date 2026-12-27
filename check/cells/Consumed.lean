import IndexedFrame

namespace Cells.SharedGraph.Multiple.Consumed
open Prefixes (Fields parseGeneric)
open Wide (consume emit)

-- The unmodified suffix begins at the data length word. Preserve its
-- position and all bytes beyond it, even for an incomplete second frame.
def front (b z w n r a : Nat) :=
  [181,238,156,114,b,z] ++ (emit w n ++ (emit w r ++ emit w a))

def mask (b : Nat) := b/32*32 + b%8

def normalize : List Nat → Option (List Nat)
  | 181::238::156::114::b::z::xs => do
    let w := b%8
    let (n,s) ← consume w xs
    let (r,t) ← consume w s
    let (a,u) ← consume w t
    if a ≤ n then some (front (mask b) z w n r 0 ++ u) else none
  | _ => none

abbrev Result := Fields × List Nat × List UInt32

def first (raw : List Nat) : Option Result := do
  let (x,_) ← parseGeneric raw
  let y ← IndexedFrame.read (raw.take x.total)
  if x.total = y.1.total ∧ x.total ≤ raw.length then some y else none

def read (bs : List Nat) := do
  let raw ← normalize bs
  let y ← first raw
  return (y,bs.drop y.1.total)

variable {bs raw tail rest : List Nat} {y : Result} {w z n r a : Nat}

theorem reserved (k : Nat) (cache : Bool) (width : w ≤ 4) (small : k < 4) :
    let b := Prefixes.flags true false cache w + k*8
    b < 256 ∧ b%8 = w ∧ mask b = Prefixes.flags true false cache w := by
  cases cache <;> simp [mask,Prefixes.flags,Frame.flag] <;> omega

theorem variants (k : Nat) (cache : Bool) (width : w ≤ 4) (small : k < 4)
    (cells : n < 256^w) (roots : r < 256^w) (absent : a < 256^w) :
    let b := Prefixes.flags true false cache w
    normalize (front (b+k*8) z w n r a ++ tail) =
      if a ≤ n then some (front b z w n r 0 ++ tail) else none := by
  obtain ⟨_,lo,hi⟩ := reserved k cache width small
  simp [front,normalize,lo,hi,Wide.word _ _ cells,Wide.word _ _ roots,Wide.word _ _ absent]

theorem unchanged (bytes : Inverse.Bytes bs) (ok : normalize bs = some raw) :
    Inverse.Bytes raw ∧ raw.length = bs.length ∧
    (∀ k, 6+3*((raw[4]?.getD 0)%8) ≤ k → raw.drop k = bs.drop k) ∧
    ∀ more, normalize (bs ++ more) = some (raw ++ more) := by
  unfold normalize at ok
  split at ok
  · rename_i b z xs
    obtain ⟨⟨n,s⟩,pn,p⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨r,t⟩,pr,q⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨⟨a,u⟩,pa,h⟩ := Option.bind_eq_some_iff.mp q
    dsimp only at h
    split at h
    · rename_i le
      cases h
      have input : Inverse.Bytes xs := Inverse.dropBytes bytes 6
      obtain ⟨_,eqn,ds⟩ := Inverse.wordRead input pn
      obtain ⟨_,eqr,dt⟩ := Inverse.wordRead ds pr
      obtain ⟨_,eqa,du⟩ := Inverse.wordRead dt pa
      refine ⟨?_,?_,?_,?_⟩
      · have bb : b < 256 := bytes b (by simp)
        have bz : z < 256 := bytes z (by simp)
        have bm : mask b < 256 := by unfold mask;omega
        simp [Inverse.Bytes,front,bz,bm]
        rintro i (m|m|m|m)
        · exact Wide.bytes _ _ i m
        · exact Wide.bytes _ _ i m
        · exact Wide.bytes _ _ i m
        · exact du i m
      · simp [eqn,eqr,eqa,front,Frame.emitLength]
      · intro k bound
        have low : mask b % 8 = b % 8 := by unfold mask;omega
        change 6+3*(mask b % 8) ≤ k at bound
        rw [low] at bound
        rw [eqn,eqr,eqa]
        have right : front b z (b%8) n r a ++ u =
            181::238::156::114::b::z::(emit (b%8) n ++ (emit (b%8) r ++ (emit (b%8) a ++ u))) := by
          simp [front]
        have strip (c q : Nat) : (front c z (b%8) n r q ++ u).drop k =
            u.drop (k - (6+3*(b%8))) := by
          have len : (front c z (b%8) n r q).length = 6+3*(b%8) := by
            simp [front,Frame.emitLength];omega
          rw [List.drop_append,List.drop_eq_nil_of_le (by rw [len];exact bound),len,List.nil_append]
        rw [←right,strip,strip]
      · intro more
        simp [normalize,Prefixes.nextWord input pn,Prefixes.nextWord ds pr,
          Prefixes.nextWord dt pa,le]
    contradiction
  contradiction

theorem split (bytes : Inverse.Bytes raw) :
    first raw = some y ↔
      ∃ chunk more, raw = chunk ++ more ∧ IndexedFrame.read chunk = some y := by
  obtain ⟨x,r⟩ := y
  constructor
  · intro yes
    obtain ⟨⟨v,t⟩,_,p⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨h,q,f⟩ := Option.bind_eq_some_iff.mp p
    split at f
    · cases f
      exact ⟨_,_,(List.take_append_drop v.total raw).symm,q⟩
    contradiction
  · rintro ⟨chunk,more,rfl,yes⟩
    have data : Inverse.Bytes chunk := fun i m => bytes i (by simp [m])
    obtain ⟨cs,⟨shape,frame,_,_,fit,_⟩,_⟩ := IndexedFrame.source data yes
    obtain ⟨rest,p,_⟩ := Prefixes.generic (idx:=true) (crc:=false) (cache:=x.cache)
      (tail:=more) fit
    rw [←shape,←frame] at p
    have total := Prefixes.size (idx:=true) (crc:=false) (cache:=x.cache)
      (w:=x.w) (z:=x.z) (rs:=x.roots) (items:=cs)
    change _ = (Prefixes.fields true false x.cache x.w x.z x.roots cs).total at total
    rw [←shape,←frame] at total
    simp [first,p,←total,yes]

theorem cursor (bytes : Inverse.Bytes raw) (yes : IndexedFrame.read raw = some y)
    (suffix : List Nat) :
    y.1.total = raw.length ∧ 6+3*(((raw ++ suffix)[4]?.getD 0)%8) ≤ raw.length := by
  obtain ⟨x,r⟩ := y
  obtain ⟨cs,⟨shape,frame,cpp,_,_,_⟩,_⟩ := IndexedFrame.source bytes yes
  have len := Prefixes.size (idx:=true) (crc:=false) (cache:=x.cache)
    (w:=x.w) (z:=x.z) (rs:=x.roots) (items:=cs)
  change _ = (Prefixes.fields true false x.cache x.w x.z x.roots cs).total at len
  rw [←shape,←frame] at len
  refine ⟨len.symm,?_⟩
  have width : ((raw ++ suffix)[4]?.getD 0)%8 = x.w := by
    rw [frame]
    exact (Prefixes.masks (idx:=true) (crc:=false) (cache:=x.cache) cpp.1.2.1).1
  rw [width,len]
  unfold Fields.total Fields.cursor
  omega

theorem boundary (bytes : Inverse.Bytes bs) :
    read bs = some (y,tail) ↔ ∃ chunk, normalize bs = some (chunk ++ tail) ∧
      IndexedFrame.read chunk = some y := by
  constructor
  · intro ok
    obtain ⟨norm,p,q⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,yes,h⟩ := Option.bind_eq_some_iff.mp q
    cases h
    obtain ⟨data,_,same,_⟩ := unchanged bytes p
    obtain ⟨chunk,more,rfl,exactRead⟩ := (split data).mp yes
    have valid : Inverse.Bytes chunk := fun i m => data i (by simp [m])
    obtain ⟨size,lower⟩ := cursor valid exactRead more
    refine ⟨chunk,?_,exactRead⟩
    rw [size,←same _ lower,List.drop_left]
    exact p
  · rintro ⟨chunk,p,yes⟩
    obtain ⟨data,_,same,_⟩ := unchanged bytes p
    have valid : Inverse.Bytes chunk := fun i m => data i (by simp [m])
    obtain ⟨size,lower⟩ := cursor valid yes tail
    have head := (split (y:=y) data).mpr ⟨chunk,tail,rfl,yes⟩
    simp [read,p,head,size,←same _ lower]

theorem consumed (bytes : Inverse.Bytes bs) (yes : read bs = some (y,tail)) :
    y.1.total + tail.length = bs.length ∧ tail = bs.drop y.1.total ∧
    ∃ cs, IndexedFrame.Source y.1 cs ((normalize bs).getD [] |>.take y.1.total) ∧
      IndexedFrame.Report y.1 cs y.2 := by
  obtain ⟨chunk,p,q⟩ := (boundary bytes).mp yes
  obtain ⟨data,len,same,_⟩ := unchanged bytes p
  have valid : Inverse.Bytes chunk := fun i m => data i (by simp [m])
  obtain ⟨size,lower⟩ := cursor valid q tail
  rw [size,←same _ lower,List.drop_left,p]
  simp only [Option.getD_some,List.take_left]
  refine ⟨by simpa using len,trivial,?_⟩
  exact IndexedFrame.source valid q

theorem extend (bytes : Inverse.Bytes bs) (yes : read bs = some (y,tail))
    (extra : Inverse.Bytes rest) : read (bs ++ rest) = some (y,tail ++ rest) := by
  obtain ⟨chunk,p,q⟩ := (boundary bytes).mp yes
  have data : Inverse.Bytes (bs ++ rest) := by
    intro i m
    exact (List.mem_append.mp m).elim (bytes i) (extra i)
  refine (boundary data).mpr ⟨chunk,?_,q⟩
  rw [←List.append_assoc]
  exact (unchanged bytes p).2.2.2 rest

theorem partialFrame (bytes : Inverse.Bytes bs) (yes : read bs = some (y,[]))
    (k : Nat) (short : k < bs.length) : read (bs.take k) = none := by
  cases e : read (bs.take k) with
  | none => rfl
  | some pair =>
    obtain ⟨x,r⟩ := pair
    have cut : Inverse.Bytes (bs.take k) := fun i m => bytes i (List.mem_of_mem_take m)
    have eq := extend cut e (Inverse.dropBytes bytes k)
    rw [List.take_append_drop,yes] at eq
    simp at eq
    exact False.elim (Nat.not_le.mpr short eq.2.2)

theorem pair (bytes : Inverse.Bytes bs) (yes : read bs = some (y,[]))
    (more : Inverse.Bytes rest) (next : read rest = some (x,[]))
    (k : Nat) (short : k < rest.length) :
    read (bs ++ rest.take k) = some (y,rest.take k) ∧ read (rest.take k) = none ∧
    read ((bs ++ rest.take k) ++ rest.drop k) = some (y,rest) ∧
    read (rest.take k ++ rest.drop k) = some (x,[]) := by
  have cut : Inverse.Bytes (rest.take k) := fun i m => more i (List.mem_of_mem_take m)
  simp only [List.append_assoc,List.take_append_drop]
  exact ⟨extend bytes yes cut,partialFrame more next k short,extend bytes yes more,next⟩

-- Change only the two reserved bits and the absent count of a complete
-- canonical frame. No changes to row descriptors are implied.
theorem altered (k : Nat) (cache : Bool) (width : w ≤ 4) (small : k < 4)
    (cells : n < 256^w) (roots : r < 256^w) (absent : a < 256^w)
    (size : z < 256) (data : Inverse.Bytes rest) (extra : Inverse.Bytes tail)
    (yes : IndexedFrame.read (front (Prefixes.flags true false cache w) z w n r 0 ++ rest) =
      some y) :
    let b := Prefixes.flags true false cache w + k*8
    read (front b z w n r a ++ (rest ++ tail)) =
      if a ≤ n then some (y,tail) else none := by
  intro b
  have eq := variants (tail:=rest ++ tail) (z:=z) k cache width small cells roots absent
  dsimp only at eq
  by_cases good : a ≤ n
  · rw [ite_eq_left good] at eq ⊢
    have bytes : Inverse.Bytes (front b z w n r a ++ (rest ++ tail)) := by
      have bb : b < 256 := (reserved k cache width small).1
      simp [Inverse.Bytes,front,bb,size]
      rintro i (m|m|m|m|m)
      · exact Wide.bytes _ _ i m
      · exact Wide.bytes _ _ i m
      · exact Wide.bytes _ _ i m
      · exact data i m
      · exact extra i m
    exact (boundary bytes).mpr ⟨_,by rw [List.append_assoc];exact eq,yes⟩
  · rw [ite_eq_right good] at eq ⊢
    unfold b
    simp [read,eq]

private def packet (b a : Nat) := [181,238,156,114,b,1,1,1,a,2,0,2,0,0]
private def sample (bs : List Nat) :=
  (read bs).map fun (y,tail) => (y.1.total,y.2,tail)
#guard sample (packet 129 0) = some (14,([2],[1]),[])
#guard sample (packet 153 1 ++ [0,1]) = some (14,([2],[1]),[0,1])
#guard sample (packet 137 0 ++ packet 145 1) = some (14,([2],[1]),packet 145 1)
#guard sample (packet 145 1 ++ [181,238]) = some (14,([2],[1]),[181,238])
#guard sample (packet 129 2) = none
#guard sample ((packet 129 0).take 13) = none
#guard sample [181,238] = none
#guard sample [] = none
end Cells.SharedGraph.Multiple.Consumed
#print axioms Cells.SharedGraph.Multiple.Consumed.reserved
#print axioms Cells.SharedGraph.Multiple.Consumed.variants
#print axioms Cells.SharedGraph.Multiple.Consumed.unchanged
#print axioms Cells.SharedGraph.Multiple.Consumed.split
#print axioms Cells.SharedGraph.Multiple.Consumed.cursor
#print axioms Cells.SharedGraph.Multiple.Consumed.boundary
#print axioms Cells.SharedGraph.Multiple.Consumed.consumed
#print axioms Cells.SharedGraph.Multiple.Consumed.extend
#print axioms Cells.SharedGraph.Multiple.Consumed.partialFrame
#print axioms Cells.SharedGraph.Multiple.Consumed.pair
#print axioms Cells.SharedGraph.Multiple.Consumed.altered
