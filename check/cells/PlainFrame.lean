import Consumed

namespace Cells.SharedGraph.Multiple.PlainFrame
open Layered (Item)
open Descriptor (body)
open Prefixes (Fields parseGeneric fields flags)
open IndexedFrame (prefixWith Report)
open Consumed (normalize)
open VectorCount (Bounds fitsCounts)

-- Apply exactly the same size and root limits as for indexed frames.
def checkHeader (x : Fields) :=
  !x.idx && !x.cache && IndexedFrame.allowed { x with idx := true }

def first (bs : List Nat) : Option (Consumed.Result × List Nat) := do
  let (x,raw) ← parseGeneric bs
  if checkHeader x ∧ bs[4]? = some x.w ∧ x.data ≤ raw.length then
    let r ← Preflight.loadBody x.w x.n false [] x.roots (raw.take x.data)
    return ((x,r),raw.drop x.data)
  else none

def read (bs : List Nat) := (normalize bs).bind first

def Source (x : Fields) (cs : List Item) (bs tail : List Nat) :=
  x = fields false false false x.w x.z x.roots cs ∧
  bs = Layered.frame false false false x.w x.z x.roots cs ++ tail ∧
  x.cpp ∧ x.rust ∧ Layered.fits x.w x.z x.roots cs ∧
  Bounds x.roots cs ∧ fitsCounts x.roots cs

variable {bs raw tail rest : List Nat} {x : Fields} {cs : List Item}
  {r : List Nat × List UInt32} {y : Consumed.Result}

theorem limits (a : checkHeader x) (roots : ∀ i ∈ x.roots, i < x.n) :
    x.cpp ∧ x.rust := by
  simp only [checkHeader,Bool.and_eq_true,Bool.not_eq_true'] at a
  have l := IndexedFrame.limits a.2 roots
  simp only [Fields.cpp,Fields.common,Fields.rust,a.1.2,Bool.false_eq_true,
    false_implies,true_and] at *
  exact l

theorem rows (bytes : Inverse.Bytes raw) (small : x.w ≤ 4) (limit : x.roots.length < 2^32)
    (yes : Preflight.loadBody x.w x.n false [] x.roots raw = some r) :
    ∃ cs, cs.length = x.n ∧ (∀ c ∈ cs, Layered.valid x.w c) ∧ raw = body x.w cs ∧
      Bounds x.roots cs ∧ fitsCounts x.roots cs ∧ Report x cs r := by
  obtain ⟨_,_,load⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨⟨items,tail⟩,scan,load⟩ := Option.bind_eq_some_iff.mp load
  obtain ⟨_,g,_⟩ := Option.bind_eq_some_iff.mp load
  have empty : tail = [] := by
    cases tail with
    | nil => rfl
    | cons a as => contradiction
  subst tail
  obtain ⟨count,v,_⟩ := Normal.scanRead bytes scan
  have eq : raw = body x.w items := by simpa [body] using Prefixes.scanned bytes scan
  rw [eq,←count] at yes
  obtain ⟨_,b,f⟩ := (Preflight.accepted limit small v false []).mp ⟨r,yes⟩
  obtain ⟨a,_,p,_,h,_⟩ := VectorCount.released b f
  simp [Preflight.exact small v,p] at yes
  cases yes
  refine ⟨items,count,v,eq,b,f,rfl,by simpa using a.property,?_⟩
  intro j
  simp only [Array.getElem?_toList]
  exact h j

theorem source (bytes : Inverse.Bytes bs) (yes : first bs = some ((x,r),tail)) :
    ∃ cs, Source x cs bs tail ∧ Report x cs r := by
  obtain ⟨⟨y,rest⟩,p,q⟩ := Option.bind_eq_some_iff.mp yes
  dsimp only at q
  split at q
  · rename_i good
    obtain ⟨a,f,size⟩ := good
    obtain ⟨s,b,h⟩ := Option.bind_eq_some_iff.mp q
    cases h
    have allow := a
    simp only [checkHeader,Bool.and_eq_true,Bool.not_eq_true',IndexedFrame.allowed,
      decide_eq_true_eq] at a
    obtain ⟨⟨idx,cache⟩,_,crc,lo,hi,lz,hz,_,_,_,cap,_⟩ := a
    have flag : bs[4]? = some (flags false false x.cache x.w) := by
      simp [flags,Frame.flag,cache,f]
    obtain ⟨eq,v,bn,br,bd,rf⟩ := IndexedFrame.headerFor (indexed:=false) bytes p flag
    have data : Inverse.Bytes (rest.take x.data) := fun i m => v i (List.mem_of_mem_take m)
    obtain ⟨items,len,valid,row,bounds,fit,obs⟩ := rows data hi (by omega) b
    have length := congrArg List.length row
    rw [List.length_take_of_le size] at length
    have sys := limits allow (fun i m => by rw [←len];exact bounds.starts i m)
    refine ⟨items,⟨?_,?_,sys.1,sys.2,⟨lo,hi,lz,hz,len ▸ bn,br,?_,rf,valid⟩,bounds,fit⟩,obs⟩
    · cases x
      simp_all only [fields,body]
    · have e := (List.take_append_drop x.data rest).symm
      rw [row] at e
      rw [eq]
      have rawEq := congrArg (fun t => prefixWith false x ++ t) e
      rw [rawEq]
      simp only [prefixWith,←len,length,cache,Layered.frame,body,flags,ite_false,
        Bool.false_eq_true,List.append_assoc,List.nil_append]
    · rw [length] at bd
      exact bd
  contradiction

theorem complete (src : Source x cs bs tail) :
    ∃ r, first bs = some ((x,r),tail) := by
  obtain ⟨shape,frame,cpp,rust,fit,bounds,room⟩ := src
  have permit : checkHeader x := by
    have idx : x.idx = false := congrArg Fields.idx shape
    have crc : x.crc = false := congrArg Fields.crc shape
    have cache : x.cache = false := congrArg Fields.cache shape
    obtain ⟨⟨p,h,q,t,_,n,e,k,m⟩,l,s,b⟩ := cpp
    simp only [checkHeader,idx,cache,Bool.not_false,Bool.true_and,IndexedFrame.allowed]
    exact decide_eq_true ⟨trivial,crc,p,h,q,t,n,l,e,k,m.2,s,b,rust.2⟩
  have len : x.n = cs.length := congrArg Fields.n shape
  have size : x.data = (body x.w cs).length := congrArg Fields.data shape
  obtain ⟨rest,p,eq⟩ := Prefixes.generic (idx:=false) (crc:=false) (cache:=false)
    (tail:=tail) fit
  rw [←shape,←frame] at p eq
  have cache : x.cache = false := congrArg Fields.cache shape
  have rep : bs = prefixWith false x ++ (body x.w cs ++ tail) := by
    rw [frame]
    simp only [prefixWith,len,size,cache,Layered.frame,body,flags,ite_false,
      Bool.false_eq_true,List.append_assoc,List.nil_append]
  have cursor : x.cursor = (prefixWith false x).length := by
    simp [prefixWith,Fields.cursor,Frame.emitLength,Frames.manyLength]
    omega
  rw [cursor,rep,List.drop_left] at eq
  subst rest
  have flag : bs[4]? = some x.w := by simp [frame,Layered.frame,Frame.flag]
  have limit : x.roots.length < 2^32 := by
    have cap := cpp.1.2.2.2.2.2.2.2.1
    omega
  obtain ⟨res,h⟩ := (Preflight.accepted limit fit.2.1 fit.2.2.2.2.2.2.2.2 false []).mpr
    ⟨rfl,bounds,room⟩
  rw [←len] at h
  exact ⟨res,by simp [first,p,permit,flag,size,h]⟩

theorem accepted (bytes : Inverse.Bytes bs) :
    (∃ r, read bs = some ((x,r),tail)) ↔
      ∃ raw cs, normalize bs = some raw ∧ Source x cs raw tail := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨v,p,q⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨items,s,_⟩ := source (Consumed.unchanged bytes p).1 q
    exact ⟨v,items,p,s⟩
  · rintro ⟨v,items,p,s⟩
    obtain ⟨res,h⟩ := complete s
    exact ⟨res,by simp [read,p,h]⟩

theorem cursor (src : Source x cs bs tail) :
    x.total + tail.length = bs.length ∧ bs.drop x.total = tail ∧
      6+3*((bs[4]?.getD 0)%8) ≤ x.total := by
  obtain ⟨shape,frame,cpp,_⟩ := src
  have total := Prefixes.size (idx:=false) (crc:=false) (cache:=false)
    (w:=x.w) (z:=x.z) (rs:=x.roots) (items:=cs)
  change _ = (fields false false false x.w x.z x.roots cs).total at total
  rw [←shape] at total
  have width : bs[4]? = some x.w := by simp [frame,Layered.frame,Frame.flag]
  rw [width,frame,List.length_append,←total,List.drop_left,total]
  simp only [Option.getD_some,true_and]
  have bound := cpp.1.2.1
  unfold Fields.total Fields.cursor
  omega

theorem consumed (bytes : Inverse.Bytes bs) (yes : read bs = some (y,tail)) :
    y.1.total + tail.length = bs.length ∧ tail = bs.drop y.1.total ∧
    ∃ cs, Source y.1 cs ((normalize bs).getD []) tail ∧ Report y.1 cs y.2 := by
  obtain ⟨v,p,q⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨d,len,same,_⟩ := Consumed.unchanged bytes p
  obtain ⟨items,s,h⟩ := source d q
  obtain ⟨size,drop,bound⟩ := cursor s
  rw [p]
  exact ⟨size.trans len,drop.symm.trans (same _ bound),items,s,h⟩

theorem extend (bytes : Inverse.Bytes bs) (yes : read bs = some (y,tail))
    (more : List Nat) : read (bs ++ more) = some (y,tail ++ more) := by
  obtain ⟨x,r⟩ := y
  obtain ⟨v,p,q⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨d,_,_,app⟩ := Consumed.unchanged bytes p
  obtain ⟨items,⟨shape,frame,_,_,fit,_⟩,_⟩ := source d q
  obtain ⟨rest,t,j⟩ := Prefixes.generic (idx:=false) (crc:=false) (cache:=false)
    (tail:=tail ++ more) fit
  rw [←List.append_assoc,←shape,←frame] at t j
  obtain ⟨rest₀,t₀,j₀⟩ := Prefixes.generic (idx:=false) (crc:=false) (cache:=false)
    (tail:=tail) fit
  rw [←shape,←frame] at t₀ j₀
  unfold first at q
  rw [t₀] at q
  simp only [Option.bind_eq_bind,Option.bind_some] at q
  split at q
  · rename_i a
    obtain ⟨ok,f,h⟩ := a
    have small : x.cursor ≤ v.length := by
      have total := Prefixes.size (idx:=false) (crc:=false) (cache:=false)
        (w:=x.w) (z:=x.z) (rs:=x.roots) (items:=items)
      change _ = (fields false false false x.w x.z x.roots items).total at total
      rw [←shape] at total
      rw [frame,List.length_append,total]
      unfold Fields.total
      omega
    rw [List.drop_append_of_le_length small,←j₀] at j
    have flag : (v ++ more)[4]? = some x.w := by simp [frame,Layered.frame,Frame.flag]
    obtain ⟨out,e,k⟩ := Option.bind_eq_some_iff.mp q
    have eq : ((x,out),rest₀.drop x.data) = ((x,r),tail) := Option.some.inj k
    have ready : x.data ≤ (rest₀ ++ more).length := by rw [List.length_append];omega
    have result := congrArg (fun u : Consumed.Result × List Nat => some (u.1,u.2 ++ more)) eq
    simp only [read,app,Option.bind_some,first,t,j,ok,flag,ready,and_self,ite_true,
      Option.bind_eq_bind,List.take_append_of_le_length h,List.drop_append_of_le_length h,e]
    exact result
  contradiction

-- The normalized flag byte determines a single branch.
def next (bs : List Nat) := (read bs).or (Consumed.read bs)

theorem exclusive (bytes : Inverse.Bytes bs) (yes : read bs = some (y,tail)) :
    Consumed.read bs = none := by
  obtain ⟨v,p,q⟩ := Option.bind_eq_some_iff.mp yes
  have d := (Consumed.unchanged bytes p).1
  obtain ⟨items,⟨shape,frame,cpp,_⟩,_⟩ := source d q
  cases h : Consumed.read bs with
  | none => rfl
  | some pair =>
    obtain ⟨⟨x,r⟩,rest⟩ := pair
    obtain ⟨chunk,e,g⟩ := (Consumed.boundary bytes).mp h
    rw [p] at e
    cases e
    have valid : Inverse.Bytes chunk := fun i m => d i (by simp [m])
    obtain ⟨cs,⟨_,index,_,_,_,_⟩,_⟩ := IndexedFrame.source valid g
    have flag := congrArg (fun xs : List Nat => xs[4]?) frame
    rw [index] at flag
    simp [Layered.frame,Frame.flag] at flag
    have small := cpp.1.2.1
    omega

theorem result (bytes : Inverse.Bytes bs) :
    next bs = some (y,tail) ↔ read bs = some (y,tail) ∨ Consumed.read bs = some (y,tail) := by
  unfold next
  cases p : read bs with
  | none => simp
  | some pair =>
    obtain ⟨u,t⟩ := pair
    simp [exclusive bytes p]

theorem stable (bytes : Inverse.Bytes bs) (yes : next bs = some (y,tail))
    (extra : Inverse.Bytes rest) : next (bs ++ rest) = some (y,tail ++ rest) := by
  have data : Inverse.Bytes (bs ++ rest) := by
    intro i m
    exact (List.mem_append.mp m).elim (bytes i) (extra i)
  rw [result bytes] at yes
  rw [result data]
  exact yes.imp (fun h => extend bytes h rest) (fun h => Consumed.extend bytes h extra)

theorem partialFrame (bytes : Inverse.Bytes bs) (yes : next bs = some (y,[]))
    (k : Nat) (short : k < bs.length) : next (bs.take k) = none := by
  cases e : next (bs.take k) with
  | none => rfl
  | some pair =>
    obtain ⟨x,r⟩ := pair
    have cut : Inverse.Bytes (bs.take k) := fun i m => bytes i (List.mem_of_mem_take m)
    have eq := stable cut e (Inverse.dropBytes bytes k)
    rw [List.take_append_drop,yes] at eq
    simp at eq
    exact False.elim (Nat.not_le.mpr short eq.2.2)

theorem position (bytes : Inverse.Bytes bs) (yes : next bs = some (y,tail)) :
    y.1.total + tail.length = bs.length ∧ tail = bs.drop y.1.total := by
  rcases (result bytes).mp yes with h|h
  · exact ⟨(consumed bytes h).1,(consumed bytes h).2.1⟩
  · exact ⟨(Consumed.consumed bytes h).1,(Consumed.consumed bytes h).2.1⟩

theorem joined {other : Consumed.Result}
    (left : Inverse.Bytes bs) (right : Inverse.Bytes rest)
    (a : next bs = some (y,[])) (b : next rest = some (other,[])) :
    next (bs ++ rest) = some (y,rest) ∧
    next ((bs ++ rest).drop y.1.total) = some (other,[]) ∧
    y.1.total + other.1.total = (bs ++ rest).length := by
  have rightSize := (position right b).1
  have leftSize := (position left a).1
  simp only [List.length_nil,Nat.add_zero] at rightSize leftSize
  refine ⟨stable left a right,?_,?_⟩
  · rw [leftSize,List.drop_left,b]
  · rw [leftSize,rightSize,List.length_append]

private def plain := [181,238,156,114,1,1,2,2,0,6,0,0,2,0,1,1,0,0]
private def indexed := [181,238,156,114,161,1,2,2,0,6,0,0,9,13,2,0,1,1,0,0]
private def sample (bs : List Nat) := (next bs).map fun (y,t) => (y.1.total,y.2,t)
#guard sample plain = some (18,([4,6],[2,2]),[])
#guard sample (plain ++ indexed) = some (18,([4,6],[2,2]),indexed)
#guard sample (indexed ++ plain) = some (20,([4,6],[2,2]),plain)
#guard sample (plain ++ [181]) = some (18,([4,6],[2,2]),[181])
#guard sample (plain.take 17) = none
#guard sample [181,238,156,114,25,1,1,1,1,2,0,0,0] = some (13,([2],[1]),[])
#guard sample [181,238,156,114,33,1,1,1,0,2,0,0,0] = none
#guard sample [181,238,156,114,1,1,1,1,0,3,0,0,0,0] = none
#guard sample [181,238,156,114,1,1,1,1,0,2,1,0,0] = none
#guard sample [181,238,156,114,1,1,2,1,0,5,0,1,0,0,0,0] = none
#guard sample [] = none
end Cells.SharedGraph.Multiple.PlainFrame
#print axioms Cells.SharedGraph.Multiple.PlainFrame.limits
#print axioms Cells.SharedGraph.Multiple.PlainFrame.rows
#print axioms Cells.SharedGraph.Multiple.PlainFrame.source
#print axioms Cells.SharedGraph.Multiple.PlainFrame.complete
#print axioms Cells.SharedGraph.Multiple.PlainFrame.accepted
#print axioms Cells.SharedGraph.Multiple.PlainFrame.cursor
#print axioms Cells.SharedGraph.Multiple.PlainFrame.consumed
#print axioms Cells.SharedGraph.Multiple.PlainFrame.extend
#print axioms Cells.SharedGraph.Multiple.PlainFrame.exclusive
#print axioms Cells.SharedGraph.Multiple.PlainFrame.result
#print axioms Cells.SharedGraph.Multiple.PlainFrame.stable
#print axioms Cells.SharedGraph.Multiple.PlainFrame.partialFrame
#print axioms Cells.SharedGraph.Multiple.PlainFrame.position
#print axioms Cells.SharedGraph.Multiple.PlainFrame.joined
