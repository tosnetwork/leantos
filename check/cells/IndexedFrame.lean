import IndexedBody

namespace Cells.SharedGraph.Multiple.IndexedFrame
open Layered (Item entries)
open Descriptor (body)
open Prefixes (Fields parseGeneric fields flags)
open VectorCount (Bounds fitsCounts)

-- One complete canonical generic indexed frame, without a checksum.
-- The root range check comes from the same counter pass as the edges.
def allowed (x : Fields) := decide (
  x.idx = true ∧ x.crc = false ∧ 0 < x.w ∧ x.w ≤ 4 ∧ 0 < x.z ∧ x.z ≤ 8 ∧
  0 < x.n ∧ x.n < 2^31 ∧ x.roots ≠ [] ∧ x.roots.length ≤ 16384 ∧
  x.n*(2+x.w)-x.w ≤ x.data ∧ x.data ≤ x.n*1024 ∧ x.data ≤ 2^40 ∧
  x.data ≤ (266+4*x.w)*x.n)

def read (bs : List Nat) := do
  let (x,raw) ← parseGeneric bs
  if allowed x ∧ bs[4]? = some (flags true false x.cache x.w) ∧
      raw.length = x.n*x.z + x.data then
    let r ← IndexedBody.read x.cache x.w x.z x.n x.roots raw
    return (x,r)
  else none

variable {x : Fields} {raw bs rs : List Nat} {w z : Nat} {cache : Bool}
  {cs : List Item} {r : List Nat × List UInt32}

theorem limits (a : allowed x) (roots : ∀ i ∈ x.roots, i < x.n) :
    x.cpp ∧ x.rust := by
  unfold allowed at a
  obtain ⟨idx,_,p,h,q,t,n,l,e,k,m,s,b,u⟩ := of_decide_eq_true a
  have common : x.common := ⟨p,h,q,t,fun _ => idx,n,e,k,roots,m⟩
  exact ⟨⟨common,l,s,b⟩,common,u⟩

def prefixWith (indexed : Bool) (x : Fields) :=
  [181,238,156,114,flags indexed false x.cache x.w,x.z] ++
  (Wide.emit x.w x.n ++ (Wide.emit x.w x.roots.length ++ (Wide.emit x.w 0 ++
    (Wide.emit x.z x.data ++ Wide.many x.w x.roots))))

abbrev prefixBytes := prefixWith true

theorem headerFor {indexed : Bool} (bytes : Inverse.Bytes bs) (p : parseGeneric bs = some (x,raw))
    (f : bs[4]? = some (flags indexed false x.cache x.w)) :
    bs = prefixWith indexed x ++ raw ∧ Inverse.Bytes raw ∧ x.n < 256^x.w ∧
      x.roots.length < 256^x.w ∧ x.data < 256^x.z ∧ ∀ i ∈ x.roots, i < 256^x.w := by
  unfold parseGeneric at p
  split at p
  · obtain ⟨⟨n,s⟩,pn,p⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨⟨r,t⟩,pr,p⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨⟨a,u⟩,pa,p⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨⟨d,v⟩,pd,q⟩ := Option.bind_eq_some_iff.mp p
    dsimp only at q
    split at q
    · contradiction
    rename_i zero
    simp at zero
    subst a
    obtain ⟨⟨roots,rest⟩,pt,p⟩ := Option.bind_eq_some_iff.mp q
    cases p
    obtain ⟨bn,eqn,ds⟩ := Inverse.wordRead (Inverse.dropBytes bytes 6) pn
    obtain ⟨br,eqr,dt⟩ := Inverse.wordRead ds pr
    obtain ⟨_,eqa,du⟩ := Inverse.wordRead dt pa
    obtain ⟨bd,eqd,dv⟩ := Inverse.wordRead du pd
    obtain ⟨len,fit,eqt,out⟩ := Inverse.listRead dv pt
    refine ⟨?_,out,bn,by simpa [len] using br,bd,fit⟩
    simp only [List.drop_succ_cons,List.drop_zero] at eqn
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at f
    simp only [prefixWith,←f,eqn,eqr,eqa,eqd,eqt,len,List.append_assoc,List.cons_append,List.nil_append]
  contradiction

theorem header (bytes : Inverse.Bytes bs) (p : parseGeneric bs = some (x,raw))
    (f : bs[4]? = some (flags true false x.cache x.w)) :
    bs = prefixBytes x ++ raw ∧ Inverse.Bytes raw ∧ x.n < 256^x.w ∧
      x.roots.length < 256^x.w ∧ x.data < 256^x.z ∧ ∀ i ∈ x.roots, i < 256^x.w := by
  exact headerFor (indexed:=true) bytes p f

theorem rows (bytes : Inverse.Bytes raw)
    (yes : IndexedBody.read cache w z n rs raw = some r) :
    ∃ cs : List Item, cs.length = n ∧ (∀ c ∈ cs, Layered.valid w c) ∧
      raw.drop (n*z) = body w cs := by
  obtain ⟨⟨tab,data⟩,p,q⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨len,_,eq,d⟩ := Inverse.listRead bytes p
  obtain ⟨_,load,_⟩ := Option.bind_eq_some_iff.mp q
  obtain ⟨_,_,load⟩ := Option.bind_eq_some_iff.mp load
  obtain ⟨⟨items,tail⟩,scan,load⟩ := Option.bind_eq_some_iff.mp load
  obtain ⟨_,g,_⟩ := Option.bind_eq_some_iff.mp load
  have empty : tail = [] := by
    cases tail with
    | nil => rfl
    | cons a as => contradiction
  subst tail
  obtain ⟨count,v,_⟩ := Normal.scanRead d scan
  refine ⟨items,count,v,?_⟩
  have size : (Wide.many z tab).length = n*z := by rw [Frames.manyLength,len]
  rw [eq,←size,List.drop_left]
  simpa [body] using Prefixes.scanned d scan

def Source (x : Fields) (cs : List Item) (bs : List Nat) :=
  x = fields true false x.cache x.w x.z x.roots cs ∧
  bs = Layered.frame true false x.cache x.w x.z x.roots cs ∧
  x.cpp ∧ x.rust ∧ Layered.fits x.w x.z x.roots cs ∧
  (∀ e ∈ entries x.cache x.w (x.roots ++ edgeList cs) 0 0 cs, e < 256^x.z) ∧
  Bounds x.roots cs ∧ fitsCounts x.roots cs

def Report (x : Fields) (cs : List Item) (r : List Nat × List UInt32) :=
  r.1 = Window.ends 0 (Descriptor.sizes x.w cs) ∧ r.2.length = cs.length ∧
    ∀ j, (r.2[j]?.getD 0).toNat = (x.roots ++ edgeList cs).count j

theorem source (bytes : Inverse.Bytes bs) (yes : read bs = some (x,r)) :
    ∃ cs, Source x cs bs ∧ Report x cs r := by
  obtain ⟨⟨y,rest⟩,p,q⟩ := Option.bind_eq_some_iff.mp yes
  dsimp only at q
  split at q
  · rename_i good
    obtain ⟨a,f,size⟩ := good
    obtain ⟨s,b,h⟩ := Option.bind_eq_some_iff.mp q
    cases h
    obtain ⟨eq,v,bn,br,bd,rf⟩ := header bytes p f
    obtain ⟨items,len,valid,data⟩ := rows v b
    have length := congrArg List.length data
    rw [List.length_drop,size,Nat.add_sub_cancel_left] at length
    have allow := a
    unfold allowed at a
    obtain ⟨idx,crc,lo,hi,lz,hz,_,_,_,cap,_⟩ := of_decide_eq_true a
    rw [←len] at data b
    have rootLimit : x.roots.length < 2^32 := by omega
    obtain ⟨rawEq,room,bounds,fit⟩ :=
      (IndexedBody.accepted (cache:=x.cache) rootLimit hi valid v data).mp ⟨r,b⟩
    have obs := IndexedBody.reported rootLimit hi valid v data b
    have sys := limits allow (fun i m => by rw [←len];exact bounds.starts i m)
    refine ⟨items,⟨?_,?_,sys.1,sys.2,⟨lo,hi,lz,hz,len ▸ bn,br,?_,rf,valid⟩,
      room,bounds,fit⟩,obs⟩
    · cases x
      simp_all only [fields,body]
    · rw [eq,rawEq]
      simp only [prefixBytes,prefixWith,←len,length,Layered.frame,body,flags,ite_true,ite_false,
        Bool.false_eq_true,List.append_assoc]
    · rw [length] at bd
      exact bd
  contradiction


theorem complete (bytes : Inverse.Bytes bs) (src : Source x cs bs) :
    ∃ r, read bs = some (x,r) := by
  obtain ⟨shape,frame,cpp,rust,fit,room,bounds,counts⟩ := src
  have permit : allowed x := by
    have idx : x.idx = true := congrArg Fields.idx shape
    have crc : x.crc = false := congrArg Fields.crc shape
    obtain ⟨⟨p,h,q,t,_,n,e,k,m⟩,l,s,b⟩ := cpp
    exact decide_eq_true ⟨idx,crc,p,h,q,t,n,l,e,k,m.2,s,b,rust.2⟩
  have len : x.n = cs.length := congrArg Fields.n shape
  have size : x.data = (body x.w cs).length := congrArg Fields.data shape
  let raw := Layered.tableBytes x.cache x.w x.z x.roots cs ++ body x.w cs
  have rep : bs = prefixBytes x ++ raw := by
    rw [frame]
    simp only [prefixBytes,prefixWith,len,size,Layered.frame,body,flags,ite_true,ite_false,
      Bool.false_eq_true,List.append_assoc,raw]
  obtain ⟨rest,p,eq⟩ := Prefixes.generic (idx:=true) (crc:=false) (cache:=x.cache)
    (tail:=[]) fit
  rw [←shape,←frame,List.append_nil] at p eq
  have cursor : x.cursor = (prefixBytes x).length := by
    simp [prefixBytes,prefixWith,Fields.cursor,Frame.emitLength,Frames.manyLength]
    omega
  rw [cursor,rep,List.drop_left] at eq
  subst rest
  have flag : bs[4]? = some (flags true false x.cache x.w) := by rw [rep]; rfl
  have full : raw.length = x.n*x.z + x.data := by
    rw [len,size]
    exact (List.length_append).trans (by rw [Layered.indexLength])
  have sectionBytes : Inverse.Bytes raw := (header bytes p flag).2.1
  have sectionData : raw.drop (cs.length*x.z) = body x.w cs := by
    unfold raw
    rw [←Layered.indexLength x.cache x.w x.z x.roots cs,List.drop_left]
  have small := fit.2.1
  have limit : x.roots.length < 2^32 := by
    have cap := cpp.1.2.2.2.2.2.2.2.1
    omega
  obtain ⟨res,h⟩ := (IndexedBody.accepted (rs:=x.roots) (cache:=x.cache) limit small
    fit.2.2.2.2.2.2.2.2 sectionBytes sectionData).mpr ⟨rfl,room,bounds,counts⟩
  rw [←len] at h
  exact ⟨res,by simp [read,p,permit,flag,full,h]⟩

theorem accepted (bytes : Inverse.Bytes bs) :
    (∃ r, read bs = some (x,r)) ↔ ∃ cs, Source x cs bs := by
  constructor
  · rintro ⟨r,yes⟩
    obtain ⟨items,src,_⟩ := source bytes yes
    exact ⟨items,src⟩
  · rintro ⟨items,src⟩
    exact complete bytes src


-- Two successful exact-frame reads cannot stand in a strict prefix relation.
theorem isolated (bytes : Inverse.Bytes bs) (yes : read bs = some (x,r))
    (tail : List Nat) (ne : tail ≠ []) : read (bs ++ tail) = none := by
  obtain ⟨items,⟨shape,frame,_,_,fit,_⟩,_⟩ := source bytes yes
  obtain ⟨rest,p,eq⟩ := Prefixes.generic (idx:=true) (crc:=false) (cache:=x.cache)
    (tail:=tail) fit
  rw [←shape,←frame] at p eq
  have total := Prefixes.size (idx:=true) (crc:=false) (cache:=x.cache)
    (w:=x.w) (z:=x.z) (rs:=x.roots) (items:=items)
  change _ = (fields true false x.cache x.w x.z x.roots items).total at total
  rw [←shape,←frame] at total
  have idx : x.idx = true := congrArg Fields.idx shape
  have crc : x.crc = false := congrArg Fields.crc shape
  simp [Fields.total,idx,crc] at total
  have positive := List.length_pos_iff.mpr ne
  have wrong : rest.length ≠ x.n*x.z + x.data := by
    rw [eq,List.length_drop,List.length_append]
    omega
  simp [read,p,wrong]

theorem short (bytes : Inverse.Bytes bs) (yes : read bs = some (x,r))
    (n : Nat) (lt : n < bs.length) : read (bs.take n) = none := by
  cases h : read (bs.take n) with
  | none => rfl
  | some v =>
    obtain ⟨y,s⟩ := v
    have cut : Inverse.Bytes (bs.take n) := fun b m => bytes b (List.mem_of_mem_take m)
    have pos : 0 < (bs.drop n).length := by rw [List.length_drop];omega
    have bad := isolated cut h _ (List.length_pos_iff.mp pos)
    rw [List.take_append_drop,yes] at bad
    contradiction

private def sample (bs : List Nat) := (read bs).map Prod.snd

#guard sample [] = none
#guard sample [181,238,156,114,129,1,1,1,0,2,0,2,0,0] = some ([2],[1])
#guard sample [181,238,156,114,161,1,2,2,0,6,0,0,9,13,2,0,1,1,0,0] = some ([4,6],[2,2])
#guard sample [181,238,156,114,161,1,2,2,0,6,0,1,8,13,2,0,1,1,0,0] = some ([4,6],[1,3])
#guard sample [181,238,156,114,129,1,1,1,0,2,1,2,0,0] = none
#guard sample [181,238,156,114,129,1,1,1,0,3,0,2,0,0] = none
#guard sample [181,238,156,114,129,1,1,1,1,2,0,2,0,0] = none
#guard sample [181,238,156,114,129,1,1,1,0,2,0,2,0] = none
#guard sample [181,238,156,114,129,1,1,1,0,2,0,2,0,0,0] = none
#guard sample [181,238,156,114,137,1,1,1,0,2,0,2,0,0] = none
#guard sample [181,238,156,114,161,1,2,2,0,6,0,1,9,13,2,0,1,1,0,0] = none
end Cells.SharedGraph.Multiple.IndexedFrame
#print axioms Cells.SharedGraph.Multiple.IndexedFrame.limits
#print axioms Cells.SharedGraph.Multiple.IndexedFrame.headerFor
#print axioms Cells.SharedGraph.Multiple.IndexedFrame.header
#print axioms Cells.SharedGraph.Multiple.IndexedFrame.rows
#print axioms Cells.SharedGraph.Multiple.IndexedFrame.source
#print axioms Cells.SharedGraph.Multiple.IndexedFrame.complete
#print axioms Cells.SharedGraph.Multiple.IndexedFrame.accepted
#print axioms Cells.SharedGraph.Multiple.IndexedFrame.isolated
#print axioms Cells.SharedGraph.Multiple.IndexedFrame.short
