import Structural
namespace Cells.SharedGraph.Multiple
open Layered (Item)
open Cells.Union (Child)
open Prefixes (fields)
variable {h : Roots.Hash} {lim : Nat} {cs : List Item} {xs : List Child}
  {raw dst rs : List Nat} {back : Bool} {w z : Nat}

def linksOf (cs : List Item) := (cs.map Normal.key).flatMap Record.refs
def extraBytes (cs : List Item) := (cs.map fun c => c.2.2.length + c.1.payload.length).sum

theorem space (w : Nat) (cs : List Item) :
    (cs.flatMap (Layered.wire w)).length =
      2*cs.length + (linksOf cs).length*w + extraBytes cs := by
  induction cs with
  | nil => simp [extraBytes,linksOf]
  | cons c cs ih =>
    have eq : (Layered.wire w c).length =
        c.2.2.length+c.1.payload.length+c.1.refs.length*w+2 := by
      simp [Layered.wire,Frames.manyLength,Nat.add_assoc]
    rw [List.flatMap_cons,List.length_append,eq,ih]
    simp only [extraBytes,linksOf,List.map_cons,List.flatMap_cons,List.length_cons,
      List.length_append,List.sum_cons,Nat.add_mul,Normal.key]
    omega

theorem coverage (live : Mixed.Live (cs.map Normal.key) rs)
    (roots : List Nat) (all : rs ⊆ roots) :
    cs.length ≤ roots.length + (linksOf cs).length := by
  have sub : List.range cs.length ⊆ roots ++ linksOf cs := by
    intro i hi
    have r := live i (by simpa using hi)
    cases r with
    | root p => exact List.mem_append_left _ (all p)
    | edge _ e ref =>
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? e,ref⟩)
  simpa using List.nodup_range.length_le_of_subset sub

theorem minimum (live : Mixed.Live (cs.map Normal.key) rs)
    (roots : List Nat) (all : rs ⊆ roots)
    (budget : (roots.length-1)*w ≤ extraBytes cs) :
    Minimum.required cs.length w ≤ (cs.flatMap (Layered.wire w)).length := by
  have low := coverage live roots all
  have a : cs.length - 1 ≤ (linksOf cs).length + (roots.length - 1) := by omega
  have b := Nat.mul_le_mul_right w a
  rw [Nat.add_mul] at b
  rw [space,Minimum.required]
  omega

theorem commonHeader (fit : Layered.fits w z rs cs)
    (g : Forest.Good (cs.map Normal.key) rs) :
    let x := fields true true true w z rs cs
    (x.cpp ∧ x.rust) ↔ cs.length < 2^31 ∧ rs.length ≤ 16384 ∧
      (cs.length-1)*w ≤ (linksOf cs).length*w + extraBytes cs := by
  intro x
  have roots : ∀ j ∈ rs, j < cs.length := by simpa [Visit.starts] using g.starts
  have pos : 0 < cs.length := by
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ g.nonempty
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (roots j hj)
  have bound : cs.length*(2+w)-w ≤ x.data ↔
      (cs.length-1)*w ≤ (linksOf cs).length*w + extraBytes cs := by
    rw [←Minimum.native _ _ pos]
    change Minimum.required cs.length w ≤ (cs.flatMap (Layered.wire w)).length ↔ _
    rw [Minimum.required,space];omega
  rw [←bound]
  constructor
  · intro a
    exact ⟨a.1.2.1,a.1.1.2.2.2.2.2.2.2.1,a.1.1.2.2.2.2.2.2.2.2.2⟩
  rintro ⟨small,limit,low⟩
  have common : x.common :=
    ⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.1,id,pos,g.nonempty,limit,roots,low⟩
  have area := Overlay.bound fit.2.1 fit.2.2.2.2.2.2.2.2
  refine ⟨⟨common,small,?_,?_⟩,common,Prefixes.capacity fit.2.2.2.2.2.2.2.2⟩
  · exact Nat.le_trans area (Nat.mul_le_mul_left cs.length (by decide : 282 ≤ 1024))
  · exact Nat.le_trans area (Nat.le_trans (Nat.mul_le_mul_right 282 (Nat.le_of_lt small)) (by decide))

theorem produced (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (ok : structural h back lim raw = some dst) :
    ∃ ss out ys, dst = Normal.emit true true true ss out ∧
      Layered.fits (Normal.width ss out) (Normal.offset true ss out) ss out ∧
      Forest.Good (out.map Normal.key) ss ∧ Mixed.Live (out.map Normal.key) ss ∧
      out.length ≤ cs.length ∧ ss.length = rs.length ∧
      (∀ dir, decode h dir lim dst = some (ss,out,ys)) ∧
      Layered.lookup ys ss = Layered.lookup xs rs := by
  obtain ⟨_,_,fit⟩ := parsedFit bytes read
  obtain ⟨ys,ws,p,b,o⟩ := transported read
  have good := (keys read).1
  have available := Normal.available good
  have valid := Normal.fits available (Normal.outputLegal (cache:=true) good fit)
  rw [← Weighed.canonical] at available valid
  obtain ⟨out,wires,d,k,f,t,q⟩ := editsFit available valid p b (Weighed.arrange cs rs).flags
  simp only [structural,read,Weighed.write,d,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq] at ok
  have canon := Normal.canonicalKeys good
  rw [← Weighed.canonical] at canon
  have eq := k.trans canon
  have roots : (Weighed.arrange cs rs).starts = (Fixed.canonical (cs.map Normal.key) rs).1 :=
    congrArg Prod.fst (Weighed.canonical cs rs)
  rw [← k] at available
  refine ⟨_,out,ys,ok.symm,f,available,?_,?_,?_,?_,o.symm⟩
  · rw [eq,roots]
    exact (Index.active good).2
  · have size := Normal.smaller good
    rw [← eq] at size
    simpa using size
  · rw [roots]
    exact (Mixed.arity (Forest.canonical good)).symm
  · intro dir
    rw [←ok]
    exact reenter available f t (q dir)

def comesFrom (rs : List Nat) (cs : List Item) :=
  fields true true true (Normal.width rs cs) (Normal.offset true rs cs) rs cs

theorem parseWritten (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (ok : structural h back lim raw = some dst) (tail : List Nat) :
    ∃ ss out ys, let x := comesFrom ss out
      Prefixes.parseGeneric (dst ++ tail) = some (x,(dst ++ tail).drop x.cursor) ∧
      x.total = dst.length ∧ Boundary.crcOk dst = true ∧
      (∀ dir, decode h dir lim dst = some (ss,out,ys)) ∧
      Layered.lookup ys ss = Layered.lookup xs rs ∧
      out.length ≤ cs.length ∧ ss.length = rs.length ∧
      ((x.cpp ∧ x.rust) ↔ out.length < 2^31 ∧ rs.length ≤ 16384 ∧
        (out.length-1)*x.w ≤ (linksOf out).length*x.w + extraBytes out) ∧
      (cs.length < 2^31 → rs.length ≤ 16384 → ∀ roots : List Nat, ss ⊆ roots →
        (roots.length-1)*x.w ≤ extraBytes out → x.cpp ∧ x.rust) := by
  obtain ⟨ss,out,ys,e,fit,g,l,n,r,reader,vals⟩ := produced bytes read ok
  obtain ⟨rest,parse,suffix⟩ := Prefixes.generic (idx:=true) (crc:=true) (cache:=true)
    (tail:=tail) fit
  rw [suffix] at parse
  have head := commonHeader fit g
  rw [r] at head
  refine ⟨ss,out,ys,?_,?_,?_,reader,vals,n,r,head,?_⟩
  · rw [e];exact parse
  · rw [e];unfold Normal.emit;rw [Prefixes.size];rfl
  · rw [e];unfold Normal.emit Layered.frame;exact Boundary.checksum _
  · intro small cap roots all budget
    refine head.mpr ⟨Nat.lt_of_le_of_lt n small,cap,?_⟩
    have low := minimum l roots all budget
    rw [Minimum.required,space] at low
    rw [Nat.add_assoc] at low
    exact Nat.le_of_add_le_add_left low

theorem oneRootHeader (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (ok : structural h back lim raw = some dst) (tail : List Nat)
    (small : cs.length < 2^31) (one : rs.length = 1) :
    ∃ x rest, Prefixes.parseGeneric (dst ++ tail) = some (x,rest) ∧
      x.total = dst.length ∧ x.idx = true ∧ x.cache = true ∧ x.crc = true ∧
      x.cpp ∧ x.rust := by
  obtain ⟨ss,out,_,p,len,_,_,_,_,r,_,gate⟩ := parseWritten bytes read ok tail
  have both := gate small (by omega) ss (fun _ h => h) (by simp [r,one])
  exact ⟨_,_,p,len,rfl,rfl,rfl,both⟩

theorem rootCountSufficient (bytes : Inverse.Bytes raw)
    (read : decode h back lim raw = some (rs,cs,xs))
    (ok : structural h back lim raw = some dst) (tail : List Nat)
    (small : cs.length < 2^31) (cap : rs.length ≤ 16384) :
    ∃ ss out, let x := comesFrom ss out
      Prefixes.parseGeneric (dst ++ tail) = some (x,(dst ++ tail).drop x.cursor) ∧
      ((rs.length-1)*4 ≤ extraBytes out → x.cpp ∧ x.rust) := by
  obtain ⟨ss,out,_,p,_,_,_,_,n,r,_,gate⟩ := parseWritten bytes read ok tail
  refine ⟨ss,out,p,?_⟩
  intro volume
  apply gate small cap ss (fun _ h => h)
  rw [r]
  have bound : (comesFrom ss out).w ≤ 4 := by
    change Width.digits (max out.length ss.length) ≤ 4
    apply (Width.capacity _ _).mpr
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ bound) volume
end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.space
#print axioms Cells.SharedGraph.Multiple.coverage
#print axioms Cells.SharedGraph.Multiple.minimum
#print axioms Cells.SharedGraph.Multiple.commonHeader
#print axioms Cells.SharedGraph.Multiple.produced
#print axioms Cells.SharedGraph.Multiple.parseWritten
#print axioms Cells.SharedGraph.Multiple.oneRootHeader
#print axioms Cells.SharedGraph.Multiple.rootCountSufficient

open Cells.SharedGraph in
#guard Multiple.linksOf [ordinary [] [] [1,1]] == [1,1]
open Cells.SharedGraph in
#guard Multiple.extraBytes [ordinary [] [2,3] [1]] == 2
