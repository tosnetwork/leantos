import Domain
namespace Cells.SharedGraph.Multiple
open Layered (Item)
open Cells.Union (Child)
variable {h : Roots.Hash} {lim : Nat} {cs ds : List Item} {xs ys : List Child}
  {raw alt dst rs ss : List Nat} {back dir : Bool}

-- Structure determines the merge classes. Observations remain payload data.
def structural (h : Roots.Hash) (back : Bool) (lim : Nat) (raw : List Nat) := do
  let (roots,items,_) ← decode h back lim raw
  Weighed.write h lim true true true items roots

theorem written (read : decode h back lim raw = some (rs,cs,xs)) :
    structural h back lim raw = some (external rs cs (reorderTable rs cs xs)) := by
  simpa only [structural,read,Option.bind_eq_bind,Option.bind_some] using automatic read

theorem structuralDomain :
    (∃ v, structural h back lim raw = some v) ↔
      ∃ roots items table, decode h back lim raw = some (roots,items,table) := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨⟨roots,items,table⟩,read,_⟩ := Option.bind_eq_some_iff.mp hv
    exact ⟨roots,items,table,read⟩
  · rintro ⟨_,_,_,p⟩
    exact ⟨_,written p⟩

theorem receipt (bytes : Inverse.Bytes raw) (read : decode h back lim raw = some (rs,cs,xs))
    (ok : structural h back lim raw = some dst) :
    let a := Weighed.arrange cs rs
    Inverse.Bytes dst ∧ dst.length < 2^41 ∧
    ∃ out zs, out.map Normal.key = a.body.map Normal.key ∧
      (∀ d, decode h d lim dst = some (a.starts,out,zs)) ∧
      Layered.lookup zs a.starts = Layered.lookup xs rs := by
  obtain ⟨_,_,fit⟩ := parsedFit bytes read
  obtain ⟨ys,ws,p,b,o⟩ := transported read
  have good := (keys read).1
  have available := Normal.available good
  have valid := Normal.fits available (Normal.outputLegal (cache:=true) good fit)
  rw [← Weighed.canonical] at available valid
  obtain ⟨out,wires,d,k,f,t,q⟩ := editsFit available valid p b (Weighed.arrange cs rs).flags
  simp only [structural,read,Weighed.write,d,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq] at ok
  subst dst
  refine ⟨Overlay.boundedFrame (idx:=true) (crc:=true) (cache:=true) f
    (Overlay.storedBytes t (q false)),Prefixes.ceiling (idx:=true) (crc:=true) (cache:=true) f,
    out,ys,k,?_,o.symm⟩
  intro d
  rw [← k] at available
  exact reenter available f t (q d)

theorem structuralFixed (bytes : Inverse.Bytes raw) (ok : structural h back lim raw = some dst)
    (direction : Bool) :
    structural h direction lim dst = some dst ∧
    meaning h direction lim dst = meaning h back lim raw ∧
    liveRun h direction lim dst = liveRun h back lim raw := by
  obtain ⟨_,_,_,r⟩ := structuralDomain.mp ⟨_,ok⟩
  obtain ⟨_,_,_,_,k,p,_⟩ := receipt bytes r ok
  have g := (keys r).1
  have eq := reload g k
  have same := (Forest.sameLoad (keys (p direction)).1 g).mpr eq
  refine ⟨?_,?_,liveEquivalent (p direction) r same⟩
  · simpa only [structural,r,p,Option.bind_eq_bind,Option.bind_some,sameWriter eq] using ok
  · simp only [meaning,p,r,Option.map_some,forest,same]

theorem structuralCanonical (bytes : Inverse.Bytes raw) (bytes' : Inverse.Bytes alt)
    (left : decode h back lim raw = some (rs,cs,xs))
    (right : decode h dir lim alt = some (ss,ds,ys)) :
    structural h back lim raw = structural h dir lim alt ↔ forest cs rs = forest ds ss := by
  constructor
  · intro eq
    have a := written left
    have b := eq.symm.trans a
    have m := (structuralFixed bytes a false).2.1.symm.trans (structuralFixed bytes' b false).2.1
    simpa only [meaning,left,right,Option.map_some,Option.some.injEq] using m
  · intro same
    have eq := (Forest.sameLoad (keys left).1 (keys right).1).mp same
    simp only [structural,left,right,Option.bind_eq_bind,Option.bind_some,sameWriter eq]

theorem traceIff (read : decode h back lim raw = some (rs,cs,xs))
    (ok : structural h back lim raw = some dst) :
    (∃ es ts, liveRun h back lim raw = some (es,ts,dst)) ↔
      localInput (cs.map Normal.key) rs (tagOf xs) = true := by
  rw [←localDomain read]
  constructor
  · rintro ⟨_,_,r⟩
    exact ⟨_,r⟩
  · rintro ⟨⟨es,ts,out⟩,r⟩
    have w := liveWrite read r
    simp only [structural,read,Option.bind_eq_bind,Option.bind_some,w,Option.some.injEq] at ok
    subst dst
    exact ⟨es,ts,r⟩

theorem structuralPairs (bytes : Inverse.Bytes raw) (bytes' : Inverse.Bytes alt)
    (left : decode h back lim raw = some (rs,cs,xs))
    (right : decode h dir lim alt = some (ss,ds,ys)) :
    structural h back lim raw = structural h dir lim alt ↔
      ∃ t, checkPairs (cs.map Normal.key) (ds.map Normal.key) rs ss t = true :=
  (structuralCanonical bytes bytes' left right).trans (pairIff left right).symm

theorem structuralStrict (bytes : Inverse.Bytes raw) (ok : structural h back lim raw = some dst)
    (direction : Bool) : strict h direction lim dst = strict h back lim raw := by
  obtain ⟨_,_,_,r⟩ := structuralDomain.mp ⟨_,ok⟩
  obtain ⟨_,_,_,_,k,p,_⟩ := receipt bytes r ok
  have g := (keys r).1
  have same := (Forest.sameLoad (keys (p direction)).1 g).mpr (reload g k)
  obtain ⟨_,cert⟩ := (pairIff (p direction) r).mpr same
  exact (relabeled (p direction) r cert).2.1

theorem structuralRootFrame (bytes : Inverse.Bytes raw)
    (read : decode h back lim raw = some (rs,cs,xs)) (direction : Bool) :
    structural h direction lim (rootFrame cs rs) = structural h back lim raw := by
  obtain ⟨t,ok⟩ := automaticPairs bytes read
  obtain ⟨v,ys,p⟩ := rootRead bytes read
  have g := (keys read).1
  obtain ⟨d,cv,_,cert⟩ := moveInfo g ok
  have z := keep g d cv
  symm
  exact (structuralPairs bytes v read (p direction)).mpr ⟨t,by rw [z];exact cert⟩

theorem toySeparation :
    (∃ v, structural oneToken false 1024 (toyInput [0,1]) = some v) ∧
    liveRun oneToken false 1024 (toyInput [0,1]) = none := by
  refine ⟨structuralDomain.mpr ?_,twoDifferent.2⟩
  obtain ⟨⟨r,c,x⟩,ok⟩ := Option.isSome_iff_exists.mp twoDifferent.1
  exact ⟨r,c,x,ok⟩
end Cells.SharedGraph.Multiple
#print axioms Cells.SharedGraph.Multiple.written
#print axioms Cells.SharedGraph.Multiple.structuralDomain
#print axioms Cells.SharedGraph.Multiple.receipt
#print axioms Cells.SharedGraph.Multiple.structuralFixed
#print axioms Cells.SharedGraph.Multiple.structuralCanonical
#print axioms Cells.SharedGraph.Multiple.traceIff
#print axioms Cells.SharedGraph.Multiple.structuralPairs
#print axioms Cells.SharedGraph.Multiple.structuralStrict
#print axioms Cells.SharedGraph.Multiple.structuralRootFrame
#print axioms Cells.SharedGraph.Multiple.toySeparation

-- The structural writer does not require names to distinguish the two leaves.
open Cells.SharedGraph in
#guard (Multiple.structural Multiple.oneToken true 8 (Multiple.toyInput [0,1])).isSome
open Cells.SharedGraph in
#guard (Multiple.structural Multiple.oneToken false 8 (Multiple.toyInput [0,1]).dropLast).isNone
