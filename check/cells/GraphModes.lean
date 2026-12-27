import GraphInverse

namespace Cells.SharedGraph
open Cells.PrunedChain
open Roots (Hash)
open Cells.Union (Child)
open Layered (Item Wire)

structure Mode where
  idx : Bool
  crc : Bool
  cache : Bool
  valid : cache = true → idx = true

def encode (m : Mode) (cs : List Item) :=
  Layered.frame m.idx m.crc m.cache 1 2 [0] cs

def room (m : Mode) (cs : List Item) :=
  m.cache = true → (cs.flatMap (Layered.wire 1)).length ≤ 32767

def readMode (m : Mode) (h : Hash) (back : Bool) (lim : Nat) (raw : List Nat) := do
  let (rs,cs) ← Layered.parse m.idx m.crc m.cache 1 2 raw
  if (rs = [0] ∧ cs ≠ [] ∧ cs.all allowed = true ∧
      (m.cache = true → (cs.flatMap (Layered.wire 1)).length ≤ 32767)) then
    let ws ← cs.mapM Layered.project
    let ys ← Layered.build h back lim 0 ws
    pure (cs,ys)
  else none

variable {h : Hash} {lim : Nat} {m : Mode} {cs : List Item} {ws : List Wire}
  {raw : List Nat} {ys : List Child} {back : Bool}

theorem entriesFit (m : Mode) (refs : List Nat) (cs : List Item) (i pos : Nat)
    (slots : pos + (cs.flatMap (Layered.wire 1)).length ≤ 65535)
    (cache : m.cache = true → pos + (cs.flatMap (Layered.wire 1)).length ≤ 32767) :
    ∀ k ∈ Layered.entries m.cache 1 refs i pos cs, k < 256^2 := by
  induction cs generalizing i pos with
  | nil => simp [Layered.entries]
  | cons c cs ih =>
    simp only [List.flatMap_cons,List.length_append] at slots cache
    rw [Layered.entries,List.forall_mem_cons]
    refine ⟨?_,ih _ _ (by omega) (by intro e; specialize cache e; omega)⟩
    split
    · rename_i yes;specialize cache yes
      cases decide (refs.count i > 1) <;> simp <;> omega
    · omega

theorem fitsGraph (g : Graph h 0 cs ws ys) (count : cs.length ≤ 255) :
    Layered.fits 1 2 [0] cs := by
  obtain ⟨k,u⟩ := sizes g (by simpa)
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide,?_,by simp,u⟩ <;>
    simp [-List.length_flatMap] <;> omega

theorem shortRoom (m : Mode) (g : Graph h 0 cs ws ys) (count : cs.length ≤ 246) :
    room m cs := by
  have k := (sizes g (by omega)).1
  intro _
  omega

theorem writeRead (g : Graph h 0 cs ws ys) (count : cs.length ≤ 255)
    (ne : cs ≠ []) (space : room m cs) (d : ∀ y ∈ ys, validDepth lim y)
    (v : Parent.labels h) (small : lim < 65536) (back : Bool) :
    readMode m h back lim (encode m cs) = some (cs,ys) := by
  have a : cs.all allowed = true :=
    List.all_eq_true.mpr fun c hc => (allowedIff _).mpr (scopeOfGraph g c hc)
  unfold readMode encode
  rw [Layered.roundtrip _ _ _ _ _ _ _ (fitsGraph g count)]
  simp only [Option.bind_eq_bind,Option.bind_some]
  split
  · rw [(shape g).2.2,Option.bind_some,build g v small back]
    split
    · rfl
    · contradiction
  · rename_i no;exact False.elim (no ⟨trivial,ne,a,space⟩)

theorem readWrite (bytes : Inverse.Bytes raw)
    (success : readMode m h back lim raw = some (cs,ys)) :
    encode m cs = raw ∧ cs ≠ [] ∧ cs.length ≤ 255 ∧ room m cs ∧
      (∃ ws, Graph h 0 cs ws ys) ∧ ∀ y ∈ ys, validDepth lim y := by
  obtain ⟨⟨rs,items⟩,p,e⟩ := Option.bind_eq_some_iff.mp success
  dsimp only at e
  split at e
  · rename_i gate
    obtain ⟨rfl,ne,a,space⟩ := gate
    obtain ⟨wires,proj,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨table,built,e⟩ := Option.bind_eq_some_iff.mp e
    cases e
    have fit : Layered.fits 1 2 [0] cs := by
      unfold Layered.parse at p
      split at p
      · rename_i roots' cs' q
        split at p
        · cases p
          exact Normal.candidateFit bytes (by unfold Inverse.Widths;decide) q
        contradiction
      contradiction
    have both : Layered.build h false lim 0 wires = some ys := by
      cases back
      · exact built
      rw [Layered.agree]
      exact built
    have familyOk : ∀ c ∈ cs, family c :=
      fun c hc => (allowedIff _).mp (List.all_eq_true.mp a c hc)
    obtain ⟨g,d⟩ := recoverTable familyOk fit.2.2.2.2.2.2.2.2 proj both
    have count := fit.2.2.2.2.1
    exact ⟨Layered.exactFrame _ _ _ _ _ _ _ _ p,ne,by simp at count;omega,space,⟨_,g⟩,d⟩
  contradiction

theorem convert (bytes : Inverse.Bytes raw)
    (success : readMode m h back lim raw = some (cs,ys))
    (v : Parent.labels h) (small : lim < 65536)
    (dst : Mode) (space : room dst cs) (dir : Bool) :
    readMode dst h dir lim (encode dst cs) = some (cs,ys) ∧ encode m cs = raw := by
  obtain ⟨eq,ne,count,_,⟨ws,g⟩,d⟩ := readWrite bytes success
  exact ⟨writeRead g count ne space d v small dir,eq⟩

theorem strictGate (bytes : Inverse.Bytes raw)
    (success : readMode m h back lim raw = some (cs,ys)) :
    Layered.load h back lim m.idx m.crc m.cache 1 2 raw =
      (ys.head?.bind fun y => if y.1 = 0 then some [y] else none) := by
  obtain ⟨eq,_,count,space,⟨ws,g⟩,_⟩ := readWrite bytes success
  obtain ⟨⟨rs,items⟩,p,e⟩ := Option.bind_eq_some_iff.mp success
  dsimp only at e
  split at e
  · rename_i gate
    obtain ⟨rfl,ne,a,bound⟩ := gate
    obtain ⟨wires,proj,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨table,built,e⟩ := Option.bind_eq_some_iff.mp e
    cases e
    have length := (fitsGraph g count).2.2.2.2.2.2.1
    have fits := entriesFit m ([0] ++ cs.flatMap (fun c => c.1.refs)) cs 0 0
      (by simp [-List.length_flatMap] at length;omega) (by simpa [room] using space)
    have checks := (List.all_eq_true (p:=fun k => decide (k < 256^2))).mpr
      (fun k hk => decide_eq_true (fits k hk))
    have legal : (m.cache && !m.idx) = false := by
      have := m.valid
      cases a : m.cache <;> simp [this,a]
    unfold Layered.load
    rw [p]
    simp only [Option.bind_eq_bind,Option.bind_some,legal,checks]
    cases ys <;> simp [proj,Layered.roots,built,Layered.children]
  contradiction

def transcode (src dst : Mode) (h : Hash) (back : Bool) (lim : Nat) (raw : List Nat) := do
  let (items,_) ← readMode src h back lim raw
  if dst.cache = true → (items.flatMap (Layered.wire 1)).length ≤ 32767 then
    pure (encode dst items)
  else none

theorem encoded (success : readMode m h back lim raw = some (cs,ys))
    (dst : Mode) (space : room dst cs) :
    transcode m dst h back lim raw = some (encode dst cs) := by
  unfold transcode
  rw [success]
  simp only [Option.bind_eq_bind,Option.bind_some]
  split
  · rfl
  · contradiction

-- Transcoding back restores the source bytes, including index and CRC bytes.
-- A second conversion into the same mode is idempotent.
theorem roundtrip (bytes : Inverse.Bytes raw)
    (success : readMode m h back lim raw = some (cs,ys))
    (v : Parent.labels h) (small : lim < 65536)
    (dst : Mode) (space : room dst cs) (dir : Bool) :
    ∃ out, transcode m dst h back lim raw = some out ∧
      transcode dst m h dir lim out = some raw ∧
      transcode dst dst h dir lim out = some out := by
  obtain ⟨eq,_,_,src,_,_⟩ := readWrite bytes success
  have e := (convert bytes success v small dst space dir).1
  exact ⟨_,encoded success dst space,(encoded e m src).trans (congrArg some eq),encoded e dst space⟩
end Cells.SharedGraph
#print axioms Cells.SharedGraph.entriesFit
#print axioms Cells.SharedGraph.fitsGraph
#print axioms Cells.SharedGraph.shortRoom
#print axioms Cells.SharedGraph.writeRead
#print axioms Cells.SharedGraph.readWrite
#print axioms Cells.SharedGraph.convert
#print axioms Cells.SharedGraph.strictGate
#print axioms Cells.SharedGraph.encoded
#print axioms Cells.SharedGraph.roundtrip

-- Exercise transcoding with repeated references and a truncated input.
open Cells.SharedGraph in
#guard
  let src : Mode := ⟨false,false,false,by decide⟩
  let dst : Mode := ⟨true,true,true,by decide⟩
  let xs := [ordinary [] [1] [1,1],ordinary [] [2] []]
  transcode src dst (fun _ => List.replicate 32 0) false 8 (encode src xs) == some (encode dst xs)
open Cells.SharedGraph in
#guard
  let m : Mode := ⟨true,true,true,by decide⟩
  let raw := encode m [ordinary [] [2] []]
  (readMode m (fun _ => List.replicate 32 0) true 8 raw.dropLast).isNone
