import Read
-- The caller supplies the memory and register state for each event.
-- The accumulator and the sum of remainders are threaded through batch.
namespace Chain
open Steps Accumulate

abbrev Limit : Int := 1329227995784915872903807060280344576

def strip : List Int → List Int
 | [] => []
 | x::xs => let ys := strip xs; if x = 0 ∧ ys = [] then [] else x::ys

def canonical (xs : List Int) : List Int :=
 let ys := strip xs
 if ys = [] then [0] else ys

theorem same (xs : List Int) : value (strip xs) = value xs ∧
 (valid xs → valid (strip xs)) := by
 induction xs with
 | nil => exact ⟨rfl,id⟩
 | cons x xs ih =>
   rw [strip]
   dsimp only
   split
   · rename_i h
     rw [value,value, ← ih.1,h.2,h.1]
     simp [value,valid]
   · constructor
     · rw [value,value,ih.1]
     · intro h z hz
       rcases List.mem_cons.mp hz with h'|h'
       · exact h z (by simp [h'])
       exact ih.2 (fun t ht => h t (by simp [ht])) z h'

theorem splitDigit {x : Int} {xs : List Int} (h : valid (x::xs)) :
 -H ≤ x ∧ x < H ∧ valid xs := by
 exact ⟨(h x (by simp)).1,(h x (by simp)).2,fun t ht => h t (by simp [ht])⟩

theorem zero (xs : List Int) (h : valid xs) (hz : value xs = 0) : strip xs = [] := by
 induction xs with
 | nil => rfl
 | cons x xs ih =>
   obtain ⟨ha,hb,hc⟩ := splitDigit h
   unfold H at ha hb
   rw [value] at hz
   unfold B at hz
   have ht : value xs = 0 := by omega
   simp [strip,ih hc ht,show x = 0 by omega]

theorem width (xs : List Int) (h : valid xs) (lo : 0 ≤ value xs) (hi : value xs < Limit) :
 (strip xs).length ≤ 3 := by
 cases xs with
 | nil => decide
 | cons x xs =>
   obtain ⟨hx,hy,hxs⟩ := splitDigit h
   cases xs with
   | nil => simp only [strip]; split <;> simp
   | cons y ys =>
     obtain ⟨ha,hb,hys⟩ := splitDigit hxs
     cases ys with
     | nil => simp only [strip]; split <;> simp <;> split <;> simp
     | cons z zs =>
       obtain ⟨hc,hd,hzs⟩ := splitDigit hys
       simp only [value,B,Limit] at lo hi
       unfold H at hx hy ha hb hc hd
       have hz : value zs = 0 := by omega
       simp only [strip,zero zs hzs hz]
       repeat' first | split | simp

theorem close (xs : List Int) (h : valid xs) (lo : 0 ≤ value xs) (hi : value xs < Limit) :
 valid (canonical xs) ∧ value (canonical xs) = value xs ∧
 (canonical xs).length ≤ 3 ∧ canonical xs ≠ [] := by
 have hv := (same xs).1
 have hw := width xs h lo hi
 unfold canonical
 dsimp only
 split
 · rename_i e
   rw [e] at hv
   simp [valid,H,← hv,value]
 · exact ⟨(same xs).2 h,hv,hw,by assumption⟩

structure Event where
 e : Entry
 arm : Bool
 a : Nat
 b : Nat
 c : Nat
 d : Nat
 g : Nat

def execute (p : Event) : Option View :=
 let s : Cpu := ⟨p.e.mem,p.a,p.b,p.c,p.d,p.g⟩
 if p.arm then (run (astep p.e) s atc).map obs else (run (xstep p.e) s xt).map obs

def charge (p : Event) : Int :=
 ((Bounce.spec (t p.e) (f p.e) 0 0).collected : Int)

def good (p : Event) := (∀ i, p.e.mem i < 256) ∧ f p.e ≤ 65536

theorem one (p : Event) (hp : good p) (xs : List Int) (hx : valid xs)
 (hw : xs.length ≤ 3) :
 ∃ v, execute p = some v ∧ accounting xs p.e v ∧
 value (posted xs v) = value xs + charge p := by
 have aux (d : Nat) :
     let r := Bounce.spec (t p.e) (f p.e) p.e.base d
     let v := finish p.e r
     accounting xs p.e v ∧ value (posted xs v) = value xs + charge p := by
   refine ⟨post xs hx hw p.e hp.1 hp.2 d,?_⟩
   let r := Bounce.spec (t p.e) (f p.e) p.e.base d
   change value (norm (add xs (make (load (finish p.e r).mem r.source 8))) 0) = _
   rw [(readPair p.e d).2]
   exact credit xs r
 obtain ⟨h1,h2⟩ := released p.e p.a p.b p.c p.d p.g hp.1
 unfold execute
 dsimp only
 split
 · exact ⟨_,h2,aux _⟩
 · exact ⟨_,h1,aux _⟩

def fees : List Event → Int
 | [] => 0
 | p::ps => charge p + fees ps

def funds : List Event → Int
 | [] => 0
 | p::ps => (t p.e : Int) + funds ps

def batch (xs : List Int) : List Event → Option (List Int × Int)
 | [] => some (xs,0)
 | p::ps => do
   let v ← execute p
   let (ys,z) ← batch (canonical (posted xs v)) ps
   return (ys,(load v.mem (p.e.base+24) 8 : Int)+z)

theorem positive (ps : List Event) : 0 ≤ fees ps := by
 induction ps with
 | nil => exact Int.le_refl 0
 | cons p ps ih => rw [fees]; exact Int.add_nonneg (Int.natCast_nonneg _) ih

theorem path (ps : List Event) (hp : ∀ p ∈ ps, good p)
 (xs : List Int) (hx : valid xs) (hw : xs.length ≤ 3) (lo : 0 ≤ value xs)
 (hi : value xs + fees ps < Limit) :
 ∃ ys z, batch xs ps = some (ys,z) ∧ valid ys ∧ ys.length ≤ 3 ∧
 value ys = value xs + fees ps ∧ value ys + z = value xs + funds ps := by
 induction ps generalizing xs with
 | nil => exact ⟨xs,0,rfl,hx,hw,by simp [fees],rfl⟩
 | cons p ps ih =>
   obtain ⟨v,hv,⟨ha,_,hc⟩,he⟩ := one p (hp p (by simp)) xs hx hw
   rw [fees] at hi
   have hp0 := positive ps
   have hc0 : 0 ≤ charge p := Int.natCast_nonneg _
   obtain ⟨hh,hs,hl,_⟩ := close _ ha (by omega) (by omega)
   obtain ⟨ys,z,hr,hy,hw',he',ht⟩ := ih (fun q hq => hp q (by simp [hq]))
     _ hh hl (by omega) (by omega)
   refine ⟨ys,(load v.mem (p.e.base+24) 8 : Int)+z,?_,hy,hw',?_,?_⟩
   · simp [batch,hv,hr]
   · rw [fees]; omega
   · rw [funds]; omega
end Chain
#print axioms Chain.same
#print axioms Chain.splitDigit
#print axioms Chain.zero
#print axioms Chain.width
#print axioms Chain.close
#print axioms Chain.one
#print axioms Chain.positive
#print axioms Chain.path
