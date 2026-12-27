import Steps
import Accumulate
namespace Steps
open Bounce

theorem readBytes (m : Mem) (n a v : Nat) (hv : v < 256^n)
 (h : ∀ j, j < n → m (a+j) = v / 256^j % 256) : load m a n = v := by
 induction n generalizing a v with
 | zero => simp only [Nat.pow_zero] at hv; simp [load, show v = 0 by omega]
 | succ n ih =>
   have hd : v/256 < 256^n := by
     rwa [Nat.div_lt_iff_lt_mul (by decide : 0 < 256), ← Nat.pow_succ]
   have hr : ∀ j, j < n → m (a+1+j) = v/256 / 256^j % 256 := by
     intro j hj
     rw [show a+1+j = a+(j+1) by omega,h (j+1) (by omega),Nat.div_div_eq_div_mul,
       Nat.pow_succ,Nat.mul_comm 256]
   have h0 := h 0 (by omega)
   simp at h0
   rw [load,ih (a+1) (v/256) hd hr,h0]
   omega

theorem readPair (e : Entry) (d : Nat) :
 let r := spec (t e) (f e) e.base d
 let m := (finish e r).mem
 load m (e.base+24) 8 = r.remaining ∧ load m r.source 8 = r.collected := by
 let r := spec (t e) (f e) e.base d
 have hr : r.remaining < 256^8 := Nat.mod_lt _ (by decide : 0 < W)
 have hc : r.collected < 256^8 := Nat.mod_lt _ (by decide : 0 < W)
 exact ⟨readBytes _ _ _ _ hr (fun j hj => (written e r j hj).1),
        readBytes _ _ _ _ hc (fun j hj => (written e r j hj).2)⟩

theorem readConserved (e : Entry) (h : ∀ i, e.mem i < 256) (hf : f e ≤ 65536)
 (d : Nat) :
 let v := finish e (spec (t e) (f e) e.base d)
 load v.mem v.src 8 + load v.mem (e.base+24) 8 = t e := by
 have ht : t e < W := loadBound e.mem h 8 (e.base+24)
 let r := spec (t e) (f e) e.base d
 let m := (finish e r).mem
 change load m r.source 8 + load m (e.base+24) 8 = t e
 rw [(readPair e d).2,(readPair e d).1]
 exact conserved ht hf e.base d

#print axioms readBytes
#print axioms readPair
#print axioms readConserved

open Accumulate
def posted (old : List Int) (v : View) :=
 norm (add old (make (load v.mem v.src 8))) 0

def accounting (old : List Int) (e : Entry) (v : View) :=
 valid (posted old v) ∧ (posted old v).length ≤ 4 ∧
 value (posted old v) + (load v.mem (e.base+24) 8 : Int) = value old + t e

theorem post (old : List Int) (ho : valid old) (hl : old.length ≤ 3)
 (e : Entry) (h : ∀ i, e.mem i < 256) (hf : f e ≤ 65536) (d : Nat) :
 accounting old e (finish e (spec (t e) (f e) e.base d)) := by
 let r := spec (t e) (f e) e.base d
 let v := finish e r
 have hp : posted old v = collect old r := by
   change norm (add old (make (load (finish e r).mem r.source 8))) 0 = _
   rw [(readPair e d).2]
   rfl
 have hc := capacity old ho hl r (Nat.mod_lt _ (by decide : 0 < W))
 change valid (posted old v) ∧ (posted old v).length ≤ 4 ∧ _
 rw [hp]
 refine ⟨hc.1,hc.2,?_⟩
 change value (collect old r) + (load v.mem (e.base+24) 8 : Int) = _
 rw [credit]
 have hh : r.collected + load v.mem (e.base+24) 8 = t e := by
   rw [← (readPair e d).2]
   exact readConserved e h hf d
 omega

theorem bothPosted (old : List Int) (ho : valid old) (hl : old.length ≤ 3)
 (e : Entry) (h : ∀ i, e.mem i < 256) (hf : f e ≤ 65536) (a b c d g : Nat) :
 let s : Cpu := ⟨e.mem,a,b,c,d,g⟩
 (∃ v, (run (xstep e) s xt).map obs = some v ∧ accounting old e v) ∧
 (∃ v, (run (astep e) s atc).map obs = some v ∧ accounting old e v) := by
 obtain ⟨hx,ha⟩ := released e a b c d g h
 dsimp only
 rw [hx,ha]
 exact ⟨⟨_,rfl,post old ho hl e h hf _⟩,⟨_,rfl,post old ho hl e h hf _⟩⟩

#print axioms post
#print axioms bothPosted
end Steps
