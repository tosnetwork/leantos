import Bounce
-- Concrete instruction fragments for the two ranges listed in OPT.md.
-- src and dst describe call arguments. The final ARM64 add reuses x8,
-- so total after that step is a saved value, not a live register.
namespace Steps
open Bounce

abbrev Mem := Nat → Nat
def load (m : Mem) (a : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => m a + 256 * load m (a+1) n
def store (m : Mem) (a v i : Nat) : Nat :=
 if a ≤ i ∧ i < a+8 then v / 256^(i-a) % 256 else m i

structure Cpu where
 mem : Mem
 total : Nat
 low : Nat
 high : Nat
 src : Nat
 dst : Nat

structure Entry where
 mem : Mem
 base : Nat
 price : Nat
 frame : Nat

def t (e : Entry) := load e.mem (e.base+24) 8
def f (e : Entry) := load e.mem (e.price+28) 4

def xstep (e : Entry) (s : Cpu) : List Nat → Option Cpu
 | [73,139,78,24] => some {s with total := load s.mem (e.base+24) 8}
 | [67,139,68,39,28] => some {s with low := load s.mem (e.price+28) 4}
 | [72,247,225] => some {s with low := s.low*s.total%W, high := s.low*s.total/W%W}
 | [72,15,164,194,48] => some {s with high := (s.high*2^48+s.low/2^16)%W}
 | [73,141,118,32] => some {s with src := e.base+32}
 | [73,137,86,32] => some {s with mem := store s.mem (e.base+32) s.high}
 | [72,41,209] => some {s with total := (s.total+W-s.high)%W}
 | [73,137,78,24] => some {s with mem := store s.mem (e.base+24) s.total}
 | [72,141,189,80,255,255,255] => some {s with dst := e.frame-176}
 | _ => none

def astep (e : Entry) (s : Cpu) : List Nat → Option Cpu
 | [136,14,64,249] => some {s with total := load s.mem (e.base+24) 8}
 | [233,30,64,185] => some {s with high := load s.mem (e.price+28) 4}
 | [224,3,20,170] => some {s with src := e.base}
 | [42,125,8,155] => some {s with low := s.high*s.total%W}
 | [41,125,200,155] => some {s with high := s.high*s.total/W%W}
 | [41,65,202,147] => some {s with high := (s.high*W+s.low)/2^16%W}
 | [8,1,9,203] => some {s with total := (s.total+W-s.high)%W}
 | [9,12,2,248] => some {s with src := s.src+32, mem := store s.mem (s.src+32) s.high}
 | [136,14,0,249] => some {s with mem := store s.mem (e.base+24) s.total}
 | [232,3,3,145] => some {s with dst := e.frame+192}
 | _ => none

abbrev Trace := List (List Nat)
def xt : Trace := [[73,139,78,24],[67,139,68,39,28],[72,247,225],[72,15,164,194,48],
 [73,141,118,32],[73,137,86,32],[72,41,209],[73,137,78,24],[72,141,189,80,255,255,255]]
def atc : Trace := [[136,14,64,249],[233,30,64,185],[224,3,20,170],[42,125,8,155],
 [41,125,200,155],[41,65,202,147],[8,1,9,203],[9,12,2,248],[136,14,0,249],[232,3,3,145]]
theorem bytes : xt.flatten = xcode ∧ atc.flatten = acode := by decide

def run (step : Cpu → List Nat → Option Cpu) (s : Cpu) : Trace → Option Cpu
 | [] => some s
 | op :: ops => (step s op).bind fun r => run step r ops

structure View where
 mem : Mem
 src : Nat
 dst : Nat

def obs (s : Cpu) : View := ⟨s.mem,s.src,s.dst⟩
def finish (e : Entry) (r : Result) : View :=
 ⟨store (store e.mem (e.base+32) r.collected) (e.base+24) r.remaining,r.source,r.destination⟩

theorem xrun (e : Entry) (a b c d g : Nat) (ht : t e < W) (hf : f e < 4294967296) :
 (run (xstep e) ⟨e.mem,a,b,c,d,g⟩ xt).map obs =
 some (finish e (spec (t e) (f e) e.base (e.frame-176))) := by
 rw [← irSpec ht hf, ← x86IR]
 rfl

theorem arun (e : Entry) (a b c d g : Nat) (ht : t e < W) (hf : f e < 4294967296) :
 (run (astep e) ⟨e.mem,a,b,c,d,g⟩ atc).map obs =
 some (finish e (spec (t e) (f e) e.base (e.frame+192))) := by
 rw [← irSpec ht hf, ← armIR]
 rfl

theorem untouched (e : Entry) (r : Result) (i : Nat) (h : i < e.base+24 ∨ e.base+40 ≤ i) :
 (finish e r).mem i = e.mem i := by
 simp only [finish, store]
 split
 · omega
 split
 · omega
 rfl

theorem loadBound (m : Mem) (h : ∀ i, m i < 256) (n a : Nat) :
 load m a n < 256^n := by
 induction n generalizing a with
 | zero => simp [load]
 | succ n ih =>
   rw [load,Nat.pow_succ]
   have := h a
   specialize ih (a+1)
   omega

theorem released (e : Entry) (a b c d g : Nat) (h : ∀ i, e.mem i < 256) :
 (run (xstep e) ⟨e.mem,a,b,c,d,g⟩ xt).map obs =
 some (finish e (spec (t e) (f e) e.base (e.frame-176))) ∧
 (run (astep e) ⟨e.mem,a,b,c,d,g⟩ atc).map obs =
 some (finish e (spec (t e) (f e) e.base (e.frame+192))) := by
 have ht : t e < W := loadBound e.mem h 8 (e.base+24)
 have hf : f e < 4294967296 := loadBound e.mem h 4 (e.price+28)
 exact ⟨xrun e a b c d g ht hf, arun e a b c d g ht hf⟩

theorem written (e : Entry) (r : Result) (j : Nat) (hj : j < 8) :
 (finish e r).mem (e.base+24+j) = r.remaining / 256^j % 256 ∧
 (finish e r).mem (e.base+32+j) = r.collected / 256^j % 256 := by
 simp only [finish,store]
 rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
 simp

#print axioms bytes
#print axioms xrun
#print axioms arun
#print axioms untouched
#print axioms loadBound
#print axioms released
#print axioms written
end Steps
