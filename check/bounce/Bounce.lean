import Std
namespace Bounce

abbrev W := 18446744073709551616
abbrev D := 340282366920938463463374607431768211456

structure Result where
  remaining : Nat
  collected : Nat
  source : Nat
  destination : Nat
deriving DecidableEq

def out (total part base dst : Nat) : Result :=
  ⟨(total+W-part)%W,part,base+32,dst⟩

def spec (total frac base dst : Nat) :=
  out total (total*frac/65536%W) base dst

def ir (total frac base dst : Nat) :=
  out total ((frac*total%D)/65536%W) base dst

def arm (total frac base sp : Nat) :=
  let x10 := frac*total%W
  let x9 := frac*total/W%W
  let part := (x9*W+x10)/65536%W
  out total part base (sp+192)

def x86 (total frac base rbp : Nat) :=
  let rax := frac*total%W
  let rdx := frac*total/W%W
  let part := (rdx*281474976710656 + rax/65536)%W
  out total part base (rbp-176)

theorem wide {t f : Nat} (ht : t < W) (hf : f < 4294967296) :
    f*t < 170141183460469231731687303715884105728 := by
  have h := Nat.mul_le_mul (Nat.le_of_lt hf) (Nat.le_of_lt ht)
  unfold W at h
  omega

theorem irSpec {t f : Nat} (ht : t < W) (hf : f < 4294967296) (b d : Nat) :
    ir t f b d = spec t f b d := by
  have h := wide ht hf
  rw [ir,Nat.mod_eq_of_lt (show f*t < D by unfold D; omega),Nat.mul_comm f t,spec]

theorem armIR (t f b sp : Nat) : arm t f b sp = ir t f b (sp+192) := by
  unfold arm ir W D
  dsimp
  congr 1
  omega

theorem x86IR (t f b rbp : Nat) : x86 t f b rbp = ir t f b (rbp-176) := by
  unfold x86 ir W D
  dsimp
  congr 1
  omega

theorem conserved {t f : Nat} (ht : t < W) (hf : f ≤ 65536) (b d : Nat) :
    (spec t f b d).collected + (spec t f b d).remaining = t := by
  have h : t*f/65536 ≤ t := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 65536)).mpr
    have h := Nat.mul_le_mul_left t hf
    omega
  unfold spec out W
  unfold W at ht
  dsimp
  omega
def xcode : List Nat := [73, 139, 78, 24, 67, 139, 68, 39, 28, 72, 247, 225, 72, 15, 164, 194, 48, 73, 141, 118, 32, 73, 137, 86, 32, 72, 41, 209, 73, 137, 78, 24, 72, 141, 189, 80, 255, 255, 255]
def acode : List Nat := [136, 14, 64, 249, 233, 30, 64, 185, 224, 3, 20, 170, 42, 125, 8, 155, 41, 125, 200, 155, 41, 65, 202, 147, 8, 1, 9, 203, 9, 12, 2, 248, 136, 14, 0, 249, 232, 3, 3, 145]
def dispatch (code : List Nat) (t f b frame : Nat) : Option Result :=
  if code = xcode then some (x86 t f b frame) else
  if code = acode then some (arm t f b frame) else none

theorem both {t f : Nat} (ht : t < W) (hf : f < 4294967296) (b sp rbp : Nat) :
    dispatch xcode t f b rbp = some (spec t f b (rbp-176)) ∧
    dispatch acode t f b sp = some (spec t f b (sp+192)) := by
  simp only [dispatch,ite_true,show acode ≠ xcode by decide,ite_false,x86IR,armIR,irSpec ht hf,true_and]

#print axioms wide
#print axioms irSpec
#print axioms armIR
#print axioms x86IR
#print axioms conserved
#print axioms both
end Bounce
