namespace ReplayWidth
open Machine Machine.Bits Machine.Literal
open ReplayInteger (bitWidth outerScan bitWidthExact)

def meter (c g f : Nat) :=
  if g < c then (14,c)
  else let u := c + if f = 0 then 5 else 50
       if g < u then (14,u) else (f,u)
def sizeFault (q bad : Bool) := if bad ∧ !q then 5 else 0

theorem fits16 (xs : List Int) (s : Int) (sgn : Bool) :
    bitWidth xs s sgn ≤ 257 := by
  rw [bitWidth,outerScan];exact sizeBound sgn xs s

theorem packed (xs : List Int) (s : Int) (sgn : Bool) :
    let w := bitWidth xs s sgn
    w%256 + 256*(w/256%256) = w := by
  have := fits16 xs s sgn
  dsimp only
  omega

abbrev Trial := Nat × Option Int
abbrev Answer := Nat × Nat × Option Int

def settle (c g : Nat) (t : Trial) : Answer :=
  let (status,gas) := meter c g t.1
  (status,gas,if status ≠ 0 then some (if status = 14 then gas else 0 : Nat) else t.2)

theorem paid (c g : Nat) (t : Trial) (small : t.1 ≠ 14) :
    settle c g t = run c g t := by
  unfold settle run meter
  by_cases h : g < c <;> by_cases f : t.1 = 0 <;> simp [h,f] <;>
    repeat' first | rfl | split | omega

def sizeTrial (op top : Nat) (q : Bool) (ys : List Int) (s : Int) : Trial :=
  if top = 0 then (2,none)
  else if top = 1 then (7,none)
  else
    let bad := decide (top = 2 ∨ op = 43 ∧ s ≠ 0)
    let w := bitWidth ys s (op == 42)
    (sizeFault q bad,if bad then none else some (w%256 + 256*(w/256%256) : Nat))

theorem trialSize (op imm left top : Nat) (q : Bool) (x : Int) (ys : List Int) (s : Int)
    (kind : op = 42 ∨ op = 43) (h : Comparison.ready ys s) :
    sizeTrial op top q ys s = Bits.step op imm left top x (Comparison.number ys s) q := by
  have sign : s ≠ 0 ↔ Comparison.number ys s < 0 := by rw [Ne,signTest h];omega
  have e : ∀ b, bitWidth ys s b % 256 + 256*(bitWidth ys s b / 256 % 256) =
      width b (Comparison.number ys s) := fun b => (packed ys s b).trans (bitWidthExact ys s b h)
  rcases kind with rfl|rfl <;> simp [sizeTrial,Bits.step,sign,sizeFault,e] <;> grind

def pre (left top : Nat) :=
  if left = 2 then (if top = 2 then 52 else 44) else if top = 2 then 26 else 0
end ReplayWidth
#print axioms ReplayWidth.fits16
#print axioms ReplayWidth.packed
#print axioms ReplayWidth.paid
#print axioms ReplayWidth.trialSize
