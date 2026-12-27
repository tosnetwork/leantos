namespace ReplayVarInt
open Machine
open ReplayInteger (allowed gate payload payloadOK parse rawWord)
open ReplayStore (Out pay payOK)
open ReplayVarLoad (load loadOK)
open Machine.Comparison
def startBits (w m : Nat) : List Int :=
  (List.range w).map fun i => if m.testBit (w-i-1) then 1 else 0

theorem prefixOK (w m : Nat) :
    startBits w m = IntegerStore.payload false w (Int.ofNat m) := by
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  dsimp only [IntegerStore.index]
  have e : ((Int.ofNat m % 2^w).toNat) = m % 2^w := by
    rw [← Int.toNat_natCast (m % 2^w),Int.natCast_emod,Int.natCast_pow]
    rfl
  simp only [e,Nat.testBit_mod_two_pow]
  simp [show w-i-1 = w-1-i by omega,show w-1-i < w by omega]

def variableStore (k n : Nat) (sg : Bool) (xs : List Int) (s : Int) : Out :=
  let w := if k ≤ 3 then 4 else 5
  let m := (ReplayInteger.bitWidth xs s sg + 7)/8
  if !allowed sg xs s (if k < 4 then 120 else 248) then (5,[0])
  else if n+(m*8+w) ≤ 1023 then (0,startBits w m ++ payload false (m*8) xs s)
  else (8,[0])

theorem varWriteOK {xs : List Int} {s : Int} (h : ready xs s) (k n : Nat) (sg : Bool) :
    variableStore k n sg xs s = VarInteger.store sg (VarInteger.width k) n (number xs s) := by
  let x := number xs s
  have w : (if k ≤ 3 then 4 else 5 : Nat) = VarInteger.width k := by
    unfold VarInteger.width; split <;> split <;> omega
  have eq : (ReplayInteger.bitWidth xs s sg + 7)/8 = VarInteger.bytes sg x := by
    rw [ReplayInteger.bitWidthExact _ _ _ h];rfl
  have b : VarInteger.bytes sg x * 8 ≤ 264 := by
    have := ReplayWidth.fits16 xs s sg
    rw [←eq];omega
  dsimp [x] at eq b
  unfold variableStore VarInteger.store
  rw [w,eq]
  by_cases f : Bits.fits sg (if k < 4 then 120 else 248) x
  · have a := (gate h sg _).mpr f
    have j := VarInteger.enough sg k x f
    dsimp [x] at j
    simp only [a,Bool.not_true,Bool.false_eq_true,ite_false,j,
      payloadOK h false _ b (by simp),prefixOK]
    rw [Nat.mul_comm (VarInteger.bytes sg (number xs s)) 8]
    split <;> split <;> first | rfl | omega
  · have a := Bool.eq_false_iff.mpr (mt (gate h sg _).mp f)
    have j : VarInteger.lengthFor sg (VarInteger.width k) x = none := by
      cases e : VarInteger.lengthFor sg (VarInteger.width k) x with
      | none => rfl
      | some m => exact False.elim (f ((VarInteger.precisely sg k x).mp ⟨m,e⟩))
    dsimp [x] at j
    simp [a,j]

def varPrep (k t : Nat) : List Nat :=
  if k%4 ≥ 2 ∧ t ≥ 2 then
    (if t ≠ 4 then [18,18] else []) ++ [if t = 5 then 26 else 18]
  else []

theorem varPrepOK (k t : Nat) : varPrep k t = VarInteger.setup k t := by
  unfold varPrep VarInteger.setup
  by_cases h : k%4 < 2 ∨ t < 2
  · rw [ite_eq_right (by omega),ite_eq_left h]
  rw [ite_eq_left (by omega),ite_eq_right h]
  by_cases a : t = 4
  · subst t;rfl
  simp [a]
  split <;> rfl

def varStep (k t n r : Nat) (xs : List Int) (s : Int) (bits : List Nat) : Out :=
  let store := k%4 ≥ 2
  let sg := k%2 == 1
  if t = 0 ∨ (store ∧ t = 1) then (2,[0])
  else if t = 1 ∨ t = 3 ∨ t = 4 then (7,[0])
  else if store then
    if t = 5 then (5,[0]) else variableStore k n sg xs s
  else load sg (if k ≤ 3 then 4 else 5) r bits

def varRow (k g t n r : Nat) (xs : List Int) (s : Int) (bits : List Nat) :=
  pay g 26 (varPrep k t) (varStep k t n r xs s bits)

theorem varOK (k g t n r : Nat) (xs : List Int) (s : Int) (bits : List Nat)
    (u : k%4 ≥ 2 → ready xs s)
    (l : k%4 < 2 → Numbers.binary bits ∧ bits.length = n ∧ t ≤ 2) :
    varRow k g t n r xs s bits = VarInteger.run k g t n r (number xs s) bits := by
  have eq : varStep k t n r xs s bits = VarInteger.step k t n r (number xs s) bits := by
    by_cases h : k%4 < 2
    · have p := (l h).1
      have b := (l h).2.2
      have e : t ≠ 3 := by omega
      have a : t ≠ 4 := by omega
      simp [varStep,VarInteger.step,h,Nat.not_le_of_gt h,e,a,loadOK _ (if k < 4 then 4 else 5) _ _ p (by split <;> decide),
        VarInteger.width,show k ≤ 3 ↔ k < 4 by omega]
    · have p := Nat.le_of_not_lt h
      have e : (t = 0 ∨ t = 1) ↔ t < 2 := by omega
      simp [varStep,VarInteger.step,h,p,e,varWriteOK (u p)]
      split
      · rfl
      have z : t ≠ 1 := by omega
      simp [z]
  rw [varRow,eq,varPrepOK,payOK]
  rfl
theorem variableWire (k g t n r : Nat) (bs : List Nat)
    (store : k%4 ≥ 2 → bs.length = 33 ∧ (∀ a ∈ bs, a ≤ 255) ∧ (bs[32]? = some 0 ∨ bs[32]? = some 255))
    (load : k%4 < 2 → Numbers.binary bs ∧ bs.length = n ∧ t ≤ 2) :
    varRow k g t n r ((bs.take 32).map Int.ofNat) (Int.ofNat (bs[32]?.getD 0)) bs =
      VarInteger.run k g t n r (if k%4 ≥ 2 then parse bs else 0) bs := by
  have a := fun (h : k%4 ≥ 2) => rawWord bs (store h).1 (store h).2.1 (store h).2.2
  rw [varOK _ _ _ _ _ _ _ _ (fun h => (a h).1) load]
  by_cases b : k%4 ≥ 2
  · rw [ite_eq_left b,(a b).2]
  simp [VarInteger.run,VarInteger.step,show k%4 < 2 by omega]
end ReplayVarInt
#print axioms ReplayVarInt.prefixOK
#print axioms ReplayVarInt.varWriteOK
#print axioms ReplayVarInt.varPrepOK
#print axioms ReplayVarInt.varOK
#print axioms ReplayVarInt.variableWire
