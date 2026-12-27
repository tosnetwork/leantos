namespace ReplaySlices
open Machine
open ReplayBuilder (applyArg applyOK)
abbrev Out := Nat × List Int

def room (quiet : Bool) (n r x y : Nat) : Out :=
  let fits := common_sliceCapacity n r x y
  (common_sliceFault quiet fits,if quiet then [if fits then -1 else 0] else [])

theorem roomExact (quiet : Bool) (n r x y : Nat) :
    room quiet n r x y = Capacity.check quiet n r x y := by
  simp only [room,common_sliceCapacity,common_sliceFault,Capacity.check]
  grind

def keys : List Nat := [1,2,3,5,6,7,9,10,11]

def capacity (k t n r x y : Nat) : Out :=
  let pair := k < 8 ∧ k%4 = 3
  if t = 0 ∨ (k < 8 ∧ x = 0) ∨ (pair ∧ y = 0) then (2,[])
  else if pair ∧ applyArg y 4 ≠ 0 then (applyArg y 4,[])
  else if k < 8 ∧ applyArg x 1023 ≠ 0 then (applyArg x 1023,[])
  else if t ≠ 2 then (7,[])
  else if k = 11 then (0,[Int.ofNat n,Int.ofNat r])
  else if k ≥ 9 then (0,[if k = 9 then Int.ofNat n else Int.ofNat r])
  else room (decide (5 ≤ k ∧ k ≤ 7)) n r (if k%4 = 2 then 0 else x-3)
    (if pair then y-3 else if k%4 = 2 then x-3 else 0)

theorem capacityExact (k t n r x y : Nat) (hk : k ∈ keys) (hx : x < 2^32) (hy : y < 2^32) :
    capacity k t n r x y = Capacity.step k t n r x y := by
  simp only [capacity,applyOK x 1023 hx (by decide),applyOK y 4 hy (by decide),roomExact]
  simp [keys] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Capacity.step]

def splitLoad (pre q : Bool) (n r w : Nat) : Out :=
  let fits := decide (w ≤ n)
  let count := common_loadSlices pre fits
  let part := if fits then [0,Int.ofNat w,0,0] else []
  let rest := if (fits || q) && decide (count > fits.toNat) then [if fits then Int.ofNat w else 0,Int.ofNat n,0,Int.ofNat r] else []
  (common_sliceFault q fits, part ++ rest ++ if q then [if fits then -1 else 0] else [])

-- A strict short read raises 9 before the driver prints any slice.
theorem splitExact (pre q : Bool) (n r w : Nat) :
    splitLoad pre q n r w = Loads.split pre q n r w := by
  cases pre <;> cases q <;> by_cases h : w ≤ n <;>
    simp [splitLoad,common_loadSlices,common_sliceFault,Loads.split,h]

def load (dyn pre q : Bool) (t n r a : Nat) : Out :=
  if !dyn && decide (a > 255) then (6,[])
  else if t = 0 ∨ (dyn ∧ a = 0) then (2,[])
  else if dyn ∧ applyArg a 1023 ≠ 0 then (applyArg a 1023,[])
  else if t ≠ 2 then (7,[])
  else splitLoad pre q n r (if dyn then a-3 else common_loadWidth a)

theorem loadExact (dyn pre q : Bool) (t n r a : Nat) (ha : a < 2^32) :
    load dyn pre q t n r a = Loads.step dyn pre q t n r a := by
  simp only [load,applyOK a 1023 ha (by decide),Loads.step,common_loadWidth,splitExact]

def charge (b g : Nat) (o : Out) := ReplayCells.opened b g (false,o)

theorem chargeExact (b g : Nat) (o : Out) :
    charge b g o =
    let (code,gas,_) := Literal.run b g (o.1,none)
    (code,gas,if code = 0 then o.2 else if code = 14 then [Int.ofNat gas] else [0]) := by
  simp [charge,ReplayCells.openedExact,OpenCell.run]

def loads (raw : Bool) (k g t n r a : Nat) :=
  let dyn := decide (k < 28)
  let mode := if k = 214 then 0 else k%4
  let pre := mode%2 == 1
  let quiet := decide (mode ≥ 2)
  let base := if k = 214 ∨ dyn then 26 else 34
  if raw then charge base g (load dyn pre quiet t n r a)
  else
    let o := Loads.step dyn pre quiet t n r a
    let (code,gas,_) := Literal.run base g (o.1,none)
    (code,gas,if code = 0 then o.2 else if code = 14 then [Int.ofNat gas] else [0])

theorem loadsExact (k g t n r a : Nat) (ha : a < 2^32) :
    loads true k g t n r a = loads false k g t n r a := by
  simp [loads,loadExact _ _ _ _ _ _ _ ha,chargeExact]
end ReplaySlices
#print axioms ReplaySlices.roomExact
#print axioms ReplaySlices.capacityExact
#print axioms ReplaySlices.splitExact
#print axioms ReplaySlices.loadExact
#print axioms ReplaySlices.chargeExact
#print axioms ReplaySlices.loadsExact
