namespace ReplayWindow
open Machine
open ReplayBuilder (applyArg applyOK)

def window (k tag bits refs a b c d : Nat) : Nat × List Int :=
  let pair := k ≥ 0x30
  let both := k = 0x34
  let sub := both ∨ k = 0x24
  if tag = 0 ∨ a = 0 ∨ (pair ∧ b = 0) ∨ (sub ∧ c = 0) ∨ (both ∧ d = 0) then (2,[])
  else if both ∧ applyArg d 4 ≠ 0 then (applyArg d 4,[])
  else if sub ∧ applyArg c 1023 ≠ 0 then (applyArg c 1023,[])
  else if pair ∧ applyArg b 4 ≠ 0 then (applyArg b 4,[])
  else if applyArg a 1023 ≠ 0 then (applyArg a 1023,[])
  else if tag ≠ 2 then (7,[])
  else Windows.applyCut k ⟨0,bits⟩ ⟨0,refs⟩ (a-3) (if pair then b-3 else 0)
       (if sub then c-3 else 0) (if both then d-3 else 0)

theorem windowOK (k tag bits refs a b c d : Nat)
    (ha : a < 2^32) (hb : b < 2^32) (hc : c < 2^32) (hd : d < 2^32) :
    window k tag bits refs a b c d = Windows.step k tag bits refs a b c d := by
  unfold window Windows.step
  simp only [applyOK a 1023 ha (by decide), applyOK b 4 hb (by decide),
    applyOK c 1023 hc (by decide), applyOK d 4 hd (by decide)]

abbrev Out := Nat × List Int
abbrev Row := Nat × Nat × List Int

def bounds (m n x y : Nat) : Nat × Nat :=
  if m = 0 then (0,x) else if m = 1 then (x,n) else if m = 2 then (n-x,n)
  else if m = 3 then (0,n-x) else if m = 4 then (x,x+y) else (0,n)

theorem axis (m n x y : Nat) (h : x ≤ n) (u : m ≤ 4) :
    bounds m n x y =
      ((Windows.cut m ⟨0,n⟩ x y).start,(Windows.cut m ⟨0,n⟩ x y).stop) := by
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;>
    simp [bounds, Windows.cut, Windows.Span.stop] <;> omega

def frame (m n r x y z w : Nat) : List Int :=
  let (lo,hi) := bounds m n x z
  let (a,b) := bounds m r y w
  [Int.ofNat lo,Int.ofNat hi,Int.ofNat a,Int.ofNat b]

theorem frameOK (m n r x y z w : Nat) (h : x ≤ n) (g : y ≤ r) (u : m ≤ 4) :
    frame m n r x y z w =
      Windows.frame (Windows.cut m ⟨0,n⟩ x z) (Windows.cut m ⟨0,r⟩ y w) := by
  unfold frame
  rw [axis _ _ _ _ h u,axis _ _ _ _ g u]
  rfl

def cut (k n r x y z w : Nat) : Out :=
  if x + z ≤ n ∧ y + w ≤ r then
    let out := if k ≥ 54 then frame 0 n r x y z w ++ frame 1 n r x y z w
      else frame (k%16) n r x y z w
    (0,out ++ if k = 55 then [-1] else [])
  else if k = 55 then (0,[0,Int.ofNat n,0,Int.ofNat r,0]) else (9,[])

def allowedW (k : Nat) := (32 ≤ k ∧ k ≤ 36) ∨ (48 ≤ k ∧ k ≤ 55 ∧ k ≠ 53)

theorem cutOK (k n r x y z w : Nat) (hk : allowedW k) :
    cut k n r x y z w = Windows.applyCut k ⟨0,n⟩ ⟨0,r⟩ x y z w := by
  unfold allowedW at hk
  unfold cut Windows.applyCut
  dsimp only
  split
  · have hx : x ≤ n := by omega
    have hy : y ≤ r := by omega
    split
    · rename_i hs
      have p : k = 54 ∨ k = 55 := by omega
      rw [ite_eq_left p, frameOK _ _ _ _ _ _ _ hx hy (by decide), frameOK 1 _ _ _ _ _ _ hx hy (by decide)]
      rfl
    · have p : ¬(k = 54 ∨ k = 55) := by omega
      rw [ite_eq_right p, frameOK _ _ _ _ _ _ _ hx hy (by omega),ite_eq_right (show k ≠ 55 by omega), List.append_nil]
  · split <;> simp [Windows.frame,Windows.Span.stop]
def rawWindow (k tag bits refs a b c d : Nat) : Nat × List Int :=
  let pair := k ≥ 0x30
  let both := k = 0x34
  let sub := both ∨ k = 0x24
  if tag = 0 ∨ a = 0 ∨ (pair ∧ b = 0) ∨ (sub ∧ c = 0) ∨ (both ∧ d = 0) then (2,[])
  else if both ∧ applyArg d 4 ≠ 0 then (applyArg d 4,[])
  else if sub ∧ applyArg c 1023 ≠ 0 then (applyArg c 1023,[])
  else if pair ∧ applyArg b 4 ≠ 0 then (applyArg b 4,[])
  else if applyArg a 1023 ≠ 0 then (applyArg a 1023,[])
  else if tag ≠ 2 then (7,[])
  else cut k bits refs (a-3) (if pair then b-3 else 0)
       (if sub then c-3 else 0) (if both then d-3 else 0)

theorem rawOK (k tag n r a b c d : Nat) (hk : allowedW k)
    (ha : a < 2^32) (hb : b < 2^32) (hc : c < 2^32) (hd : d < 2^32) :
    rawWindow k tag n r a b c d = Windows.step k tag n r a b c d := by
  rw [← windowOK _ _ _ _ _ _ _ _ ha hb hc hd]
  unfold rawWindow window
  simp only [cutOK k _ _ _ _ _ _ hk]

def metered (g : Nat) (out : Out) : Row :=
  let used := 26 + if out.1 = 0 then 5 else 50
  let (s,t) := if g < 26 then (14,26) else if g < used then (14,used) else (out.1,used)
  (s,t,if s ≠ 0 then [if s = 14 then Int.ofNat t else 0] else out.2)

theorem meterOK (g : Nat) (out : Out) (h : out.1 ≠ 14) :
    metered g out = Capacity.run g out := by
  unfold metered Capacity.run Literal.run
  by_cases a : out.1 = 0 <;> simp [a] <;> split <;> first | (simp; done) | split <;> simp_all

theorem windowRow (g k tag n r a b c d : Nat) (hk : allowedW k)
    (ha : a < 2^32) (hb : b < 2^32) (hc : c < 2^32) (hd : d < 2^32) :
    metered g (rawWindow k tag n r a b c d) = Capacity.run g (Windows.step k tag n r a b c d) := by
  rw [rawOK _ _ _ _ _ _ _ _ hk ha hb hc hd]
  apply meterOK
  unfold Windows.step
  have hn (i j : Nat) : Capacity.arg i j ≠ 14 := by
    unfold Capacity.arg
    split <;> first | decide | split <;> decide
  dsimp only
  split <;> first | decide | skip
  split <;> first | exact hn _ _ | skip
  split <;> first | exact hn _ _ | skip
  split <;> first | exact hn _ _ | skip
  split <;> first | exact hn _ _ | skip
  split
  · decide
  · have safe (u v l m : Nat) : (Windows.applyCut k ⟨0,n⟩ ⟨0,r⟩ u v l m).1 ≠ 14 := by
      unfold Windows.applyCut
      split <;> split <;> simp
    apply safe
end ReplayWindow
#print axioms ReplayWindow.windowOK
#print axioms ReplayWindow.axis
#print axioms ReplayWindow.frameOK
#print axioms ReplayWindow.cutOK
#print axioms ReplayWindow.rawOK
#print axioms ReplayWindow.meterOK
#print axioms ReplayWindow.windowRow
