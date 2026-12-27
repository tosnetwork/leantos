namespace ReplayBitStore
open Machine

open VMMap (builderFits inlineWidth repeatFault)

abbrev Tokens := List Nat
abbrev Result := Nat × Nat × List Nat

def scan : Nat → Nat → List Int → Nat
  | _,old,[] => old
  | i,old,x::xs => scan (i+1) (common_markStep old i (x != 0)) xs

theorem extend (xs : List Int) (x : Int) :
    (BitStore.trim (xs ++ [x])).length =
      common_markStep (BitStore.trim xs).length xs.length (x != 0) := by
  by_cases h : x = 0 <;> simp [h,BitStore.trim,common_markStep]

theorem scanPrefix (offset : Nat) (pre xs : List Int) :
    scan (offset+pre.length) (offset+(BitStore.trim pre).length) xs =
    offset+(BitStore.trim (pre++xs)).length := by
  induction xs generalizing pre with
  | nil => simp [scan]
  | cons x xs ih =>
    have e := ih (pre++[x])
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,extend,
      List.append_assoc,List.cons_append,List.nil_append] at e
    rw [scan]
    simp only [common_markStep] at *
    split at e <;> simp_all [Nat.add_assoc]

theorem scanExact (offset : Nat) (xs : List Int) :
    scan offset offset xs = offset+(BitStore.trim xs).length := by
  simpa [BitStore.trim] using scanPrefix offset [] xs

theorem trimTake (xs : List Int) : xs.take (BitStore.trim xs).length = BitStore.trim xs := by
  have h : BitStore.trim xs <+: xs := by
    have q := (List.drop_suffix 1 (xs.reverse.dropWhile (· == 0))).trans
      (List.dropWhile_suffix (l := xs.reverse) (· == 0))
    simpa [BitStore.trim] using q.reverse
  obtain ⟨tail,he⟩ := h
  conv => lhs;arg 2;rw [←he]
  simp

def fromWord (width raw : Nat) : List Int :=
  (List.range width).map fun i => if raw.testBit (common_writeIndex width i) then 1 else 0

theorem wordExact (width raw : Nat) :
    fromWord width raw = ((List.range width).reverse.map fun i => if raw.testBit i then (1:Int) else 0) := by
  apply List.ext_getElem (by simp [fromWord])
  intro i h1 h2
  simp [fromWord,common_writeIndex]
  rw [show width-(i+1) = width-1-i by omega]

def trimmed (x raw : Nat) :=
  let bits := fromWord (common_inlineWidth x) raw
  bits.take (scan 0 0 bits)

theorem trimmedExact (x raw : Nat) : trimmed x raw = BitStore.literal x raw := by
  simp only [trimmed,scanExact,Nat.zero_add,trimTake,wordExact,inlineWidth]

abbrev Answer := Nat × List Int
def appendRaw (n r refs : Nat) (bits : List Int) : Answer :=
  let e := common_builderFault false (common_builderFits n r bits.length refs)
  if e = 0 then (0,Int.ofNat refs :: bits) else (e,[0])

theorem appendExact (n r refs : Nat) (bits : List Int) :
    appendRaw n r refs bits = BitStore.append n r refs bits := by
  simp only [appendRaw,common_builderFault,BitStore.append]
  have := builderFits n r bits.length refs
  grind

def fillRaw (k tag n r x y : Nat) : Answer :=
  let arg := if tag = 0 ∨ tag = 3 then 2 else
    if k = 66 then common_repeatFault y 1 else 0
  let e := if arg = 0 then common_repeatFault x 1023 else arg
  if e ≠ 0 then (e,[0]) else if tag = 1 then (7,[0]) else
    appendRaw n r 0 (List.replicate (x-2) (if common_repeatBit k y then 1 else 0))

theorem fillExact (k tag n r x y : Nat) :
    fillRaw k tag n r x y = BitStore.fill k tag n r x y := by
  simp only [fillRaw,appendExact,repeatFault,BitStore.fill,common_repeatBit]
  grind

def inlineRaw (k tag n r x y z raw : Nat) : Answer :=
  let refs := if k = 128 then y else k-31
  let e := common_inlineFault (decide (k ≠ 128 ∨ raw < 2^common_inlineWidth x)) z refs
  if e ≠ 0 then (e,[0]) else if tag = 0 then (2,[0]) else if tag = 1 then (7,[0])
  else appendRaw n r refs (if k = 128 then trimmed x raw else [])

theorem inlineExact (k tag n r x y z raw : Nat) :
    inlineRaw k tag n r x y z raw = BitStore.inline k tag n r x y z raw := by
  simp only [inlineRaw,trimmedExact,appendExact,common_inlineFault,common_inlineWidth,BitStore.inline]
  grind

def compute (k tag n r x y z raw : Nat) : Answer :=
  if 64 ≤ k ∧ k ≤ 66 then fillRaw k tag n r x y else inlineRaw k tag n r x y z raw

theorem noSentinel (k tag n r x y z raw : Nat) :
    (compute k tag n r x y z raw).1 ≠ 14 := by
  simp only [compute,fillExact,inlineExact,BitStore.fill,BitStore.inline,BitStore.valueFault,BitStore.append]
  grind

def finish (budget base : Nat) (steps : Tokens) (ans : Answer) : Result :=
  let cost := Builder.spend budget 0 steps
  if cost > budget then (14,cost,[cost]) else
    let used := cost + common_spend base (budget-cost) ans.1
    let status := common_code base (budget-cost) ans.1
    if status = 14 then (14,used,[used]) else (status,used,ans.2.map Int.toNat)

theorem finishExact (budget base : Nat) (steps : Tokens) (ans : Answer) (h : ans.1 ≠ 14) :
    finish budget base steps ans =
    let gas := Builder.spend budget 0 (steps ++ [base,if ans.1 = 0 then 5 else 50])
    if gas > budget then (14,gas,[gas]) else (ans.1,gas,ans.2.map Int.toNat) := by
  rw [ReplayControl.prefixExact _ _ _ _ (by omega)]
  simp only [finish,common_code,common_spend,Builder.spend]
  grind

def store (k g tag n r x y z raw : Nat) :=
  let initial := if tag = 2 then 2 else 0
  let num := initial + (if (64 ≤ k ∧ k ≤ 66) ∧ (tag = 1 ∨ tag = 2) then 1 else 0)
  finish g (if k = 128 then 24 else 26) (List.replicate num 18) (compute k tag n r x y z raw)

def asNat (v : Nat × Nat × List Int) : Result := (v.1,v.2.1,v.2.2.map Int.toNat)

theorem storeExact (k g tag n r x y z raw : Nat) :
    store k g tag n r x y z raw = asNat (BitStore.run k g tag n r x y z raw) := by
  have setup (a b : Prop) [Decidable a] [Decidable b] :
      List.replicate ((if a then 2 else 0)+(if b then 1 else 0)) 18 =
      (if a then [18,18] else []) ++ (if b then [18] else []) := by
    by_cases p : a <;> by_cases q : b <;> simp [p,q]
  simp only [store,setup]
  rw [finishExact _ _ _ _ (noSentinel _ _ _ _ _ _ _ _)]
  simp only [compute,
    fillExact,inlineExact,BitStore.run,decide_eq_true_eq,asNat]
  grind

theorem nonnegBits (x raw : Nat) (i : Int) (h : i ∈ BitStore.literal x raw) : 0 ≤ i := by
  rw [←trimmedExact,trimmed] at h
  have := List.mem_of_mem_take h
  simp [fromWord] at this
  grind

theorem nonnegStack (k g tag n r x y z raw : Nat) (i : Int)
    (h : i ∈ (BitStore.run k g tag n r x y z raw).2.2) : 0 ≤ i := by
  have val (a : Answer) (g gas : Nat) (h : i ∈ (if g < gas then (14,gas,[Int.ofNat gas]) else (a.1,gas,a.2)).2.2)
      (ok : i ∈ a.2 → 0 ≤ i) : 0 ≤ i := by
    by_cases e : g < gas <;> simp [e] at h <;> grind
  unfold BitStore.run at h
  apply val (if decide (64 ≤ k ∧ k ≤ 66) then BitStore.fill k tag n r x y else BitStore.inline k tag n r x y z raw) _ _ h
  clear h val
  have f : i ∈ (BitStore.fill k tag n r x y).2 → 0 ≤ i := by
    unfold BitStore.fill BitStore.append
    repeat' first | split | (simp; try grind)
  have l := nonnegBits x raw i
  have a : i ∈ (BitStore.inline k tag n r x y z raw).2 → 0 ≤ i := by
    unfold BitStore.inline BitStore.append
    repeat' first | split | (simp; try grind)
  split <;> assumption

theorem exactValues (k g tag n r x y z raw : Nat) :
    ((store k g tag n r x y z raw).2.2.map Int.ofNat) =
      (BitStore.run k g tag n r x y z raw).2.2 := by
  rw [storeExact]
  simp only [asNat,List.map_map]
  have restore (xs : List Int) (ok : ∀ i ∈ xs, 0 ≤ i) :
      xs.map (Int.ofNat ∘ Int.toNat) = xs := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      have hi := ok i (by simp)
      rw [List.map_cons,ih (by grind)]
      simp; omega
  exact restore _ (nonnegStack _ _ _ _ _ _ _ _ _)

def storeGuard (k g tag n r x y z lo hi : Nat) :=
  let fill := 64 ≤ k ∧ k ≤ 66
  decide (g < 2^32 ∧ (fill ∨ k = 128 ∨ k = 32 ∨ k = 33) ∧
    n ≤ 1023 ∧ r ≤ 4 ∧ z ≤ 3 ∧ y ≤ 4 ∧ x ≤ 1026 ∧
    (tag ≤ 2 ∨ fill ∧ tag = 3) ∧ (k = 128 → x < 8 ∧ y < 4) ∧ hi < 2^32 ∧ lo < 2^32)
end ReplayBitStore
#print axioms ReplayBitStore.extend
#print axioms ReplayBitStore.scanPrefix
#print axioms ReplayBitStore.scanExact
#print axioms ReplayBitStore.trimTake
#print axioms ReplayBitStore.wordExact
#print axioms ReplayBitStore.trimmedExact
#print axioms ReplayBitStore.appendExact
#print axioms ReplayBitStore.fillExact
#print axioms ReplayBitStore.inlineExact
#print axioms ReplayBitStore.noSentinel
#print axioms ReplayBitStore.finishExact
#print axioms ReplayBitStore.storeExact
#print axioms ReplayBitStore.nonnegBits
#print axioms ReplayBitStore.nonnegStack
#print axioms ReplayBitStore.exactValues
