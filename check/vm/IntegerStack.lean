import IntegerDispatch
import IntegerEntry

namespace Machine.IntegerStack
open IntegerEntry IntegerDispatch IntegerPriority

-- The summary is for the store instruction only. Its tags do not
-- describe the cost of constructing an arbitrary stack.
structure Input where
  tag : Nat
  used : Nat
  size : Nat
  value : Int

def encodeWidth (s : Bool) : Arg → Nat
  | .number w => if 0 ≤ w ∧ w ≤ limit s then w.toNat + 2 else 1
  | .nan => 1
  | _ => 0

def pair (t : Nat) : Arg → Arg → Input
  | .number x, .builder n => ⟨2,n,t,x⟩
  | .nan, .builder n => ⟨5,n,t,0⟩
  | _, _ => ⟨3,0,t,0⟩

def summarize (k : Nat) : List Arg → Input
  | w :: a :: b :: _ =>
    pair (encodeWidth (signed k) w) (if rev k then a else b) (if rev k then b else a)
  | _ => ⟨0,0,0,0⟩

def evalInput (first : Bool) (k : Nat) (i : Input) :=
  if first then alternative k i.tag i.used i.size i.value
  else IntegerStore.step k i.tag i.used i.size i.value

variable (first : Bool) (k : Nat)

theorem widthBound (w : Int) (h : 0 ≤ w ∧ w ≤ limit (signed k)) :
    2 ≤ w.toNat + 2 ∧ w.toNat + 2 ≤ 259 - k%2 := by
  simp [limit,signed] at h
  split at h <;> omega

theorem validPair (hk : k < 8) (w : Nat) (hw : w+2 ≤ 259-k%2) (x b : Arg) :
    evalInput first k (pair (w+2) x b) =
      operands first (quiet k) (rev k) (signed k) w (if rev k then x else b) (if rev k then b else x) := by
  have ht : w+2 ≠ 261 := by omega
  have h : ¬(w+2 < 2 ∨ w+2 > 259-k%2) := by omega
  unfold rev
  cases hr : decide (k < 16 ∧ k%4 ≥ 2) <;> cases x <;> cases b <;> cases first <;>
    simp [evalInput,pair,alternative,ready,IntegerStore.step,operands,hk,ht,h,
      IntegerStore.width,show ¬(40 ≤ k ∧ k ≤ 43) by omega,quiet,hr,little,signed,rev]

theorem invalidPair (hk : k < 8) (t : Nat) (ht : t < 2) (x b : Arg) :
    evalInput first k (pair t x b) = (if t = 0 then 7 else 5,[0]) := by
  have : t = 0 ∨ t = 1 := by omega
  rcases this with rfl | rfl <;> cases first <;> cases x <;> cases b <;>
    simp [evalInput,pair,alternative,ready,IntegerStore.step,hk]

theorem correspondence (hk : k < 8) (xs : List Arg) :
    evalInput first k (summarize k xs) =
      enter first (quiet k) (rev k) (signed k) xs := by
  match xs with
  | [] | [_] | [_,_] => cases first <;>
      simp [evalInput,summarize,alternative,ready,IntegerStore.step,enter]
  | top :: a :: b :: tail =>
    cases top with
    | number w =>
      simp only [summarize,encodeWidth,enter]
      split
      · rename_i h
        rw [validPair first k hk w.toNat (widthBound k w h).2]
        cases rev k <;> rfl
      · exact invalidPair first k hk 1 (by decide) _ _
    | nan => exact invalidPair first k hk 1 (by decide) _ _
    | builder _ | other => exact invalidPair first k hk 0 (by decide) _ _

theorem metered (hk : k < 8) (xs : List Arg) (g : Nat) (cost : List Nat) :
    report g cost (evalInput false k (summarize k xs)) ≠
      report g cost (evalInput true k (summarize k xs)) ↔
    enter false (quiet k) (rev k) (signed k) xs ≠ enter true (quiet k) (rev k) (signed k) xs ∧
      cost.sum + (if (enter true (quiet k) (rev k) (signed k) xs).1 = 0 then 5 else 50) ≤ g := by
  rw [correspondence false k hk,correspondence true k hk]
  exact visible _ _ _ _ (IntegerEntry.status ..)

#guard (summarize 1 [.number 257,.builder 0,.number 0]).size = 1
#guard (summarize 0 [.number 257,.builder 0,.number 0]).size = 259
#guard (summarize 2 [.number 2,.nan,.builder 1,.other]).tag = 5
#guard (summarize 0 [.number 2,.nan,.builder 1]).tag = 3
#guard evalInput true 0 (summarize 0 [.other,.nan]) = (2,[0])
#guard evalInput false 3 (summarize 3 [.nan,.other,.other]) = (5,[0])

#print axioms widthBound
#print axioms validPair
#print axioms invalidPair
#print axioms correspondence
#print axioms metered

open IntegerStore

-- Decode the nonzero quiet flag and the two indices in the receipt.
-- The input and result are top first, unlike the native JSON arrays.
def restores (o : Output) (flag : Int) : Prop :=
  o.1 = 0 ∧ o.2.head? = some flag ∧ flag ≠ 0

def decode (x b : Arg) (tail : List Arg) (o : Output) : List Arg :=
  match o with
  | (0,[flag,1,0]) => .number flag :: x :: b :: tail
  | (0,[flag,0,1]) => .number flag :: b :: x :: tail
  | _ => []

theorem restoreShape (q r s nan : Bool) (n w : Nat) (x flag : Int)
    (h : restores ((if first then valueFirst else write) q r false s nan n w x) flag) :
    q = true ∧ (flag = -1 ∨ flag = 1) ∧
      ((if first then valueFirst else write) q r false s nan n w x) =
        (0,flag :: (if r then [1,0] else [0,1])) := by
  cases first <;> cases q <;> by_cases cap : 1023 < n+w <;>
    by_cases fit : Bits.fits s w x <;> cases nan <;>
    simp [valueFirst,write,cap,fit,reject,restores] at h ⊢ <;> grind

theorem ordered (q r s : Bool) (w : Nat) (a b : Arg) (tail : List Arg) (flag : Int)
    (h : restores (operands first q r s w a b) flag) :
    q = true ∧ (flag = -1 ∨ flag = 1) ∧
      decode (if r then a else b) (if r then b else a) tail (operands first q r s w a b) =
        .number flag :: a :: b :: tail := by
  cases r <;> cases a <;> cases b <;> simp [operands] at h ⊢
  all_goals first | solve | simp [restores] at h
                  | obtain ⟨hq,hf,he⟩ := restoreShape first _ _ _ _ _ _ _ _ h
                    exact ⟨hq,hf,by rw [he]; rfl⟩

#print axioms restoreShape
#print axioms ordered

theorem restoredReport (hk : k < 8) (g : Nat) (cost : List Nat) (top a b : Arg)
    (tail : List Arg) (flag : Int) (out : Output)
    (he : out = evalInput first k (summarize k (top :: a :: b :: tail)))
    (h : restores ((report g cost out).1,(report g cost out).2.2) flag) :
    quiet k = true ∧ (flag = -1 ∨ flag = 1) ∧
      decode (if rev k then a else b) (if rev k then b else a) tail
        ((report g cost out).1,(report g cost out).2.2) =
      .number flag :: a :: b :: tail := by
  generalize hr : report g cost out = z at h ⊢
  unfold report at hr
  generalize Builder.spend g 0 (cost ++ [if out.1 = 0 then 5 else 50]) = used at hr
  dsimp only at hr
  split at hr
  · subst z; simp [restores] at h
  · subst z
    change restores out flag at h
    rw [correspondence first k hk] at he
    subst out
    cases top <;> simp only [enter] at h ⊢
    all_goals try solve | simp [restores] at h
    split at h
    · rename_i valid
      simp only [ite_eq_left valid]
      exact ordered first _ _ _ _ _ _ _ _ h
    · simp [restores] at h

#guard decode .nan (.builder 1) [.number 9] (0,[1,1,0]) =
  [.number 1,.nan,.builder 1,.number 9]
#guard decode (.number 7) (.builder 1023) [] (0,[-1,0,1]) =
  [.number (-1),.builder 1023,.number 7]
#guard decode .nan (.builder 1) [.other] (14,[1]) = []

#print axioms restoredReport

-- Interpret a big-endian receipt payload by shifting the accumulator.
def readBits (bits : List Int) : Nat :=
  bits.foldl (fun acc bit => 2 * acc + bit.toNat) 0

def digits (w u : Nat) : List Int :=
  (List.range w).map fun i => if u.testBit (w - 1 - i) then 1 else 0

theorem readDigits (w u : Nat) (hu : u < 2^w) : readBits (digits w u) = u := by
  induction w generalizing u with
  | zero => simp [digits,readBits]; simp at hu; omega
  | succ w ih =>
    have hx : digits (w+1) u = digits w (u/2) ++ [Int.ofNat (u%2)] := by
      simp only [digits,List.range_succ,List.map_append,List.map_cons,List.map_nil]
      congr 1
      · apply List.map_congr_left
        intro i hi
        have := List.mem_range.mp hi
        rw [show w+1-1-i = (w-1-i).succ by omega, Nat.testBit_succ]
      · simp only [Nat.testBit_zero, Nat.sub_self, Nat.add_sub_cancel]
        rcases Nat.mod_two_eq_zero_or_one u with h | h <;> simp [h]
    rw [hx]
    rw [Nat.pow_succ] at hu
    have h := ih (u/2) (by omega)
    simp [readBits] at h ⊢
    omega

theorem readPayload (w : Nat) (x : Int) :
    readBits (payload false w x) = (x % 2^w).toNat := by
  apply readDigits
  have hp : (0 : Int) < 2^w := Int.pow_pos (by decide)
  rw [Int.toNat_lt (Int.emod_nonneg _ (by omega))]
  simpa using Int.emod_lt_of_pos x hp

#print axioms readDigits
#print axioms readPayload

def readValue (s : Bool) (bits : List Int) : Int :=
  let u := Int.ofNat (readBits bits)
  if s ∧ 2^bits.length ≤ 2*u then u - 2^bits.length else u

theorem roundTrip (s : Bool) (w : Nat) (x : Int) (h : Bits.fits s w x) :
    readValue s (payload false w x) = x := by
  have hp : (0 : Int) < 2^w := Int.pow_pos (by decide)
  have len : (payload false w x).length = w := by simp [payload]
  unfold readValue
  rw [readPayload,len]
  simp only [Int.ofNat_eq_natCast,Int.toNat_of_nonneg (Int.emod_nonneg x (show (2:Int)^w ≠ 0 by omega))]
  cases s <;> simp [Bits.fits] at h ⊢
  · exact Int.emod_eq_of_lt h.1 h.2
  · by_cases hn : x < 0
    · rw [← Int.add_emod_right x (2^w),Int.emod_eq_of_lt (by omega) (by omega)]
      split <;> omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      split <;> omega

theorem receipt (q r s : Bool) (n w : Nat) (x : Int)
    (fit : Bits.fits s w x) (space : n+w ≤ 1023) :
    let out := (if first then valueFirst else write) q r false s false n w x
    out.1 = 0 ∧ out.2.length = 1 + w + (if q then 1 else 0) ∧
      readValue s (out.2.tail.take w) = x := by
  have len : (payload false w x).length = w := by simp [payload]
  have ht : (payload false w x ++ (if q then [0] else [])).take w = payload false w x := by
    have he := List.take_left (l₁ := payload false w x) (l₂ := if q then [0] else [])
    rw [len] at he
    exact he
  have cap : ¬1023 < n+w := by omega
  cases first <;> simp [valueFirst,write,cap,fit,len,ht,roundTrip s w x fit] <;>
    cases q <;> simp <;> omega

#guard readValue true [1,0,1] = -3
#guard readValue false [1,0,1] = 5
#guard readValue true [] = 0

#print axioms roundTrip
#print axioms receipt

-- Connect the receipt to the independent big-endian load model.
theorem bigRead (bits : List Int) :
    Numbers.big (bits.map Int.toNat) = readBits bits := by
  simp [Numbers.big,readBits,List.foldl_map]

theorem valueRead (s : Bool) (bits : List Int) (suffix : List Nat) :
    Numbers.value false s bits.length (bits.map Int.toNat ++ suffix) = readValue s bits := by
  have ht := List.take_left (l₁ := bits.map Int.toNat) (l₂ := suffix)
  rw [List.length_map] at ht
  have hd : bits.length - (bits.map Int.toNat ++ suffix).length = 0 := by simp
  simp only [Numbers.value,Bool.false_eq_true,ite_false,ht,hd,Nat.pow_zero,Nat.mul_one,bigRead]
  cases s
  · simp [readValue]
  cases bits with
  | nil => simp [readValue,readBits]
  | cons b bs =>
    simp [readValue,Literal.signed,Int.pow_succ]
    have hpow : ((2^bs.length : Nat) : Int) = 2^bs.length := by simp
    split <;> split <;> omega

theorem loadPayload (s pre q : Bool) (w refs : Nat) (x : Int) (suffix : List Nat)
    (h : Bits.fits s w x) :
    Numbers.load false s pre q w refs ((payload false w x).map Int.toNat ++ suffix) =
      (0, Numbers.encode x ++
        (if pre then [] else [Int.ofNat w,Int.ofNat (w + suffix.length),0,Int.ofNat refs]) ++
        (if q then [-1] else [])) := by
  have hv := valueRead s (payload false w x) suffix
  have len : (payload false w x).length = w := by simp [payload]
  rw [len,roundTrip s w x h] at hv
  simp [Numbers.load,len,hv]

#print axioms bigRead
#print axioms valueRead
#print axioms loadPayload

theorem storeLoad (op n w refs : Nat) (x : Int) (suffix : List Nat)
    (hk : k < 8) (hop : op < 8) (parity : op%2 = k%2)
    (limitW : w ≤ 257-k%2) (fit : Bits.fits (signed k) w x) (space : n+w ≤ 1023) :
    let out := evalInput first k ⟨2,n,w+2,x⟩
    out.1 = 0 ∧
    Numbers.step op 2 refs (w+3) ((out.2.tail.take w).map Int.toNat ++ suffix) =
      (0, Numbers.encode x ++
        (if op%4 ≥ 2 then [] else [Int.ofNat w,Int.ofNat (w+suffix.length),0,Int.ofNat refs]) ++
        (if op ≥ 4 then [-1] else [])) := by
  have ho : evalInput first k ⟨2,n,w+2,x⟩ =
      (0,0 :: (payload false w x ++ if quiet k then [0] else [])) := by
    have hp := validPair first k hk w (by omega) (.number x) (.builder n)
    have hc : ¬1023 < n+w := by omega
    simp only [pair] at hp
    rw [hp]
    cases rev k <;> cases first <;> simp [operands,valueFirst,write,fit,hc]
  have len : (payload false w x).length = w := by simp [payload]
  have ht := List.take_left (l₁ := payload false w x) (l₂ := if quiet k then [0] else [])
  rw [len] at ht
  have ha : Capacity.arg (w+3) (if k%2 = 0 then 257 else 256) = 0 := by
    unfold Capacity.arg
    by_cases hz : k%2 = 0 <;> simp [hz] <;> omega
  simp only [ho,List.tail_cons,ht,true_and]
  have hv := loadPayload (signed k) (decide (op%4 ≥ 2)) (decide (op ≥ 4)) w refs x suffix fit
  simp [Numbers.step,ha,hop,show ¬op ≥ 210 by omega,show ¬8 ≤ op by omega,
    show ¬16 ≤ op by omega,show ¬80 ≤ op by omega,Nat.mod_eq_of_lt hop,parity,signed] at hv ⊢
  have hh : (k%2 == 0) = decide (k%2 = 0) := by apply Bool.eq_iff_iff.mpr; simp
  rw [hh]
  exact hv

#guard Numbers.step 4 2 1 3 [] = (0,Numbers.encode 0 ++ [0,0,0,1,-1])
#guard Numbers.step 3 2 0 5 [1,0,1] = (0,Numbers.encode 2)
#guard Numbers.step 0 2 0 5 [1,0,1] = (0,Numbers.encode (-2) ++ [2,3,0,0])
#print axioms storeLoad

-- NEWC, STSLICE, optional SWAP, ROT, store, optional DROP and STSLICE,
-- ENDC, CTOS on first access, PUSHINT16, load. The report adds RET.
def sequenceCosts (k : Nat) (extra : Bool) : List Nat :=
  [18,18] ++ (if rev k then [18] else []) ++ [18,26] ++
  (if quiet k then [18] else []) ++ (if extra then [18] else []) ++
  [18,500,18,100,34,26]

def sequenceGas (k : Nat) (extra : Bool) : Nat :=
  781 + (if rev k then 18 else 0) + (if quiet k then 18 else 0) +
    (if extra then 18 else 0)

theorem totalGas (extra : Bool) :
    (sequenceCosts k extra ++ [5]).sum = sequenceGas k extra := by
  unfold sequenceCosts sequenceGas
  cases rev k <;> cases quiet k <;> cases extra <;> decide

theorem unpaid (g used c : Nat) (before after : List Nat)
    (paid : used + before.sum ≤ g) (short : g < used + before.sum + c) :
    Builder.spend g used (before ++ c :: after) = used + before.sum + c := by
  induction before generalizing used with
  | nil => simp [Builder.spend] at *; omega
  | cons a xs ih =>
    simp only [List.sum_cons] at paid short
    simp only [List.cons_append,Builder.spend,List.sum_cons]
    rw [ite_eq_right (by omega),ih (used+a) (by omega) (by omega)]
    omega

theorem stopGas (extra : Bool) (g c : Nat) (before after : List Nat) (ys : List Int)
    (splitAt : sequenceCosts k extra ++ [5] = before ++ c :: after)
    (paid : before.sum ≤ g) (short : g < before.sum+c) :
    report g (sequenceCosts k extra) (0,ys) =
      (14,before.sum+c,[Int.ofNat (before.sum+c)]) := by
  simp only [report,ite_true,splitAt]
  rw [unpaid g 0 c before after (by omega) (by omega)]
  simp [short]

#print axioms totalGas
#print axioms unpaid
#print axioms stopGas

theorem sequenceReport (extra : Bool) (g : Nat) (ys : List Int) :
    report g (sequenceCosts k extra) (0,ys) =
      if sequenceGas k extra ≤ g then (0,sequenceGas k extra,ys)
      else let spent := Builder.spend g 0 (sequenceCosts k extra ++ [5])
           (14,spent,[Int.ofNat spent]) := by
  simp only [report,ite_true]
  by_cases hg : sequenceGas k extra ≤ g
  · rw [Builder.spendCovered g 0 _ (by rw [totalGas]; omega)]
    simp only [Nat.zero_add,ite_true,ite_false,totalGas,hg,show ¬g < sequenceGas k extra by omega]
  · have h := spendOver g 0 (sequenceCosts k extra ++ [5]) (by rw [totalGas]; omega)
    simp [hg,h]

-- Requires a successful store. The optional suffix is appended by STSLICE.
def reload (first : Bool) (k op w refs : Nat) (x : Int) (suffix : List Nat) :=
  let out := evalInput first k ⟨2,0,w+2,x⟩
  Numbers.step op 2 refs (w+3) ((out.2.tail.take w).map Int.toNat ++ suffix)

theorem meteredLoad (op w refs g : Nat) (x : Int) (suffix : List Nat) (extra : Bool)
    (hk : k < 8) (hop : op < 8) (parity : op%2 = k%2)
    (limitW : w ≤ 257-k%2) (fit : Bits.fits (signed k) w x) :
    report g (sequenceCosts k extra) (reload first k op w refs x suffix) =
      (0,sequenceGas k extra, Numbers.encode x ++
        (if op%4 ≥ 2 then [] else [Int.ofNat w,Int.ofNat (w+suffix.length),0,Int.ofNat refs]) ++
        (if op ≥ 4 then [-1] else [])) ↔ sequenceGas k extra ≤ g := by
  unfold reload
  rw [(storeLoad first k op 0 w refs x suffix hk hop parity limitW fit (by omega)).2,
    sequenceReport]
  split <;> simp_all

#guard sequenceGas 0 false = 781
#guard sequenceGas 7 true = 835
#guard report 98 (sequenceCosts 0 false) (0,[]) = (14,598,[598])
#guard report 616 (sequenceCosts 0 false) (0,[]) = (14,716,[716])
#guard report 780 (sequenceCosts 0 false) (0,[]) = (14,781,[781])
#print axioms sequenceReport
#print axioms meteredLoad

theorem exhaustedLoad (op w refs g c : Nat) (x : Int) (suffix : List Nat) (extra : Bool)
    (hk : k < 8) (hop : op < 8) (parity : op%2 = k%2)
    (limitW : w ≤ 257-k%2) (fit : Bits.fits (signed k) w x)
    (before after : List Nat)
    (splitAt : sequenceCosts k extra ++ [5] = before ++ c :: after)
    (paid : before.sum ≤ g) (short : g < before.sum+c) :
    report g (sequenceCosts k extra) (reload first k op w refs x suffix) =
      (14,before.sum+c,[Int.ofNat (before.sum+c)]) := by
  unfold reload
  rw [(storeLoad first k op 0 w refs x suffix hk hop parity limitW fit (by omega)).2]
  exact stopGas k extra g c before after _ splitAt paid short

#print axioms exhaustedLoad

-- None omits STSLICE. Some ([],0) still executes it.
abbrev Addition := Option (List Nat × Nat)

def bitsOf (a : Addition) := (a.getD ([],0)).1
def refsOf (a : Addition) := (a.getD ([],0)).2

def admission (w : Nat) (a : Addition) : Output :=
  match a with
  | none => (0,[Int.ofNat w,0])
  | some (bits,refs) => Builder.step 0xce 2 w 0 bits.length refs

def throughAppend (k : Nat) :=
  [18,18] ++ (if rev k then [18] else []) ++ [18,26] ++
  (if quiet k then [18] else []) ++ [18]

def executeSequence (first : Bool) (k op g w : Nat) (x : Int) (a : Addition) :=
  if (admission w a).1 = 0 then
    report g (sequenceCosts k a.isSome) (reload first k op w (refsOf a) x (bitsOf a))
  else report g (throughAppend k) (8,[0])

theorem admitted (w : Nat) (a : Addition) (hw : w ≤ 1023) :
    (admission w a).1 = 0 ↔ w + (bitsOf a).length ≤ 1023 ∧ refsOf a ≤ 4 := by
  cases a with
  | none => simp [admission,bitsOf,refsOf,hw]
  | some val =>
    rcases val with ⟨bits,r⟩
    simp [admission,bitsOf,refsOf,Builder.step,Builder.append,Builder.fits]
    split <;> simp_all

theorem prefixCosts :
    sequenceCosts k true = throughAppend k ++ [18,500,18,100,34,26] := by rfl

theorem appendFee :
    (throughAppend k).sum + 50 = 148 + (if rev k then 18 else 0) +
      (if quiet k then 18 else 0) := by
  unfold throughAppend
  cases rev k <;> cases quiet k <;> decide

theorem rejected (g : Nat) :
    report g (throughAppend k) (8,[0]) =
      (8,(throughAppend k).sum+50,[0]) ↔ (throughAppend k).sum+50 ≤ g := by
  let cs := throughAppend k ++ [50]
  have hs : 0 + cs.sum = (throughAppend k).sum+50 := by simp [cs]
  simp only [report,show (8 : Nat) ≠ 0 by decide,ite_false]
  by_cases h : 0 + cs.sum ≤ g
  · rw [Builder.spendCovered g 0 cs h,hs]
    simp [show ¬g < (throughAppend k).sum + 50 by omega,show (throughAppend k).sum+50 ≤ g by omega]
  · have ho := spendOver g 0 cs (by omega)
    rw [ite_eq_left ho]
    simp; omega

#print axioms admitted
#print axioms prefixCosts
#print axioms appendFee
#print axioms rejected

theorem completed (op w g : Nat) (x : Int) (a : Addition)
    (hk : k < 8) (hop : op < 8) (parity : op%2 = k%2)
    (limitW : w ≤ 257-k%2) (fit : Bits.fits (signed k) w x) :
    executeSequence first k op g w x a =
      (0,sequenceGas k a.isSome, Numbers.encode x ++
        (if op%4 ≥ 2 then [] else
          [Int.ofNat w,Int.ofNat (w+(bitsOf a).length),0,Int.ofNat (refsOf a)]) ++
        (if op ≥ 4 then [-1] else [])) ↔
      (w + (bitsOf a).length ≤ 1023 ∧ refsOf a ≤ 4) ∧ sequenceGas k a.isSome ≤ g := by
  unfold executeSequence
  split
  · rename_i ha
    have hc := (admitted w a (by omega)).mp ha
    rw [meteredLoad first k op w (refsOf a) g x (bitsOf a) a.isSome hk hop parity limitW fit]
    exact (and_iff_right hc).symm
  · rename_i ha
    have hc := mt (admitted w a (by omega)).mpr ha
    simp only [hc,false_and,iff_false]
    simp only [report, show (8 : Nat) ≠ 0 by decide,ite_false]
    generalize Builder.spend g 0 (throughAppend k ++ [50]) = used
    split <;> simp

theorem overLimit (op w g : Nat) (x : Int) (xs : List Nat) (r : Nat)
    (over : 1023 < w + xs.length ∨ 4 < r) :
    executeSequence first k op g w x (some (xs,r)) =
      (8,(throughAppend k).sum+50,[0]) ↔ (throughAppend k).sum+50 ≤ g := by
  have hf : ¬Builder.fits w 0 xs.length r := by unfold Builder.fits; omega
  simp [executeSequence,admission,Builder.step,Builder.append,hf,rejected]

#guard executeSequence false 0 0 147 1 0 (some (List.replicate 1023 0,0)) = (14,148,[148])
#guard executeSequence true 0 0 148 1 0 (some (List.replicate 1023 0,0)) = (8,148,[0])
#guard (executeSequence true 0 0 781 0 0 none).1 = 0
#guard (executeSequence true 0 0 781 0 0 (some ([],0))).1 = 14
#guard (executeSequence false 0 0 799 0 0 (some ([],4))).1 = 0
#print axioms completed
#print axioms overLimit

theorem unpaidException (op w g : Nat) (x : Int) (xs : List Nat) (r : Nat)
    (over : 1023 < w + xs.length ∨ 4 < r)
    (paid : (throughAppend k).sum ≤ g) (short : g < (throughAppend k).sum + 50) :
    executeSequence first k op g w x (some (xs,r)) =
      (14,(throughAppend k).sum+50,[Int.ofNat ((throughAppend k).sum+50)]) := by
  have hf : ¬Builder.fits w 0 xs.length r := by unfold Builder.fits; omega
  have he := unpaid g 0 50 (throughAppend k) [] (by omega) (by omega)
  simp only [Nat.zero_add] at he
  simp [executeSequence,admission,Builder.step,Builder.append,hf,report,he,short]

#print axioms unpaidException
end Machine.IntegerStack
