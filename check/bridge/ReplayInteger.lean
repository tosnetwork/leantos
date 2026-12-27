namespace ReplayInteger
open Machine

open Machine Machine.Bits Machine.Literal
def inside (i v old : Nat) : Nat → Nat
  | 0 => old
  | j+1 => if v.testBit j then i*8+j+1 else inside i v old j
def outer (x : List Int) (s : Int) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let v := digit x i ^^^ s.toNat
    let prev := outer x s i
    if v = 0 then prev else inside i v prev 8
def bitWidth (x : List Int) (s : Int) (sgn : Bool) :=
  let w := outer x s 32
  if sgn ∧ (w ≠ 0 ∨ s ≠ 0) then w+1 else w

theorem skipZero (i old n : Nat) : inside i 0 old n = old := by
  induction n with
  | zero => rfl
  | succ j ih => simp [inside,ih]

theorem innerScan (xs : List Int) (s : Int) (i j : Nat) (h : j ≤ 8) :
    inside i (digit xs i ^^^ s.toNat) (scan (bit xs s) (i*8)) j =
    scan (bit xs s) (i*8+j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have eq : bit xs s (i*8+j) = (digit xs i ^^^ s.toNat).testBit j := by
      rw [bit,show (i*8+j)/8 = i by omega, show (i*8+j)%8 = j by omega]
    rw [inside, Nat.add_succ (i*8) j,scan.eq_2,eq,ih (by omega)]

theorem outerScan (xs : List Int) (s : Int) (n : Nat) :
    outer xs s n = scan (bit xs s) (n*8) := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [outer,ih,Nat.succ_mul,←innerScan xs s i 8 (by decide)]
    dsimp only
    split
    · rename_i h
      rw [h,skipZero]
    · rfl

theorem bitWidthExact (xs : List Int) (s : Int) (sgn : Bool) (h : Comparison.ready xs s) :
    bitWidth xs s sgn = width sgn (Comparison.number xs s) := by
  rw [←sizeValue h sgn,bitWidth,outerScan];rfl

open Machine Machine.Bits Machine.Comparison
variable {xs : List Int} {s : Int}

def allowed (sgn : Bool) (xs : List Int) (s : Int) (w : Nat) :=
  decide ((sgn = true ∨ s = 0) ∧ bitWidth xs s sgn ≤ w)

theorem gate (h : ready xs s) (sgn : Bool) (w : Nat) :
    allowed sgn xs s w = true ↔ fits sgn w (number xs s) := by
  rw [allowed,decide_eq_true_eq,bitWidthExact xs s sgn h,←sizeValue h sgn,acceptance h]

set_option exponentiation.threshold 520 in
theorem digitOK (h : ready xs s) (w i : Nat) (hi : i < w) (hw : w ≤ 264) :
    (digit (wide xs s) (i/8)).testBit (i%8) =
      ((number xs s % 2^w).toNat).testBit i := by
  rw [wordBit h i (by omega)]
  change (word xs s).toNat.testBit i = _
  rw [word,BitVec.toNat_ofInt]
  have div : (2:Int)^w ∣ 2^520 := by
    exact ⟨2^(520-w), by rw [← Int.pow_add, show w+(520-w) = 520 by omega]⟩
  rw [← Int.emod_emod_of_dvd (number xs s) div,
    Int.toNat_emod (Int.emod_nonneg _ (by decide)) (Int.pow_nonneg (by decide))]
  have cast : ((2:Int)^w).toNat = (2:Nat)^w := by rw [show (2:Int) = ↑(2:Nat) by rfl,← Int.natCast_pow,Int.toNat_natCast]
  rw [cast,Nat.testBit_mod_two_pow];simp [hi]

def payload (le : Bool) (w : Nat) (xs : List Int) (s : Int) : List Int :=
  (List.range w).map fun i =>
    let j := if le then i/8*8 + (7-i%8) else w-i-1
    if (digit (wide xs s) (j/8)).testBit (j%8) then 1 else 0

theorem payloadOK (h : ready xs s) (le : Bool) (w : Nat) (hw : w ≤ 264)
    (a : le = true → w%8 = 0) :
    payload le w xs s = IntegerStore.payload le w (number xs s) := by
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have e : (if le then i/8*8 + (7-i%8) else w-i-1) = IntegerStore.index le w i := by
    unfold IntegerStore.index; split <;> omega
  have b : IntegerStore.index le w i < w := by
    unfold IntegerStore.index; split
    · rename_i l; have j := a l; omega
    · omega
  dsimp only
  rw [e,digitOK h w _ b hw]

open ReplayStore (Out pay payOK)
def write (q rev le sg : Bool) (tag n w : Nat) (xs : List Int) (s : Int) : Out :=
  let ok := tag == 2 && allowed sg xs s w
  let fail := if n+w ≤ 1023 then (if ok then 0 else 5) else 8
  let fault := if q then 0 else fail
  if fault ≠ 0 then (fault,[0])
  else if fail ≠ 0 then (0,[if fail = 8 then -1 else 1,ReplayStore.restore rev false,ReplayStore.restore rev true])
  else (0,0 :: (payload le w xs s ++ if q then [0] else []))

theorem writeOK (h : ready xs s) (q rev le sg : Bool) (tag n w : Nat) (hw : w ≤ 264)
    (a : le = true → w%8 = 0) (t : tag = 2 ∨ tag = 5) :
    write q rev le sg tag n w xs s =
      IntegerStore.write q rev le sg (tag == 5) n w (number xs s) := by
  unfold write IntegerStore.write
  rw [payloadOK h le w hw a]
  by_cases b : n+w ≤ 1023
  · have p : ¬1023 < n+w := by omega
    by_cases fit : Bits.fits sg w (number xs s)
    · have f := (gate h sg w).mpr fit
      rcases t with rfl|rfl <;> cases q <;> cases rev <;>
        simp [b,p,f,fit,IntegerStore.reject,ReplayStore.restore]
    · have f := Bool.eq_false_iff.mpr (mt (gate h sg w).mp fit)
      cases q <;> cases rev <;> simp [b,p,f,fit,IntegerStore.reject,ReplayStore.restore]
  · have p : 1023 < n+w := by omega
    cases q <;> cases rev <;> simp [b,p,IntegerStore.reject,ReplayStore.restore]

def intPrep (k t tag : Nat) : List Nat :=
  if tag ≥ 2 ∧ tag ≠ 6 then
    (if tag = 5 then [26,18] else []) ++ (if tag ≠ 4 then [18,18] else []) ++
    (if k < 16 ∧ k%4 ≥ 2 then [18] else []) ++
    (if k < 8 then [if t = 262 then 26 else 18] else [])
  else []

theorem prepOK (k t tag : Nat) : intPrep k t tag = IntegerStore.setup k tag t := by
  unfold intPrep IntegerStore.setup
  by_cases a : tag < 2 ∨ tag = 6
  · rw [ite_eq_right (by omega),ite_eq_left a]
  rw [ite_eq_left (by omega),ite_eq_right a]
  simp

def intStep (k tag n t : Nat) (xs : List Int) (s : Int) : Out :=
  let le := 40 ≤ k ∧ k ≤ 43
  let w := if le then (if k%4 < 2 then 32 else 64) else if t < 2 then 0 else t-2
  if t = 261 then (6,[0])
  else if tag < 2 ∨ tag = 6 then (2,[0])
  else if k < 8 ∧ t = 0 then (7,[0])
  else if k < 8 ∧ (t = 1 ∨ w > 257-k%2) then (5,[0])
  else if tag = 3 ∨ tag = 4 then (7,[0])
  else write (decide (k < 16 ∧ k%8 ≥ 4)) (decide (k < 16 ∧ k%4 ≥ 2))
    (decide le) (decide (k%2 = 0)) tag n w xs s

theorem intStepOK (h : ready xs s) (k tag n t : Nat) (ht : t ≤ 262) (hl : tag ≤ 6) :
    intStep k tag n t xs s = IntegerStore.step k tag n t (number xs s) := by
  have wid : (if 40 ≤ k ∧ k ≤ 43 then (if k%4 < 2 then 32 else 64) else if t < 2 then 0 else t-2)
      = IntegerStore.width k t := by
    unfold IntegerStore.width
    split <;> split <;> first | omega | split <;> omega
  unfold intStep IntegerStore.step
  dsimp only
  rw [wid]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  have eq : (k < 8 ∧ (t = 1 ∨ IntegerStore.width k t > 257-k%2)) ↔
      (k < 8 ∧ (t < 2 ∨ t > 259-k%2)) := by
    unfold IntegerStore.width
    split <;> omega
  simp only [eq]
  split
  · rfl
  split
  · rfl
  apply writeOK h
  · unfold IntegerStore.width
    split <;> first | omega | split <;> omega
  · simp only [decide_eq_true_eq]
    intro p
    simp [IntegerStore.width,p]
    split <;> decide
  · omega

def integer (k g tag n t : Nat) (xs : List Int) (s : Int) :=
  pay g (if 8 ≤ k ∧ k < 16 then 34 else 26) (intPrep k t tag) (intStep k tag n t xs s)

theorem integerOK (h : ready xs s) (k g tag n t : Nat) (ht : t ≤ 262) (hl : tag ≤ 6) :
    integer k g tag n t xs s = IntegerStore.run k g tag n t (number xs s) := by
  rw [integer,intStepOK h k tag n t ht hl,prepOK,payOK]
  rfl
def parse (bs : List Nat) : Int :=
  let u := bs.foldr (fun a z => a + 256*z) 0
  Int.ofNat u - if u ≥ 2^263 then 256^33 else 0

set_option exponentiation.threshold 264 in
theorem parseOK (ls : List Nat) (s : Nat) (h : ready (ls.map Int.ofNat) (Int.ofNat s)) :
    parse (ls ++ [s]) = number (ls.map Int.ofNat) (Int.ofNat s) := by
  have v (bs : List Nat) : Int.ofNat (bs.foldr (fun a z => a + 256*z) 0) =
      Arithmetic.value (bs.map Int.ofNat) := by
    induction bs with
    | nil => rfl
    | cons a bs ih =>
      simp only [List.foldr_cons,List.map_cons,Arithmetic.value,Int.ofNat_eq_natCast,
        Int.natCast_add,Int.natCast_mul] at *
      rw [ih]
      rfl
  have b := Arithmetic.range h.1
  rw [h.2.1] at b
  have eq := v (ls ++ [s])
  rw [List.map_append,Arithmetic.foldValue,h.2.1,List.map_singleton,Arithmetic.value,
     Arithmetic.value] at eq
  simp only [Int.ofNat_eq_natCast] at eq
  have e := h.2.2
  simp only [Int.ofNat_eq_natCast] at e
  unfold parse number
  simp only [Int.ofNat_eq_natCast]
  rcases e with a|a <;> simp [a] at eq ⊢ <;> split <;> omega

theorem rawWord (bs : List Nat) (len : bs.length = 33) (valid : ∀ a ∈ bs, a ≤ 255)
    (sign : bs[32]? = some 0 ∨ bs[32]? = some 255) :
    ready ((bs.take 32).map Int.ofNat) (Int.ofNat (bs[32]?.getD 0)) ∧
    parse bs = number ((bs.take 32).map Int.ofNat) (Int.ofNat (bs[32]?.getD 0)) := by
  have h : ready ((bs.take 32).map Int.ofNat) (Int.ofNat (bs[32]?.getD 0)) := by
    refine ⟨?_,by simp [len],?_⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      have := valid b (List.mem_of_mem_take hb)
      simp;omega
    · rcases sign with l|l <;> simp [l]
  have e : bs.drop 32 = [bs[32]?.getD 0] := by
    rw [List.drop_eq_getElem_cons (by omega),List.drop_eq_nil_of_le (by omega),
      List.getElem?_eq_getElem (by omega)]
    rfl
  have p := parseOK _ _ h
  rw [←e,List.take_append_drop] at p
  exact ⟨h,p⟩

theorem integerWire (k g tag n t : Nat) (bs : List Nat) (len : bs.length = 33)
    (valid : ∀ a ∈ bs, a ≤ 255) (sign : bs[32]? = some 0 ∨ bs[32]? = some 255)
    (ht : t ≤ 262) (hl : tag ≤ 6) :
    integer k g tag n t ((bs.take 32).map Int.ofNat) (Int.ofNat (bs[32]?.getD 0)) =
      IntegerStore.run k g tag n t (parse bs) := by
  obtain ⟨h,e⟩ := rawWord bs len valid sign
  rw [e,integerOK h k g tag n t ht hl]
end ReplayInteger
#print axioms ReplayInteger.skipZero
#print axioms ReplayInteger.innerScan
#print axioms ReplayInteger.outerScan
#print axioms ReplayInteger.bitWidthExact
#print axioms ReplayInteger.gate
#print axioms ReplayInteger.digitOK
#print axioms ReplayInteger.payloadOK
#print axioms ReplayInteger.writeOK
#print axioms ReplayInteger.prepOK
#print axioms ReplayInteger.intStepOK
#print axioms ReplayInteger.integerOK
#print axioms ReplayInteger.parseOK
#print axioms ReplayInteger.rawWord
#print axioms ReplayInteger.integerWire
