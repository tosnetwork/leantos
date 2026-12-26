
namespace ReplayBytes
open Machine Machine.Arithmetic

abbrev Word := List Nat
def wide (x : Word) := x.map Int.ofNat
def Valid (x : Word) := ∀ a ∈ x, a < 256

theorem valid {x : Word} (u : legal (wide x)) : Valid x := by
  intro a ha
  have t := u a (List.mem_map_of_mem (f:=Int.ofNat) ha)
  omega

def cmp : Nat → Word → Word → Nat
  | c,a::x,b::y => cmp (common_refine c a b) x y
  | c,_,_ => c

theorem compareLoop (c : Nat) (x y : Word) :
    (cmp c x y : Int) = Comparison.compareBytes c (wide x) (wide y) := by
  induction x generalizing y c with
  | nil => simp [cmp,wide,Comparison.compareBytes]
  | cons a x ih =>
    cases y with
    | nil => simp [cmp,wide,Comparison.compareBytes]
    | cons b y =>
      rw [cmp,ih]
      simp [wide,Comparison.compareBytes,Comparison.refine,common_refine] <;> grind

theorem compareExact {x y : Word} (u : legal (wide x)) (v : legal (wide y))
    (hx : x.length = 65) (hy : y.length = 65) :
    (cmp 1 x y : Int) = Comparison.refine 1 (value (wide x)) (value (wide y)) := by
  rw [compareLoop,Comparison.bytes u v (by simp [wide,hx,hy])];rfl

def difference : Word → Word → Bool → Word
  | a::x,b::y,c =>
    let v := common_divisionDiff a b c
    v%256 :: difference x y (decide (v < 256))
  | _,_,_ => []

theorem diffDigit (a b : Nat) (c : Bool) (ha : a < 256) (hb : b < 256) :
    let v := common_divisionDiff a b c
    v < 512 ∧ (v : Int) = a + 256 - (b:Int) - c.toNat := by
  cases c <;> simp [common_divisionDiff] <;> omega

theorem diffLoop {x y : Word} (hx : Valid x) (hy : Valid y) (c : Bool) :
    wide (difference x y c) = Division.subtract (wide x) (wide y) c.toNat := by
  induction x generalizing y c with
  | nil => simp [wide,difference,Division.subtract]
  | cons a x ih =>
    cases y with
    | nil => simp [wide,difference,Division.subtract]
    | cons b y =>
      have t := (diffDigit a b c (hx a (by simp)) (hy b (by simp))).2
      let v := common_divisionDiff a b c
      change (v : Int) = _ at t
      change wide (v%256 :: difference x y (decide (v < 256))) = Division.subtract _ _ _
      simp only [wide,List.map_cons,Division.subtract]
      rw [show (difference x y (decide (v < 256))).map Int.ofNat =
        Division.subtract (wide x) (wide y) (decide (v < 256)).toNat from
          ih (fun i hi => hx i (by simp [hi])) (fun i hi => hy i (by simp [hi])) _]
      by_cases h : v < 256 <;> simp [h,wide,← t] <;> split <;> first | rfl | omega

theorem subtractExact {x y : Word} {a b : Int}
    (u : represents (wide x) a) (v : represents (wide y) b) :
    represents (wide (difference x y false)) (a-b) := by
  rw [diffLoop (valid u.1) (valid v.1)]
  exact Division.subtractValue u v

def shift : Word → Nat → Word
  | [],_ => []
  | a::x,c =>
    let v := common_limb a 2 0 c
    v%256 :: shift x (v/256)

theorem shiftLoop (x : Word) (c : Nat) :
    wide (shift x c) = row 2 (wide x) (List.replicate x.length 0) c := by
  induction x generalizing c with
  | nil => simp [wide,shift,row]
  | cons a x ih =>
    change wide (common_limb a 2 0 c % 256 :: shift x (common_limb a 2 0 c / 256)) = _
    rw [show ∀ d ds, wide (d::ds) = (d:Int)::wide ds from fun _ _ => rfl,ih]
    simp [wide,List.replicate_succ,row,common_limb,Int.mul_comm]

theorem stepExact {x : Word} {a : Int} (u : represents (wide x) a) (c : Nat) (hc : c < 2) :
    represents (wide (shift x c)) (2*a+c) := by
  have len : x.length = 65 := by simpa [wide] using u.2.1
  rw [shiftLoop,len]
  exact Division.shiftValue u (by omega)

def invert : Word → Nat → Word
  | [],_ => []
  | a::x,c =>
    let v := common_complementByte a c
    v%256 :: invert x (v/256)

theorem carry (a c : Nat) (ha : a < 256) (hc : c < 2) :
    common_limb a 2 0 c < 512 ∧ common_complementByte a c < 257 ∧
    common_limb a 2 0 c / 256 < 2 ∧ common_complementByte a c / 256 < 2 := by
  unfold common_limb common_complementByte
  omega

theorem invertLoop {x : Word} (hx : Valid x) (c : Nat) :
    wide (invert x c) = row 0 [] (Arithmetic.flip (wide x)) c := by
  induction x generalizing c with
  | nil => simp [wide,invert,row,Arithmetic.flip]
  | cons a x ih =>
    change wide (common_complementByte a c % 256 :: invert x (common_complementByte a c / 256)) = _
    rw [show ∀ d ds, wide (d::ds) = (d:Int)::wide ds from fun _ _ => rfl,ih (fun d hd => hx d (by simp [hd]))]
    have h := hx a (by simp)
    simp [wide,Arithmetic.flip,row,common_complementByte,Int.natCast_sub (show a ≤ 255 by omega)]

theorem negateExact {x : Word} {a : Int} (u : represents (wide x) a) :
    represents (wide (invert x 1)) (-a) := by
  rw [invertLoop (valid u.1)]
  exact negateLoop u

def signCheck : Word → Bool
  | [] => false
  | d::ds => common_signByte d == 1 && ds.all (· == d)

def fits (x : Word) := signCheck (x.drop 32)

theorem uniformTail (s : Word) (len : s ≠ []) :
    signCheck s = true ↔ uniform (wide s) := by
  cases s with
  | nil => contradiction
  | cons a as =>
    simp [wide,uniform,signCheck,common_signByte,List.all_eq_true]
    grind

theorem fitsExact {x : Word} (h : x.length = 65) :
    fits x = true ↔ uniform ((wide x).drop 32) := by
  have hn : x.drop 32 ≠ [] := fun e => by
    have d := congrArg List.length e
    simp [h] at d
  rw [fits,uniformTail _ hn]
  simp [wide]

theorem fitsRange {x : Word} {a : Int} (u : represents (wide x) a)
    (ha : -(2^512) ≤ a ∧ a ≤ 2^512) :
    fits x = true ↔ -(2^256) ≤ a ∧ a < 2^256 := by
  rw [fitsExact (by simpa [wide] using u.2.1),fitsLoop u ha]

def output (x : Word) (ok : Bool) :=
  (List.range 33).map fun i => common_outputByte ok i (x[i]?.getD 0)

def marker : Word := List.replicate 32 0 ++ [1]

theorem outputExact (x : Word) (h : x.length = 65) (ok : Bool) :
    output x ok = if ok then x.take 33 else marker := by
  cases ok
  · simp [output,common_outputByte]
    decide
  · simp [output,common_outputByte]
    apply List.ext_getElem
    · simp [h]
    · intro i hi hj
      have e : i < x.length := by simp [h] at *;omega
      simp [List.getElem?_eq_getElem e]

theorem markerValue : value (wide marker) = 2^256 := by decide +kernel

theorem readback {x : Word} {a : Int} (u : represents (wide x) a) :
    value (wide (output x true)) = a % 256^33 := by
  have h : x.length = 65 := by simpa [wide] using u.2.1
  rw [outputExact _ h]
  have low : legal ((wide x).take 33) := fun b hb => u.1 b (List.mem_of_mem_take hb)
  have b := Arithmetic.range low
  have e := Arithmetic.foldValue ((wide x).take 33) ((wide x).drop 33)
  rw [List.take_append_drop, u.2.2,List.length_take,u.2.1] at e
  rw [List.length_take,u.2.1] at b
  change a % 256^65 = value _ + 256^33 * value _ at e
  change 0 ≤ value _ ∧ value ((wide x).take 33) < 256^33 at b
  simp only [↓reduceIte,wide,List.map_take] at *
  have eq : a % 256^33 = a % 256^65 % 256^33 := by
    symm
    apply Int.emod_emod_of_dvd
    exact ⟨256^32, by decide⟩
  rw [eq,e, Int.add_mul_emod_self_left,Int.emod_eq_of_lt b.1 b.2]

def choose (ds : Word) (p : Nat × Word) (b : Nat) : Nat × Word :=
  let r := shift p.2 b
  if cmp 1 r ds = 0 then (2*p.1,r) else (2*p.1+1,difference r ds false)

def pair (p : Nat × Word) (s : Nat × Nat) :=
  p.1 = s.1 ∧ represents (wide p.2) s.2

theorem chooseExact {d b : Nat} {ds : Word} {p : Nat × Word} {s : Nat × Nat}
    (pos : 0 < d) (fit : d ≤ 2^256) (bit : b < 2) (bound : s.2 < d)
    (u : pair p s) (v : represents (wide ds) d) :
    pair (choose ds p b) (Division.appendBit d s b) := by
  have sh := stepExact u.2 _ bit
  have comp := Division.compareUnsigned sh v (by omega) (by omega)
  rw [← show (cmp 1 (shift p.2 b) ds : Int) =
    Comparison.compareBytes 1 (wide (shift p.2 b)) (wide ds) from compareLoop _ _ _] at comp
  have iff : cmp 1 (shift p.2 b) ds = 0 ↔ 2*s.2+b < d := by
    unfold Comparison.refine at comp
    split at comp
    · omega
    split at comp <;> omega
  simp only [choose,Division.appendBit,pair,iff,u.1]
  split
  · exact ⟨rfl,by simpa using sh⟩
  · rename_i h
    refine ⟨rfl,?_⟩
    rw [Int.natCast_sub (by omega)]
    simpa using subtractExact sh v

def consumeWords (ns ds : Word) : Nat → Nat → Nat × Word
  | _,0 => (0,List.replicate 65 0)
  | j,k+1 =>
    let flag := (Machine.Bits.digit (wide ns) (j/8)).testBit (j%8)
    choose ds (consumeWords ns ds (j+1) k) (if flag then 1 else 0)

theorem scanWords {n d : Nat} {ns ds : Word} (j k : Nat)
    (hn : n < 2^513) (pos : 0 < d) (hd : d ≤ 2^256)
    (u : represents (wide ns) n) (v : represents (wide ds) d)
    (budget : j+k ≤ 520) (bound : n < 2^(j+k)) :
    pair (consumeWords ns ds j k) (Division.consume n d j k) := by
  induction k generalizing j with
  | zero =>
    rw [consumeWords,Division.consume]
    exact ⟨rfl, by simpa [wide,blank] using blankValue⟩
  | succ k ih =>
    have len : n < 2^(j+1+k) := by rwa [show j+1+k = j+(k+1) by omega]
    have bit := Division.magnitudeBit u (by omega) j (by omega)
    simp only [Int.toNat_natCast] at bit
    rw [consumeWords,Division.consume,bit]
    apply chooseExact pos hd _ _ (ih _ (by omega) len) v
    · split <;> decide
    · rw [Division.highPart pos len]
      exact Nat.mod_lt _ pos

set_option exponentiation.threshold 520 in
theorem quotientWords {n d : Nat} {ns ds : Word}
    (hn : n < 2^513) (pos : 0 < d) (hd : d ≤ 2^256)
    (u : represents (wide ns) n) (v : represents (wide ds) d) :
    pair (consumeWords ns ds 0 520) (n/d,n%d) := by
  have t := scanWords 0 520 hn pos hd u v (by decide) (by omega)
  rwa [Division.quotient pos (by omega)] at t
end ReplayBytes
#print axioms ReplayBytes.valid
#print axioms ReplayBytes.compareLoop
#print axioms ReplayBytes.compareExact
#print axioms ReplayBytes.diffDigit
#print axioms ReplayBytes.diffLoop
#print axioms ReplayBytes.subtractExact
#print axioms ReplayBytes.shiftLoop
#print axioms ReplayBytes.stepExact
#print axioms ReplayBytes.carry
#print axioms ReplayBytes.invertLoop
#print axioms ReplayBytes.negateExact
#print axioms ReplayBytes.uniformTail
#print axioms ReplayBytes.fitsExact
#print axioms ReplayBytes.fitsRange
#print axioms ReplayBytes.outputExact
#print axioms ReplayBytes.markerValue
#print axioms ReplayBytes.readback
#print axioms ReplayBytes.chooseExact
#print axioms ReplayBytes.scanWords
#print axioms ReplayBytes.quotientWords
