
namespace ReplayDivision
open Machine Machine.Arithmetic Machine.Division ReplayBytes
open VMMap (divisionEntry divisionPower divisionSelect divisionStatus)
def atBit (xs : Word) (i : Nat) := (xs[i/8]?.getD 0).testBit (i%8)
def write (xs : Word) (j : Nat) :=
  xs.set (j/8) ((xs[j/8]?.getD 0) ||| (1 <<< (j%8)))

def shape (xs : Word) := xs.length = 65 ∧ Valid xs

theorem writeShape {xs : Word} {j : Nat} (v : shape xs) (h : j < 520) :
    shape (write xs j) := by
  have p : j/8 < xs.length := by rw [v.1];omega
  have hd : xs[j/8]?.getD 0 < 256 := by
    rw [List.getElem?_eq_getElem p]
    exact v.2 _ (List.getElem_mem p)
  have hw : xs[j/8]?.getD 0 ||| (1 <<< (j%8)) < 256 := by
    rw [Nat.shiftLeft_eq,Nat.one_mul]
    exact Nat.or_lt_two_pow (n:=8) hd (Nat.pow_lt_pow_right (by decide : 1 < (2:Nat)) (by omega))
  refine ⟨by simp [write,v.1],?_⟩
  intro a ha
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
  rw [write,List.getElem?_set] at hi
  split at hi
  · exact Option.some.inj hi ▸ hw
  · exact v.2 a (List.mem_iff_getElem?.mpr ⟨i,hi⟩)

theorem writeBit (xs : Word) (j i : Nat) (hj : j/8 < xs.length) :
    atBit (write xs j) i = (atBit xs i || decide (j = i)) := by
  simp only [atBit,write,List.getElem?_set]
  by_cases h : j/8 = i/8
  · rw [ite_eq_left h,ite_eq_left hj]
    simp only [Option.getD_some,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_or,Nat.testBit_two_pow]
    simp only [h,show j%8 = i%8 ↔ j = i by omega]
  · simp [h,show j ≠ i by omega]

def placed (xs : Word) (q j : Nat) :=
  shape xs ∧ ∀ i < 520, atBit xs i = (q*2^j).testBit i

theorem place {xs : Word} {q j : Nat} (v : placed xs q (j+1)) (hj : j < 520) (set : Bool) :
    placed (if set then write xs j else xs) (2*q+set.toNat) j := by
  refine ⟨by cases set; exact v.1; exact writeShape v.1 hj,?_⟩
  intro i hi
  have p : j/8 < xs.length := by rw [v.1.1];omega
  by_cases h : j < i
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ i by omega)
    have t : i-j = r+1 := by omega
    cases set <;> simp [writeBit _ _ _ p,v.2 i hi,Nat.testBit_mul_two_pow,
      show j ≠ i by omega,show j+1 ≤ i by omega,show j ≤ i by omega,
      show i-(j+1)=r by omega,t,Nat.testBit_succ, show (2*q+1)/2=q by omega]
  by_cases he : j = i
  · subst i
    cases set <;> simp [writeBit _ _ _ p,v.2 _ hi,Nat.testBit_mul_two_pow,Nat.testBit_zero] <;> omega
  · cases set <;> simp [writeBit _ _ _ p,v.2 _ hi,Nat.testBit_mul_two_pow,he,show ¬j ≤ i by omega,
       show ¬ j+1 ≤ i by omega]

def zero : Word := List.replicate 65 0

theorem blankPlaced (j : Nat) : placed zero 0 j := by
  refine ⟨⟨by simp [zero],fun a ha => by simp [zero] at ha;omega⟩,?_⟩
  intro i hi
  simp only [atBit,zero,List.getElem?_replicate,ite_eq_left (show i/8 < 65 by omega)]
  simp

def runBytes (ns ds : Word) : Nat → Nat → Word × Word
  | _,0 => (zero,zero)
  | j,k+1 =>
    let p := runBytes ns ds (j+1) k
    let r := shift p.2 (if (Machine.Bits.digit (wide ns) (j/8)).testBit (j%8) then 1 else 0)
    if cmp 1 r ds = 0 then (p.1,r) else (write p.1 j,difference r ds false)

theorem correspondence (ns ds : Word) (j k : Nat) (lim : j+k ≤ 520) :
    placed (runBytes ns ds j k).1 (consumeWords ns ds j k).1 j ∧
    (runBytes ns ds j k).2 = (consumeWords ns ds j k).2 := by
  induction k generalizing j with
  | zero => exact ⟨blankPlaced j,rfl⟩
  | succ k ih =>
    obtain ⟨p,e⟩ := ih (j+1) (by omega)
    rw [runBytes,consumeWords,choose]
    simp only [e]
    split <;> split
    · exact ⟨place p (by omega) false,rfl⟩
    · exact ⟨place p (by omega) true,rfl⟩
    · exact ⟨place p (by omega) false,rfl⟩
    · exact ⟨place p (by omega) true,rfl⟩

set_option exponentiation.threshold 520
theorem readPlaced {xs : Word} {q : Nat} (v : placed xs q 0) (lt : q < 2^513) :
    value (wide xs) = q := by
  have valid : legal (wide xs) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have := v.1.2 b hb
    change 0 ≤ (b:Int) ∧ (b:Int) < 256
    omega
  have len : (wide xs).length = 65 := by simp [wide,v.1.1]
  have r := Arithmetic.range valid
  rw [len] at r
  suffices (value (wide xs)).toNat = q by omega
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 520
  · have b := Bits.position valid (i/8) (i%8) (by omega) (by omega)
    rw [Nat.div_add_mod] at b
    rw [← b]
    have e := v.2 i h
    have hi : i/8 < xs.length := by rw [v.1.1];omega
    simpa [atBit,wide,Bits.digit,List.getElem?_eq_getElem hi] using e
  · have big : 2^520 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega),Nat.testBit_lt_two_pow (by omega)]

theorem divisionLoop {n d : Nat} {ns ds : Word} (hn : n < 2^513)
    (pos : 0 < d) (hd : d ≤ 2^256) (u : represents (wide ns) n) (v : represents (wide ds) d) :
    let p := runBytes ns ds 0 520
    (value (wide p.1),value (wide p.2)) = (((n/d:Nat):Int),((n%d:Nat):Int)) := by
  obtain ⟨a,b⟩ := correspondence ns ds 0 520 (by decide)
  obtain ⟨e,z⟩ := quotientWords hn pos hd u v
  rw [e] at a
  dsimp only
  rw [b,readPlaced a (Nat.lt_of_le_of_lt (Nat.div_le_self n d) hn),
    readMagnitude z (by have := Nat.mod_lt n pos;omega)]

def encode : Nat → Nat → Word
  | 0,_ => []
  | k+1,n => n%256 :: encode k (n/256)

theorem serialize (k n : Nat) (h : n < 256^k) :
    legal (wide (encode k n)) ∧ (wide (encode k n)).length = k ∧ value (wide (encode k n)) = n := by
  induction k generalizing n with
  | zero => simp [encode,wide,legal,value,show n = 0 by simpa using h]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨ok,len,val⟩ := ih (n/256) (by omega)
    have step : wide (encode (k+1) n) = ((n%256:Nat):Int) :: wide (encode k (n/256)) := rfl
    rw [step,List.length_cons,len,value,val]
    refine ⟨?_,rfl,by omega⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|t
    · omega
    · exact ok a t

def pack (a : Int) := encode 65 (a%256^65).toNat

theorem packed (a : Int) : represents (wide (pack a)) a := by
  obtain ⟨u,l,v⟩ := serialize 65 (a%256^65).toNat (by omega)
  exact ⟨u,l,by unfold pack;rw [v];omega⟩

def inc (f : Nat) (neg : Bool) (r d : Int) :=
  common_divisionRound f neg (decide (r = 0))
    (if 2*r < d then 0 else if 2*r = d then 1 else 2)

theorem increment (f : Nat) (neg : Bool) (r d : Int) :
    inc f neg r d = increase (f%4) neg r d := by
  cases neg <;> simp [inc,common_divisionRound,increase] <;> grind

def finish (f : Nat) (nx ny : Bool) (q r d : Int) :=
  let neg := nx ^^ ny
  let up := inc f neg r d
  (restore neg (if up then q+1 else q),restore nx (if up then r-d else r))

theorem roundTrip (f : Nat) (nx ny : Bool) (q r d : Int) :
    finish f nx ny q r d = route (f%4) nx ny q r d := by
  simp only [finish,increment,route,adjust]
  split <;> rfl

def raw (xs : List Int) := xs.map Int.toNat

theorem rawExact {xs : List Int} (h : legal xs) : wide (raw xs) = xs := by
  simp only [wide,raw,List.map_map]
  apply List.map_congr_left (g:=id) _ |>.trans (List.map_id _)
  intro a ha
  have := h a ha
  simp [Int.toNat_of_nonneg this.1]

def arithmetic (f : Nat) (xs ds : List Int) :=
  let ns := raw (normalize xs)
  let den := raw (normalize ds)
  let p := runBytes ns den 0 520
  finish f (decide ((128:Int) ≤ xs[64]?.getD 0)) (decide ((128:Int) ≤ ds[64]?.getD 0))
    (value (wide p.1)) (value (wide p.2)) (value (wide den))

theorem signedLoop (f : Nat) (n d : Int) {xs ds : List Int} (u : represents xs n)
    (v : represents ds d) (hn : n.natAbs < 2^513)
    (hd : d.natAbs ≤ 2^256) (pos : d ≠ 0) (mode : f%4 ≤ 2) :
    arithmetic f xs ds = signed (f%4) n d := by
  have t1 := absolute u hn
  have t2 := absolute v (by omega)
  have a : represents (wide (raw (normalize xs))) n.natAbs := by rw [rawExact t1.1];exact t1
  have b : represents (wide (raw (normalize ds))) d.natAbs := by rw [rawExact t2.1];exact t2
  have t := divisionLoop hn (show 0 < d.natAbs by omega) hd a b
  simp only [Prod.mk.injEq] at t
  simp only [arithmetic,t.1,t.2,readMagnitude b (by omega),Division.signByte u hn,
    Division.signByte v (by omega)]
  rw [roundTrip,rounding (x:=(n.natAbs:Int)) mode (by omega)
    _ _ (Int.natCast_ediv _ _).symm (Int.natCast_emod _ _).symm,restored,restored]

def exactWord (a : Int) := -(2^256) ≤ a ∧ a < 2^256

def operand (k s : Nat) (y : Int) :=
  if common_divisionProduct k then y else
  if common_divisionPower k = 2 then (2:Int)^(s-1) else 1

def divisor (k s : Nat) (z : Int) :=
  if common_divisionPower k = 1 then (2:Int)^(s-1) else z

def pairOut (k f s : Nat) (x y z w : Int) :=
  let d := divisor k s z
  if s = 0 ∨ 257 < s ∨ d = 0 then (nan,nan)
  else
    let n := product (wide (pack x)) (wide (pack (operand k s y))) (wide (pack (if f < 4 then w else 0)))
    let p := arithmetic f n (wide (pack d))
    (clip p.1,clip p.2)

theorem payload (k f s : Nat) (x y z w : Int) (op : k ≤ 12) (mode : f%4 ≤ 2)
    (hx : exactWord x) (hy : exactWord y) (hz : exactWord z) (hw : exactWord w) :
    let p := pairOut k f s x y z w
    Division.select f p.1 p.2 = Division.values k f s x y z w := by
  rw [divisionPower _ _ _ _ _ _ _ op]
  unfold exactWord at *
  simp only [pairOut,← divisor.eq_def,← operand.eq_def]
  split
  · rfl
  rename_i valid
  have hs : s ≤ 257 := by omega
  have a : (2:Int)^(s-1) ≤ 2^256 := by
    simpa using Int.ofNat_le.mpr (Nat.pow_le_pow_right (show 0 < 2 by decide) (show s-1 ≤ 256 by omega))
  have b : 0 ≤ (2:Int)^(s-1) := Int.pow_nonneg (by decide)
  have bound : (divisor k s z).natAbs ≤ 2^256 := by unfold divisor; split <;> omega
  have prod : -(2^256) ≤ operand k s y ∧ operand k s y ≤ 2^256 := by
    unfold operand
    split
    · omega
    split <;> omega
  rw [signedLoop _ _ _ (addProduct (packed _) (packed _) (packed _)) (packed _) (numeratorBound (by omega) prod (by split <;> omega))
    bound (by omega) mode]

abbrev Answer := Nat × Nat × List Int

def charged (k g e : Nat) (out : List Int) : Answer :=
  let cost := common_divisionWidth k
  let code := common_code cost g e
  let gas := common_spend cost g e
  if code = 0 then (0,gas,out) else (code,gas,[if code = 14 then (gas:Int) else 0])

def driver (k f t s g : Nat) (x y z w : Int) : Answer :=
  let err := common_divisionEntry k f t s
  if err = 0 then
    let p := pairOut k f s x y z w
    let m := common_divisionSelect f
    let e := common_divisionStatus k (decide (m = 2 ∨ p.1 ≠ nan)) (decide (m = 1 ∨ p.2 ≠ nan))
    let out := if m = 1 then [p.1] else if m = 2 then [p.2] else [p.1,p.2]
    charged k g e out
  else charged k g err []

theorem costed (k f t s g : Nat) (x y z w : Int) :
    let out := Division.values k f s x y z w
    charged k g (fault k f t s out) out = Division.run k f t s g x y z w := by
  let err := fault k f t s (Division.values k f s x y z w)
  have cost : common_divisionWidth k = if 7 ≤ k ∨ k = 2 ∨ k = 5 then 34 else 26 := by
    unfold common_divisionWidth;grind
  have h : err ≠ 14 := by
    unfold err fault
    grind
  have e : common_spend (common_divisionWidth k) g err =
      Page.charge g 0 [common_divisionWidth k, if err = 0 then 5 else 50] := by
    simp [common_spend,Page.charge]
  simp only [charged,common_code,Division.run,← cost]
  unfold err at *
  simp only [e]
  grind

theorem entryFailure (k f t s : Nat) (out : List Int) (bad : common_divisionEntry k f t s ≠ 0) :
    fault k f t s out = common_divisionEntry k f t s := by
  rw [divisionEntry] at *
  simp [fault] at *
  grind

theorem whole (k f t s g : Nat) (x y z w : Int) (op : k ≤ 12)
    (hx : exactWord x) (hy : exactWord y) (hz : exactWord z) (hw : exactWord w) :
    driver k f t s g x y z w = Division.run k f t s g x y z w := by
  have c := costed k f t s g x y z w
  dsimp only at c
  rw [← c,driver]
  dsimp only
  split
  next ok =>
    have mode : f%4 ≤ 2 := by
      unfold common_divisionEntry at ok
      split at ok <;> omega
    have p := payload k f s x y z w op mode hx hy hz hw
    dsimp only at p
    have t1 := divisionStatus k f t s (pairOut k f s x y z w).1 (pairOut k f s x y z w).2 ok
    dsimp only at t1
    rw [t1,← divisionSelect,p]
  next bad =>
    rw [entryFailure _ _ _ _ _ bad]
    simp only [charged,common_code]
    split <;> simp_all

def unpack (bs : Word) : Option Int :=
  let sign : Nat := bs[32]?.getD 1
  if bs.length = 33 ∧ bs.all (· < 256) ∧ (sign = 0 ∨ sign = 255)
    then some (Comparison.number (wide (bs.take 32)) sign) else none

theorem available {bs : Word} {n : Int} (h : unpack bs = some n) : exactWord n := by
  simp [unpack,List.all_eq_true] at h
  obtain ⟨⟨len,ok,tag⟩,rfl⟩ := h
  apply Comparison.available
  refine ⟨?_,by simp [wide,len],by omega⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have := ok i (List.mem_of_mem_take hi)
  change 0 ≤ (i:Int) ∧ (i:Int) < 256
  omega

def emit (n : Int) := output (pack n) true

theorem emitted (n : Int) :
    (emit n).length = 33 ∧ value (wide (emit n)) = n % 256^33 := by
  have len : (pack n).length = 65 := by simpa [wide] using (packed n).2.1
  exact ⟨by simp [emit,outputExact _ len,len],readback (packed _)⟩

def render (key : Nat) (a : Answer) :=
  key::a.1::a.2.1::(if a.1 = 0 then a.2.2.flatMap emit else a.2.2.map Int.toNat)

abbrev Impl := Nat → Nat → Nat → Nat → Nat → Int → Int → Int → Int → Answer

def command (impl : Impl) : Word → Option Word
  | key::2034::k::f::t::s::g::bs => do
    guard (key < 2^64 ∧ k ≤ 12 ∧ f ≤ 15 ∧ t ≤ 3 ∧ s ≤ 258 ∧ g ≤ 200 ∧ bs.length = 132)
    guard (k ∉ [2,5,7] ∨ 2 ≤ s ∧ s ≤ 257)
    guard (k ∉ [0,3,8,10] ∨ s = 1)
    let x ← unpack (bs.take 33)
    let y ← unpack ((bs.drop 33).take 33)
    let z ← unpack ((bs.drop 66).take 33)
    let w ← unpack ((bs.drop 99).take 33)
    return render key (impl k f t s g x y z w)
  | _ => none

theorem commandExact : command driver = command Division.run := by
  funext xs
  unfold command
  split
  · rename_i key k f t s g bs
    by_cases hk : k ≤ 12
    · cases a : unpack (bs.take 33) <;>
      cases b : unpack ((bs.drop 33).take 33) <;>
      cases c : unpack ((bs.drop 66).take 33) <;>
      cases d : unpack ((bs.drop 99).take 33) <;>
      try rfl
      simp
      rw [whole _ _ _ _ _ _ _ _ _ hk (available a) (available b) (available c) (available d)]
    · simp [hk,guard];rfl
  · rfl
end ReplayDivision
#print axioms ReplayDivision.writeShape
#print axioms ReplayDivision.writeBit
#print axioms ReplayDivision.place
#print axioms ReplayDivision.blankPlaced
#print axioms ReplayDivision.correspondence
#print axioms ReplayDivision.readPlaced
#print axioms ReplayDivision.divisionLoop
#print axioms ReplayDivision.serialize
#print axioms ReplayDivision.packed
#print axioms ReplayDivision.increment
#print axioms ReplayDivision.roundTrip
#print axioms ReplayDivision.rawExact
#print axioms ReplayDivision.signedLoop
#print axioms ReplayDivision.payload
#print axioms ReplayDivision.costed
#print axioms ReplayDivision.entryFailure
#print axioms ReplayDivision.whole
#print axioms ReplayDivision.available
#print axioms ReplayDivision.emitted
#print axioms ReplayDivision.commandExact
