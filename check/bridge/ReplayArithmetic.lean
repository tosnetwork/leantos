namespace ReplayArithmetic
open ReplayInteger (bitWidth bitWidthExact)
open Machine Machine.Comparison ReplayWidth ReplayOperand ReplayNumeric

def surcharge (k : Nat) := if k = 6 ∨ k = 7 ∨ k = 10 ∨ k = 11 ∨ k = 20 ∨ k = 21 ∨
    k ≥ 40 ∨ (32 ≤ k ∧ k ≤ 35) then 8 else 0
def cost (k : Nat) (q : Bool) := 18 + (if q then 8 else 0) + surcharge k

abbrev Row := Nat × Nat × List (Option Int)
def observe (k l t g : Nat) (q : Bool) (x y : Input) (a : Trial) : Row :=
  let extra := pre l t
  let (code,used) := meter (cost k q) (g-extra) a.1
  let gas := used + extra
  if code ≠ 0 then (code,gas,[some (if code = 14 then Int.ofNat gas else 0)])
  else (0,gas,a.2 :: if k = 50 then [a.2.map (fun _ => (pair x y).2)] else [])

def expected (k i l t g : Nat) (q : Bool) (x y : Int) : Row :=
  let extra := pre l t
  let (code,used,v) := Literal.run (18 + 8*q.toNat + surcharge k) (g-extra) (spec k i l t x y q)
  (code,used+extra,v :: if k = 50 ∧ code = 0 then [(Extrema.step 49 0 l t x y q).2] else [])

def run (k i l t g : Nat) (q : Bool) (x y : Input) :=
  observe k l t g q x y (trial k i l t x y q)

def encode (v : Int) := Numbers.lowBytes 65 (v % 256^65).toNat
def emit (o : Row) :=
  let (st,g,vs) := o
  (st,g,if st = 0 then (vs.filterMap id).flatMap encode else vs.filterMap id)

def input (ls : List Nat) : Input :=
  ⟨(ls.take 32).map Int.ofNat,Int.ofNat (ls[32]?.getD 0)⟩

theorem faultRes (q : Bool) (x : Option Int) : (Arithmetic.result q x).1 ≠ 14 := by
  cases x <;> cases q <;> simp [Arithmetic.result,Literal.push] <;> split <;> simp

theorem no14 (k i l t : Nat) (x y : Int) (q : Bool) : (spec k i l t x y q).1 ≠ 14 := by
  unfold spec
  split
  · unfold Extrema.step
    dsimp only
    repeat' first | exact faultRes _ _ | decide | split
  split
  · unfold Comparison.step
    dsimp only
    repeat' first | decide | split | simp
  split
  · unfold Bits.step
    dsimp only
    grind [Arithmetic.result]
  split
  · unfold Shift.step
    dsimp only
    repeat' first | exact faultRes _ _ | decide | split
  unfold Arithmetic.step
  dsimp only
  repeat' first | exact faultRes _ _ | decide | split

theorem second (i l t : Nat) (x y : Input) (q : Bool) (u : valid x) (v : valid y) :
    (spec 50 i l t (val x) (val y) q).2.map (fun _ => (pair x y).2) =
      (Extrema.step 49 0 l t (val x) (val y) q).2 := by
  have p : Extrema.pair 3 3 (val x) (val y) q =
      ((0,some (pair x y).1),(0,some (pair x y).2)) := Extrema.orderedOutput u v q
  change (Extrema.step 50 i l t (val x) (val y) q).2.map _ = _
  by_cases a : t = 0 ∨ l = 0
  · simp [Extrema.step,a]
  by_cases b : t = 1 ∨ l = 1
  · simp [Extrema.step,a,b]
  by_cases c : t = 2 ∨ l = 2
  · simp [Extrema.step,a,b,c,Arithmetic.result]
  simp [Extrema.pair,Extrema.step] at p
  simp [Extrema.step,a,b,c,p.1,p.2]

theorem extraOK (k l t g : Nat) (q : Bool) (h : l = 2 ∨ t = 2 → g = 1000) (f : Nat)
    (small : f ≠ 14) (bad : (meter (cost k q) (g-pre l t) f).1 = 14) : pre l t = 0 := by
  by_cases p : l = 2 ∨ t = 2
  · have cap : cost k q ≤ 34 := by unfold cost surcharge;split <;> split <;> omega
    have z : pre l t ≤ 52 := by unfold pre;split <;> split <;> omega
    rw [h p] at bad
    unfold meter at bad
    dsimp only at bad
    grind
  simp [pre,show l ≠ 2 by omega,show t ≠ 2 by omega]

theorem observeOK (k l t g : Nat) (q : Bool) (x y : Input) (a : Trial) (v : Option Int)
    (h : l = 2 ∨ t = 2 → g = 1000) (small : a.1 ≠ 14)
    (pairOK : k = 50 → a.2.map (fun _ => (pair x y).2) = v) :
    observe k l t g q x y a =
      (let (st,used,z) := Literal.run (18+8*q.toNat+surcharge k) (g-pre l t) a
       (st,used+pre l t,z :: if k = 50 ∧ st = 0 then [v] else [])) := by
  have eq : 18+8*q.toNat+surcharge k = cost k q := by cases q <;> rfl
  rw [eq,←paid _ _ _ small]
  have r := extraOK k l t g q h a.1 small
  unfold observe settle
  dsimp only
  generalize meter (cost k q) (g-pre l t) a.1 = p at *
  rcases p with ⟨c,u⟩
  by_cases z : c = 0
  · by_cases j : k = 50
    · simp [z,j,pairOK j]
    · simp [z,j]
  by_cases j : c = 14
  · simp [j,r j]
  simp [z,j]

theorem runOK (k i l t g : Nat) (q : Bool) (x y : Input) (u : valid x) (v : valid y)
    (hk : accepted k) (hi : i < 256) (canon : l = 2 → binary k)
    (h : l = 2 ∨ t = 2 → g = 1000) :
    run k i l t g q x y = expected k i l t g q (val x) (val y) := by
  rw [run,trialOK k i l t x y q u v hk hi canon]
  apply observeOK _ _ _ _ _ _ _ _ _ h (no14 k i l t _ _ q)
  intro j
  subst k
  exact second i l t x y q u v

theorem encodes (v : Int) : Arithmetic.represents (encode v) v := by
  refine ⟨?_,by simp [encode,Numbers.lowBytes],?_⟩
  · intro a h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp; omega
  · rw [encode,Numbers.lowValue]
    have := Int.emod_nonneg v (show (256:Int)^65 ≠ 0 by decide)
    have := Int.emod_lt_of_pos v (show (0:Int) < 256^65 by decide)
    omega

theorem unique (xs : List Int) (v : Int) (h : Arithmetic.represents xs v) : encode v = xs := by
  have e := encodes v
  exact Arithmetic.injectiveDigits e.1 h.1 (e.2.1.trans h.2.1.symm) (e.2.2.trans h.2.2.symm)

theorem scalarWire (k i : Nat) (x y : Input) (u : valid x) (v : valid y)
    (hk : k ≤ 8) (hi : i < 256) :
    encode (Arithmetic.eval k i (val x) (val y)) = Arithmetic.digits k i (wide x) (wide y) :=
  unique _ _ (Arithmetic.digitsValue (Bits.wideReady u) (Bits.wideReady v) k i hk hi)

theorem dataWire (x : Input) (u : valid x) : encode (val x) = wide x := unique _ _ (Bits.wideReady u)

theorem absoluteWire (x : Input) (u : valid x) : encode (Int.ofNat (val x).natAbs) =
    Extrema.absolute x.bytes x.sign := unique _ _ (Extrema.absoluteValue u)

def validBytes (xs : List Nat) : Prop :=
  xs.length = 33 ∧ (∀ a ∈ xs, a ≤ 255) ∧ (xs[32]? = some 0 ∨ xs[32]? = some 255)

theorem rawRow (k i l t g : Nat) (q : Bool) (x y : List Nat) (u : validBytes x) (v : validBytes y)
    (hk : accepted k) (hi : i < 256) (canon : l = 2 → binary k)
    (h : l = 2 ∨ t = 2 → g = 1000) :
    emit (run k i l t g q (input x) (input y)) =
      emit (expected k i l t g q (ReplayInteger.parse x) (ReplayInteger.parse y)) := by
  have a := ReplayInteger.rawWord x u.1 u.2.1 u.2.2
  have b := ReplayInteger.rawWord y v.1 v.2.1 v.2.2
  rw [runOK _ _ _ _ _ _ (input x) (input y) a.1 b.1 hk hi canon h,a.2,b.2]
  rfl

def inRange (v : Option Int) := ∀ n, v = some n → -(2^256) ≤ n ∧ n < 2^256

theorem resultRange (q : Bool) (o : Option Int) : inRange (Arithmetic.result q o).2 := by
  cases o <;> cases q <;> simp [inRange,Arithmetic.result,Literal.push] <;> split <;> simp_all

theorem cmpRange (k i : Nat) (x y : Int) (v : -(2^256) ≤ y ∧ y < 2^256) :
    -(2^256) ≤ Comparison.eval k i x y ∧ Comparison.eval k i x y < 2^256 := by
  unfold Comparison.eval
  split <;> simp [Comparison.flag,Comparison.sign] <;> grind

theorem bitsRange (k i l t : Nat) (x y : Input) (u : valid x) (v : valid y) (q : Bool) :
    inRange (Bits.step k i l t (val x) (val y) q).2 := by
  have hx : -(2^256) ≤ val x ∧ val x < 2^256 := available u
  have hy : -(2^256) ≤ val y ∧ val y < 2^256 := available v
  have hz : Bits.width (k == 42) (val y) ≤ 257 := by
    unfold val
    rw [←bitWidthExact _ _ _ v]
    exact fits16 _ _ _
  let z := Bits.logic k (BitVec.ofInt 257 (val x)) (BitVec.ofInt 257 (val y))
  have hl : -(2^256) ≤ z.toInt := BitVec.le_toInt z
  have hr : z.toInt < 2^256 := BitVec.toInt_lt
  unfold z at hl hr
  unfold Bits.step inRange
  dsimp only
  grind [Arithmetic.result]

theorem specRange (k i l t : Nat) (x y : Input) (u : valid x) (v : valid y) (q : Bool) :
    inRange (spec k i l t (val x) (val y) q).2 := by
  have no : inRange none := by simp [inRange]
  unfold spec
  split
  · unfold Extrema.step
    dsimp only
    repeat' first | exact no | exact resultRange _ _ | split
  split
  · have a := cmpRange k i (val x) (val y) (available v)
    unfold Comparison.step inRange
    dsimp only
    grind [Comparison.flag]
  split
  · exact bitsRange k i l t x y u v q
  split
  · unfold Shift.step
    dsimp only
    repeat' first | exact no | exact resultRange _ _ | split
  unfold Arithmetic.step
  dsimp only
  repeat' first | exact no | exact resultRange _ _ | split

theorem roundtrip (v : Option Int) (h : inRange v) :
    v.map (fun n => Arithmetic.readSigned (encode n)) = v := by
  cases v with
  | none => rfl
  | some n =>
    have b := h n rfl
    simp [Arithmetic.decoded (encodes n) (by omega)]

theorem primary (k i l t : Nat) (x y : Input) (u : valid x) (v : valid y) (q : Bool) :
    (spec k i l t (val x) (val y) q).2.map (fun n => Arithmetic.readSigned (encode n)) =
      (spec k i l t (val x) (val y) q).2 :=
  roundtrip _ (specRange k i l t x y u v q)

theorem secondary (l t : Nat) (x y : Input) (u : valid x) (v : valid y) (q : Bool) :
    (Extrema.step 49 0 l t (val x) (val y) q).2.map (fun n => Arithmetic.readSigned (encode n)) =
      (Extrema.step 49 0 l t (val x) (val y) q).2 :=
  primary 49 0 l t x y u v q
end ReplayArithmetic
#print axioms ReplayArithmetic.faultRes
#print axioms ReplayArithmetic.no14
#print axioms ReplayArithmetic.second
#print axioms ReplayArithmetic.extraOK
#print axioms ReplayArithmetic.observeOK
#print axioms ReplayArithmetic.runOK
#print axioms ReplayArithmetic.encodes
#print axioms ReplayArithmetic.unique
#print axioms ReplayArithmetic.scalarWire
#print axioms ReplayArithmetic.dataWire
#print axioms ReplayArithmetic.absoluteWire
#print axioms ReplayArithmetic.rawRow
#print axioms ReplayArithmetic.resultRange
#print axioms ReplayArithmetic.cmpRange
#print axioms ReplayArithmetic.bitsRange
#print axioms ReplayArithmetic.specRange
#print axioms ReplayArithmetic.roundtrip
#print axioms ReplayArithmetic.primary
#print axioms ReplayArithmetic.secondary
