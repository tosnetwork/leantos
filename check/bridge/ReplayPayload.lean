namespace ReplayPayload
open Machine
open ReplayCells (output)
open ReplayVectors
abbrev Tokens := List Nat

-- The host prints literal bytes. Require the Machine value, status and
-- charge to agree after decoding before accepting those bytes.
def literal (raw : Bool) (key g n op : Nat) (args : Tokens) : Option Tokens :=
  let k := op%256
  let ys := args.map (·%256)
  if g < 2^32 ∧ n = args.length+1 ∧ n ≤ 34 ∧ op < 2^32 ∧ args.all (· < 2^32) ∧
      112 ≤ k ∧ k ≤ 133 ∧ (k = 128 → args.length ≤ 1) then
    let w := ReplayLiteral.literalWire k g ys
    if raw ∨ ReplayLiteral.unpack w = Literal.run (Literal.base k ys) g (Literal.read k ys)
    then some (ReplayState.tagged key w) else none
  else none

theorem literalExact (key g n op : Nat) (args : Tokens) :
    literal true key g n op args = literal false key g n op args := by
  unfold literal
  dsimp only
  split
  · rename_i h
    obtain ⟨_,_,_,_,_,lo,hi,one⟩ := h
    have bytes : ∀ x ∈ args.map (·%256), x < 256 := by
      intro x hx
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      omega
    simp [ReplayLiteral.literalRow _ g _ lo hi bytes (by simpa using one)]
  · rfl

def varInt (raw : Bool) (key k g t n r : Nat) (bs : Tokens) : Option Tokens :=
  if k < 8 ∧ g ≤ 1000 ∧ n ≤ 1023 ∧ r ≤ 4 ∧
    (k%4 ≥ 2 → t ≤ 5 ∧ bs.length = 33 ∧ bs.all (· ≤ 255) ∧
      (bs[32]? = some 0 ∨ bs[32]? = some 255)) ∧
    (k%4 < 2 → bs.all (· < 2) ∧ bs.length = n ∧ t ≤ 2) then
    some (output key (if raw then ReplayVarInt.varRow k g t n r
      ((bs.take 32).map Int.ofNat) (Int.ofNat (bs[32]?.getD 0)) bs
      else VarInteger.run k g t n r (if k%4 ≥ 2 then ReplayInteger.parse bs else 0) bs))
  else none

theorem variableExact (key k g t n r : Nat) (bs : Tokens) :
    varInt true key k g t n r bs = varInt false key k g t n r bs := by
  unfold varInt
  split
  · rename_i h
    obtain ⟨_,_,_,_,s,l⟩ := h
    simp only [List.all_eq_true,decide_eq_true_eq] at s l
    simp only [↓reduceIte,Bool.false_eq_true,ReplayVarInt.variableWire k g t n r bs (fun h => (s h).2) l]
  · rfl

def two (n : Nat) (xs : Tokens) :=
  let m := xs[n]?.getD 0
  decide (n ≤ 1023 ∧ m ≤ 1023 ∧ xs.length = n+1+m) &&
    (xs.take n).all (· ≤ 1) && (xs.drop (n+1)).all (· ≤ 1)

def slots (k t tag m r : Nat) (xs : Tokens) :=
  let i := if k = 101 then 3 else if k ≥ 112 ∧ tag = 3 ∧ 3 ≤ t ∧ t ≤ 6 then t-3 else k%4
  let c := xs[r]?.getD 0
  decide (Metadata.rank m i < c ∧ c ≤ 4 ∧ xs.length = r+1+33*c) &&
    (xs.take r).all (· ≤ 1023) &&
    (xs.drop (r+1)).zipIdx.all (fun (x,j) => if j%33 = 0 then x ≤ 1024 else x ≤ 255)

def paid (raw : Bool) (key b g : Nat) (o : Out) :=
  output key (if raw then ReplaySlices.charge b g o else
    let (c,u,_) := Literal.run b g (o.1,none)
    (c,u,if c = 0 then o.2 else if c = 14 then [Int.ofNat u] else [0]))

theorem paidExact (key b g : Nat) (o : Out) : paid true key b g o = paid false key b g o := by
  simp [paid,ReplaySlices.chargeExact]

def route (raw : Bool) (key op : Nat) (args : Tokens) : Option Tokens :=
  match op,args with
  | 2000,g::n::k::xs => literal raw key g n k xs
  | 2002,k::g::l::t::r::n::xs =>
    if (k < 6 ∨ 8 ≤ k ∧ k < 20) ∧ g < 2^32 ∧ l ≤ 2 ∧ t ≤ 2 ∧ r ≤ 4 ∧ two n xs then
      let x := xs.take n
      let y := xs.drop (n+1)
      let (code,used,z) := if raw then ReplayCompare.row k l t r g x y else
        let (c,u,v) := Literal.run 26 g (Slices.step k l t r x y)
        (c,u,v.getD 0)
      some (output key (code,used,[z]))
    else none
  | 2005,k::g::len::t::top::r::n::xs =>
    if k ≤ 3 ∧ g < 2^32 ∧ len ≤ 127 ∧ t ≤ 2 ∧ top ≤ 2 ∧ r ≤ 4 ∧ two n xs then
      let imm := decide (k ≥ 2)
      let step := if raw then begins else Begins.step
      some (paid raw key (if imm then 31 else 26) g
        (step imm (k%2 == 1) len t top r (xs.take n) (xs.drop (n+1))))
    else none
  | 2006,k::g::t::a::r::n::xs =>
    if k ∈ [212,72,76,77,78,79,96,97,98] ∧ g < 2^32 ∧ t ≤ 2 ∧ a < 2^32 ∧
        r ≤ 4 ∧ n ≤ 1023 ∧ n = xs.length ∧ xs.all (· ≤ 1) then
      some (paid raw key (if k = 212 then 18 else 26) g
        (if raw then reads k t a r xs else Reads.step k t a r xs))
    else none
  | 2008,k::g::t::r::a::n::xs =>
    if (k < 24 ∨ 80 ≤ k ∧ k < 96 ∨ k = 210 ∨ k = 211) ∧ g < 2^32 ∧ t ≤ 2 ∧ a < 2^32 ∧
        r ≤ 4 ∧ n ≤ 1023 ∧ n = xs.length ∧ xs.all (· ≤ 1) ∧
        ((8 ≤ k ∧ k < 16 ∨ k ≥ 210) ∧ t = 2 → 4 ≤ a ∧ a ≤ 260) then
      some (paid raw key (if 8 ≤ k ∧ k < 16 then 34 else 26) g
        (if raw then numbers k t r a xs else Numbers.step k t r a xs))
    else none
  | 2009,k::g::tag::t::m::r::xs =>
    if 100 ≤ k ∧ k ≤ 113 ∧ g < 2^32 ∧ t < 2^32 ∧ tag ≤ 3 ∧ m < 8 ∧ r ≤ 4 ∧
        slots k t tag m r xs then
      let children := xs.take r
      let entries := xs.drop (r+1)
      let (f,vs) := if raw then inspect k tag t m children entries
        else Metadata.step k tag t m children entries
      some (paid raw key 26 g (f,vs.map Int.ofNat))
    else none
  | 2024,k::g::t::n::r::xs => varInt raw key k g t n r xs
  | _,_ => ReplayPush.route raw key op args

theorem routeExact : route true = route false := by
  funext key op args
  unfold route
  split
  · exact literalExact _ _ _ _ _
  · simp [ReplayCompare.rowOK]
  · simp [beginsExact,paidExact]
  · split
    · rename_i h
      simp [readsExact _ _ _ _ _ h.2.2.2.1,paidExact]
    · rfl
  · split
    · rename_i h
      simp [numbersExact _ _ _ _ _ h.2.2.2.1,paidExact]
    · rfl
  · split
    · rename_i h
      simp [metaExact _ _ _ _ _ _ h.2.2.2.1,paidExact]
    · rfl
  · exact variableExact _ _ _ _ _ _ _
  · rw [ReplayPush.routeExact]
end ReplayPayload
#print axioms ReplayPayload.literalExact
#print axioms ReplayPayload.variableExact
#print axioms ReplayPayload.paidExact
#print axioms ReplayPayload.routeExact
