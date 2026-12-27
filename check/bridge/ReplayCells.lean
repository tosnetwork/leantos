namespace ReplayCells
open Machine
abbrev Tokens := List Nat
abbrev Row := Nat × Nat × List Int

-- The stream carries natural tokens. The stacks in ReplayFixed and commands 2010–2013
-- use signed tags. Keys, exit codes and charges retain their original values.
def encode : Int → Nat
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

def decode (n : Nat) := if n%2 = 0 then Int.ofNat (n/2) else Int.negSucc (n/2)

theorem roundTrip (x : Int) : decode (encode x) = x := by
  cases x <;> simp [encode,decode] <;> omega

def output (key : Nat) (r : Row) := key :: r.1 :: r.2.1 :: r.2.2.map encode

theorem stack (key : Nat) (r : Row) : ((output key r).drop 3).map decode = r.2.2 := by
  simp [output,List.map_map,Function.comp_def,roundTrip]

def kinds : Tokens := [208,209,213,57,58,59]

-- Charge a cold access even if strict opening subsequently fails.
def inspect (k t n r : Nat) (e : Bool) : Bool × Nat × List Int :=
  let slice := k = 209 ∨ k = 213
  let f := if t = 0 then 2 else if t ≠ (if slice then 2 else 3) then 7
    else if k = 209 then common_endFault n r else if k = 213 ∧ r = 0 then 9 else 0
  let load := decide (f = 0 ∧ k ≠ 209)
  let err := if load ∧ e ∧ (k = 208 ∨ k = 58) then 9 else f
  let vals : List Int :=
    if err ≠ 0 then [] else
    if k = 208 ∨ k = 57 ∨ k = 213 then
      [2,Int.ofNat n,Int.ofNat r,if k = 213 then 1 else 0] ++
        (if k = 57 then [if e then -1 else 0] else if k = 213 then [3] else [])
    else if k = 58 then [1] else if k = 59 then
      (if common_quietItems (!e) = 2 then [1,-1] else [0]) else []
  (load,err,vals)

theorem inspectExact (k t n r : Nat) (e : Bool) (hk : k ∈ kinds) :
    inspect k t n r e = OpenCell.step k t n r e := by
  simp [kinds] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [inspect,OpenCell.step,common_endFault,common_quietItems] <;> grind

def opened (base g : Nat) (s : Bool × Nat × List Int) : Row :=
  let c := common_coldCost base g s.1
  let u := common_spend c g s.2.1
  let code := common_code c g s.2.1
  (code,u,if code = 0 then s.2.2 else if code = 14 then [Int.ofNat u] else [0])

theorem openedExact (base g : Nat) (s : Bool × Nat × List Int) :
    opened base g s = OpenCell.run base g s := by
  simp only [opened,OpenCell.run,common_coldCost,common_spend,common_code,Literal.run]
  grind

def lengthFor (op : Nat) := match op with
  | 2010 => 6
  | 2011 | 2012 => 7
  | 2013 => 39
  | 2014 => 10
  | _ => ReplayLoops.lengthFor op

-- The host subtracts three from both nonzero counts, including an
-- unselected count, only after setup and all operand checks succeed.
def countsSafe (k g t x y : Nat) : Bool :=
  let fixed := k == 56 || k == 60
  if k < 56 ∨ k ≥ 64 ∨ t ≠ 2 ∨ g < 18 * ReplayBuilder.setup k t then true
  else if fixed then x == 260 || ((x == 0 || x >= 3) && (y == 0 || y >= 3))
  else if k &&& 2 ≠ 0 ∧ ReplayBuilder.applyArg y 7 ≠ 0 then true
  else if k &&& 1 ≠ 0 ∧ ReplayBuilder.applyArg x 1023 ≠ 0 then true
  else (x == 0 || x >= 3) && (y == 0 || y >= 3)

def route (raw : Bool) (key op : Nat) (args : Tokens) : Option Tokens :=
  match op,args with
  | 2010,[k,g,t,n,r,z] =>
    if k ∈ kinds ∧ g < 2^32 ∧ t ≤ 3 ∧ n ≤ 1023 ∧ r ≤ 4 ∧ z < 2^32 then
      let b := if k < 208 then 26 else 18
      some (output key (if raw then opened b g (inspect k t n r (z != 0))
        else OpenCell.run b g (OpenCell.step k t n r (z != 0))))
    else none
  | 2011,[k,g,t,n,r,x,y] =>
    if k ∈ ReplayBuilder.ops ∧ g < 2^32 ∧ t ≤ 5 ∧ n ≤ 1023 ∧ r ≤ 4 ∧ x ≤ 1027 ∧ y ≤ 11 ∧
        countsSafe k g t x y then
      some (output key (if raw then ReplayBuilder.pay g k t (ReplayBuilder.rawB k t n r x y)
        else Builder.run k t g (Builder.step k t n r x y)))
    else none
  | 2012,[k,g,t,n,r,x,y] =>
    if (16 ≤ k ∧ k ≤ 31 ∨ k = 204 ∨ k = 205) ∧ g < 2^32 ∧
        t ≤ 6 ∧ n ≤ 1023 ∧ r ≤ 4 ∧ x ≤ 1023 ∧ y ≤ 4 then
      some (output key (if raw then ReplayStore.storeRow k g t n r x y
        else Store.run k g t n r x y))
    else none
  | 2013,k::g::t::n::r::w::bs =>
    if (k < 16 ∨ 40 ≤ k ∧ k ≤ 43 ∨ k = 202 ∨ k = 203) ∧ g < 2^32 ∧
        t ≤ 6 ∧ n ≤ 1023 ∧ r ≤ 4 ∧ w ≤ 262 ∧ bs.length = 33 ∧
        bs.all (· ≤ 255) ∧ (bs[32]? = some 0 ∨ bs[32]? = some 255) then
      some (output key (if raw then ReplayInteger.integer k g t n w
        ((bs.take 32).map Int.ofNat) (Int.ofNat (bs[32]?.getD 0))
        else IntegerStore.run k g t n w (ReplayInteger.parse bs)))
    else none
  | 2014,[k,g,t,n,r,x,y,z,a,b] =>
    if ReplayBitStore.storeGuard k g t n r x y z a b then
      let word := a + b*2^32
      some (ReplayState.tagged key (if raw then ReplayBitStore.store k g t n r x y z word
        else ReplayBitStore.asNat (BitStore.run k g t n r x y z word)))
    else none
  | _,_ => ReplayLoops.route raw key op args

#guard route true 1 2011 [60,1000,2,1,0,1,0] == none
#guard route false 1 2011 [56,36,2,1,0,0,2] == none
#guard route true 1 2011 [57,54,2,1,0,3,1] == none
#guard route false 1 2011 [58,54,2,1,0,2,3] == none
#guard (route true 1 2011 [60,35,2,1,0,1,0]).isSome
#guard (route false 1 2011 [57,54,2,1,0,1,1]).isSome
#guard (route true 1 2011 [56,36,2,1,0,260,2]).isSome

theorem routeExact : route true = route false := by
  funext key op args
  unfold route
  split
  · split
    · rename_i h
      simp [openedExact,inspectExact _ _ _ _ _ h.1]
    · rfl
  · rename_i k g t n r x y
    split
    · rename_i h
      have hx := h.2.2.2.2.2
      simp [ReplayBuilder.builderRow k t n r x y g h.1 (by omega) (by omega)]
    · rfl
  · split
    · rename_i h
      simp [ReplayStore.storeOK _ _ _ _ _ _ _ h.2.2.2.1]
    · rfl
  · rename_i k g t n r w bs
    split
    · rename_i h
      obtain ⟨_,_,ht,_,_,hw,len,ok,sign⟩ := h
      simp only [List.all_eq_true,decide_eq_true_eq] at ok
      rw [ReplayInteger.integerWire k g t n w bs len ok sign hw ht]
      simp
    · rfl
  · simp [ReplayBitStore.storeExact]
  · rw [ReplayLoops.routeExact]
end ReplayCells
#print axioms ReplayCells.roundTrip
#print axioms ReplayCells.stack
#print axioms ReplayCells.inspectExact
#print axioms ReplayCells.openedExact
#print axioms ReplayCells.routeExact
