namespace ReplayFixed
open Machine
open ReplayCells (output)
open ReplayArithmetic (validBytes rawRow input emit expected)
open ReplayOperand (accepted binary)
abbrev Tokens := List Nat

local instance (k : Nat) : Decidable (accepted k) := by unfold accepted; infer_instance
local instance (k : Nat) : Decidable (ReplayWindow.allowedW k) := by unfold ReplayWindow.allowedW; infer_instance

-- Use the numeric host's byte conversion before checking both sign bytes.
def arithmetic (raw : Bool) (key k q i g l t : Nat) (data : Tokens) : Option Tokens :=
  let bs := data.map (·%256)
  let x := bs.take 33
  let y := bs.drop 33
  if accepted k ∧ q < 2^32 ∧ i < 2^32 ∧ g < 2^32 ∧ l ≤ 3 ∧ t ≤ 3 ∧
      (l = 2 → binary k) ∧ (l = 2 ∨ t = 2 → g = 1000) ∧
      data.all (· < 2^32) ∧ data.length = 66 ∧
      (x[32]? = some 0 ∨ x[32]? = some 255) ∧ (y[32]? = some 0 ∨ y[32]? = some 255) then
    some (output key (if raw then emit (ReplayArithmetic.run k (i%256) l t g (q == 1) (input x) (input y))
      else emit (expected k (i%256) l t g (q == 1) (ReplayInteger.parse x) (ReplayInteger.parse y))))
  else none

theorem arithmeticExact (key k q i g l t : Nat) (data : Tokens) :
    arithmetic true key k q i g l t data = arithmetic false key k q i g l t data := by
  unfold arithmetic
  dsimp only
  split
  · rename_i ok
    obtain ⟨hk,_,_,_,_,_,canon,budget,_,len,sx,sy⟩ := ok
    have bounded (a : Nat) (h : a ∈ data.map (·%256)) : a ≤ 255 := by
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
      omega
    have vx : validBytes ((data.map (·%256)).take 33) :=
      ⟨by simp [len],fun a h => bounded a (List.mem_of_mem_take h),sx⟩
    have vy : validBytes ((data.map (·%256)).drop 33) :=
      ⟨by simp [len],fun a h => bounded a (List.mem_of_mem_drop h),sy⟩
    rw [rawRow k (i%256) l t g (q == 1) _ _ vx vy hk (by omega) canon budget]
    simp
  · rfl

def lengthFor (op : Nat) := match op with
  | 2001 => 72
  | 2003 => 7
  | 2004 => 9
  | 2007 => 6
  | _ => ReplayCells.lengthFor op

def route (raw : Bool) (key op : Nat) (args : Tokens) : Option Tokens :=
  match op,args with
  | 2001,k::q::i::g::l::t::data => arithmetic raw key k q i g l t data
  | 2003,[k,g,t,n,r,x,y] =>
    if k ∈ ReplaySlices.keys ∧ g < 2^32 ∧ t ≤ 2 ∧ n ≤ 1023 ∧ r ≤ 4 ∧ x < 2^32 ∧ y < 2^32 then
      some (output key (if raw then ReplaySlices.charge 26 g (ReplaySlices.capacity k t n r x y)
        else Capacity.run g (Capacity.step k t n r x y)))
    else none
  | 2004,[k,g,t,n,r,a,b,c,d] =>
    if ReplayWindow.allowedW k ∧ g < 2^32 ∧ t ≤ 2 ∧ n ≤ 1023 ∧ r ≤ 4 ∧
        a < 2^32 ∧ b < 2^32 ∧ c < 2^32 ∧ d < 2^32 then
      some (output key (if raw then ReplayWindow.metered g (ReplayWindow.rawWindow k t n r a b c d)
        else Capacity.run g (Windows.step k t n r a b c d)))
    else none
  | 2007,[k,g,t,n,r,a] =>
    if (k = 214 ∨ 24 ≤ k ∧ k ≤ 31) ∧ g < 2^32 ∧ t ≤ 2 ∧ n ≤ 1023 ∧ r ≤ 4 ∧ a < 2^32 then
      some (output key (ReplaySlices.loads raw k g t n r a))
    else none
  | _,_ => ReplayCells.route raw key op args

theorem routeExact : route true = route false := by
  funext key op args
  unfold route
  split
  · exact arithmeticExact _ _ _ _ _ _ _ _
  · rename_i k g t n r x y
    split
    · rename_i ok
      obtain ⟨hk,_,_,_,_,hx,hy⟩ := ok
      simp [ReplaySlices.chargeExact,ReplaySlices.capacityExact k t n r x y hk hx hy,Capacity.run]
    · rfl
  · rename_i k g t n r a b c d
    split
    · rename_i ok
      obtain ⟨hk,_,_,_,_,ha,hb,hc,hd⟩ := ok
      simp [ReplayWindow.windowRow g k t n r a b c d hk ha hb hc hd]
    · rfl
  · split
    · rename_i ok
      rw [ReplaySlices.loadsExact _ _ _ _ _ _ ok.2.2.2.2.2]
    · rfl
  · rw [ReplayCells.routeExact]
end ReplayFixed
#print axioms ReplayFixed.arithmeticExact
#print axioms ReplayFixed.routeExact
