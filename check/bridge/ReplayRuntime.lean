
namespace ReplayRuntime
open Machine
open VMMap (sizeEntry sizeCells sizeBits sizeRefs sizeVisits gasOperand gasBudget gasEarlyCommit gasSuffix)

open ReplayState (bill tagged)

def dataSize (op t s w d x g : Nat) :=
  let err := common_sizeEntry op t x
  let n := common_sizeCells t s d
  let visits := if err = 0 then common_sizeVisits n x else 0
  let status := if err ≠ 0 then err else if visits = n ∨ op % 2 = 0 then 0 else 8
  let result := if visits = n then
    [n,common_sizeBits t s w,common_sizeRefs t s d] ++ (if op % 2 = 0 then [1] else [])
    else [0]
  let costs := (if x = 44 then [26,26] else [26]) ++ List.replicate visits 100 ++
    [if status = 0 then 5 else 50]
  bill status (Page.charge g 0 costs) g result

theorem visitBound (n x : Nat) : DataSize.visits n x ≤ n := by
  unfold DataSize.visits
  split <;> omega

theorem sizeExact (op t s w d x g : Nat) (shape : s ≤ 8) :
    dataSize op t s w d x g = DataSize.run op t s w d x g := by
  have le := visitBound (DataSize.cells t s d) x
  simp only [dataSize,sizeEntry,sizeCells _ _ _ shape,sizeVisits,sizeBits _ _ _ d shape,
    sizeRefs _ _ _ shape,DataSize.run,DataSize.execute,bill]
  by_cases h : DataSize.entry op t x = 0
  · by_cases v : DataSize.visits (DataSize.cells t s d) x = DataSize.cells t s d
    · simp [h,v]
    · have lt := Nat.lt_of_le_of_ne le v
      by_cases p : op % 2 = 0 <;> simp [h,v,lt,p]
  · simp [h]

def stop (cost c : Nat) : GasFlow.Receipt := (14,cost,[c,cost])

def tailGas (t n b c : Nat) (stack : List Nat) : GasFlow.Receipt :=
  let k := n + common_gasSuffix t
  if k > b then stop k c else
  let committed := if t = 4 then 1 else c
  let total := k + common_gasFinish t
  if total > b then stop (if t ≥ 2 then common_gasFault k b else total) committed
  else if t ≥ 2 then (16,total,[committed,0])
  else (0,total,1::(stack ++ if t = 1 then [k] else []))

theorem tailGasExact (t n b c : Nat) (stack : List Nat) (paid : n ≤ b) :
    tailGas t n b c stack = GasFlow.suffix t n b c stack := by
  by_cases ok : n + common_gasSuffix t ≤ b
  · rw [gasSuffix _ _ _ _ _ ok]
    rcases (show t = 0 ∨ t = 1 ∨ t ≥ 2 by omega) with rfl | rfl | upper <;>
      simp [tailGas, GasFlow.finish, GasFlow.raise,
      GasFlow.outOfGas,stop,common_gasFinish,common_gasFault,common_gasSuffix] at * <;>
    grind
  · simp only [tailGas,GasFlow.suffix,GasFlow.outOfGas,stop,common_gasSuffix] at *
    grind

theorem width (p t : Nat) : common_gasPrefix p + 26 + common_gasSuffix t ≤ 96 := by
  unfold common_gasPrefix common_gasSuffix
  grind

def gas (op x p t g m : Nat) : GasFlow.Receipt :=
  let a := common_gasPrefix p
  if a > g then stop (if g < 26 then 26 else a) 0 else
  let n := a + 26
  let committed := if p = 2 then 1 else 0
  if n > g then stop n committed else
  let err := common_gasOperand p x
  if op = 1 ∧ err ≠ 0 then
    if n+50 > g then stop (n+50) committed else (err,n+50,[committed,0])
  else
    let b := common_gasBudget op x g m
    let next := common_gasEarlyCommit p op
    if n > b then stop n next
    else tailGas t n b next (if op = 2 then [n] else [])

theorem startCost (p g : Nat) :
    Page.charge g 0 (GasFlow.prelude p) =
      if common_gasPrefix p > g ∧ g < 26 then 26 else common_gasPrefix p := by
  by_cases h : p = 0 <;> by_cases q : p = 1 <;>
    simp [GasFlow.prelude,Page.charge,common_gasPrefix,h,q] <;> grind

theorem gasExact (op x p t g m : Nat) :
    gas op x p t g m = GasFlow.run op x p t g m := by
  by_cases a : common_gasPrefix p > g
  · simp [gas,a,GasFlow.run,startCost,stop,GasFlow.outOfGas]
    grind
  by_cases b : common_gasPrefix p + 26 > g
  · simp [gas,a,b,GasFlow.run,startCost,stop,GasFlow.outOfGas]
  by_cases e : op = 1 ∧ GasFlow.operand p x ≠ 0
  · simp [gas,gasOperand,a,b,e,GasFlow.run,startCost,stop,GasFlow.raise,GasFlow.outOfGas]
  rw [gasEarlyCommit _ _ _ _ _ _ (by omega) (by grind)]
  simp [gas,gasOperand,gasBudget,a,b,e,stop,GasFlow.outOfGas]
  split
  · rfl
  · apply tailGasExact
    omega

abbrev Tokens := List Nat

def lengthFor (op : Nat) :=
  if op = 2028 then 7 else if op = 2029 then 6 else ReplayEffects.lengthFor op

def sizeCheck (k t s w d x g : Nat) :=
  decide (k ≤ 3 ∧ t ≤ 4 ∧ s ≤ 8 ∧ w ≤ 1023 ∧ d ≤ 30 ∧ x ≤ 44 ∧ g ≤ 4096)

def gasCheck (k x p t g m : Nat) :=
  decide (k ≤ 3 ∧ x ≤ 304 ∧ p ≤ 3 ∧ t ≤ 4 ∧ g ≤ m ∧ m ≤ 300)

theorem sizeAdmission (k t s w d x g : Nat) :
    sizeCheck k t s w d x g =
      !(k > 3 || t > 4 || s > 8 || w > 1023 || d > 30 || x > 44 || g > 4096) := by
  apply Bool.eq_iff_iff.mpr
  simp [sizeCheck,and_assoc]

theorem gasAdmission (k x p t g m : Nat) :
    gasCheck k x p t g m =
      !(k > 3 || x > 304 || p > 3 || t > 4 || g > m || m > 300) := by
  apply Bool.eq_iff_iff.mpr
  simp [gasCheck,and_assoc]

def route (raw : Bool) (key op : Nat) (args : Tokens) : Option Tokens :=
  match op,args with
  | 2028,[k,t,s,w,d,x,g] =>
    if sizeCheck k t s w d x g then
      some (tagged key (if raw then dataSize k t s w d x g else DataSize.run k t s w d x g))
    else none
  | 2029,[k,x,p,t,g,m] =>
    if gasCheck k x p t g m then
      some (tagged key (if raw then gas k x p t g m else GasFlow.run k x p t g m))
    else none
  | _,_ => ReplayEffects.route raw key op args

theorem routeExact : route true = route false := by
  funext key op args
  unfold route
  split
  · split
    · rename_i h
      simp only [sizeCheck,decide_eq_true_eq] at h
      simp [sizeExact _ _ _ _ _ _ _ h.2.2.1]
    · rfl
  · simp [gasExact]
  · rw [ReplayEffects.routeExact]
end ReplayRuntime
#print axioms ReplayRuntime.visitBound
#print axioms ReplayRuntime.sizeExact
#print axioms ReplayRuntime.tailGasExact
#print axioms ReplayRuntime.width
#print axioms ReplayRuntime.startCost
#print axioms ReplayRuntime.gasExact
#print axioms ReplayRuntime.sizeAdmission
#print axioms ReplayRuntime.gasAdmission
#print axioms ReplayRuntime.routeExact
