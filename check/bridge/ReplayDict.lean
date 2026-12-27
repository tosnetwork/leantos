
namespace ReplayDict
open Machine
open VMMap (readMode readAllowed readChoose readMask readRoute updateHit updateApply updateMask updateNodes updateOld updateFlag updateBuilder updateError trieEdit trieCells trieBase trieFault trieRoute)

open ReplayState (bill tagged)
def picked (k i n x : Nat) :=
  let m := common_readMode k i
  let a := common_readRank m 42
  let b := common_readRank m 170
  let hint := common_readRank m x
  common_readChoose (0 < n && common_readAllowed k i hint a)
    (n == 2 && common_readAllowed k i hint b) (common_readOrder k i == decide (a < b))

theorem rankPair (m : Nat) :
    decide (common_readRank m 42 < common_readRank m 170) = !(m == 1) := by
  by_cases h : m = 1 <;> simp [common_readRank,h]

theorem pickExact (k i n x : Nat) (hn : n ≤ 2) (hx : x < 256) :
    picked k i n x = DictRead.pick k i n x := by
  have a := readAllowed k i x 1 hx
  have b := readAllowed k i x 2 hx
  simp only [DictRead.key,↓reduceIte,show ¬(2:Nat) = 1 by decide] at a b
  have f : decide (0 < n) = DictRead.present n 1 := by simp [DictRead.present];omega
  have s : (n == 2) = DictRead.present n 2 := by
    apply Bool.eq_iff_iff.mpr
    simp [DictRead.present];omega
  have same (x y : Bool) : (x == !y) = (x != y) := by cases x <;> cases y <;> decide
  simp only [picked,a,b,rankPair,f,s,same]
  exact readChoose k i n x

def layout (k i n v : Nat) :=
  let item := if k = 3 then (if v = 0 then 3 else 2)
    else if v = 0 ∨ k = 1 ∨ k ≥ 9 then 0 else if k ≠ 4 ∧ i%2 = 1 then 2 else 1
  let tag := if v ≠ 0 ∧ 4 ≤ k ∧ k ≤ 8 then common_readMode k i + 1 else 0
  let flag := if k = 3 ∨ k ≥ 9 then 0 else if v = 0 then 1 else 2
  [v, common_readMask n v (DictRead.removes k).toNat,item,tag,flag,common_readRoute k i v]

theorem layoutExact (k i n v : Nat) (hn : n ≤ 2) : layout k i n v = DictRead.layout k i n v := by
  simp only [layout,readMask _ _ _ hn,readMode,readRoute,DictRead.layout]
  grind

def reads (k i n x v : Nat) :=
  let near := if k = 4 then [common_readNeighbor n x (DictRead.key v)] else []
  let again := if k = 7 ∨ k = 8 then List.replicate n 25 else []
  let rebuild := if DictRead.removes k ∧ n = 2 then [100,500] else []
  let slice := if 4 ≤ k ∧ k ≤ 8 ∧ common_readMode k i = 0 then [500] else []
  List.replicate n 100 ++ if v = 0 then [] else near ++ again ++ rebuild ++ slice

theorem freeStep (p tail : List Nat) (g u : Nat) (ok : u ≤ g) :
    Page.charge g u (p ++ 0::tail) = Page.charge g u (p ++ tail) := by
  induction p generalizing u with
  | nil => simp [Page.charge,Nat.not_lt.mpr ok]
  | cons a p ih =>
    simp only [List.cons_append,Page.charge]
    split
    · rfl
    · exact ih _ (by omega)

theorem pathExact (k i n x v g : Nat) (tail : List Nat) :
    Page.charge g 0 (26 :: (reads k i n x v ++ tail)) =
    Page.charge g 0 (26 :: (DictRead.reads k i n x v ++ tail)) := by
  simp only [reads,readMode,DictRead.reads]
  by_cases h : k = 4 ∧ x = DictRead.key v
  · by_cases z : v = 0
    · simp [z]
    simp only [h.1,h.2,common_readNeighbor,↓reduceIte,ne_eq,not_true_eq_false,and_false,
      z,List.append_assoc,List.cons_append,List.nil_append]
    exact freeStep (26::List.replicate n 100) _ _ 0 (Nat.zero_le _)
  have near : (if k = 4 then [common_readNeighbor n x (DictRead.key v)] else []) =
      (if k = 4 ∧ x ≠ DictRead.key v then [if n = 2 ∧ x / 128 ≠ DictRead.key v / 128 then 100 else 25] else []) := by
    unfold common_readNeighbor
    grind
  rw [near]

def continuation (route : Nat) :=
  (if route ≠ 0 then [18] else []) ++ (if route = 2 then [5,18] else []) ++ [5]

theorem continuationExact (k i v : Nat) : continuation (common_readRoute k i v) =
    DictRead.continuation k i v := by
  simp only [continuation,common_readRoute,DictRead.continuation]
  grind

def read (k i n x t g : Nat) :=
  let e := if t = 0 then 0 else if t = 1 then 2 else if t = 4 then 5 else 7
  let v := picked k i n x
  let charges := if e ≠ 0 then [50] else reads k i n x v ++ continuation (common_readRoute k i v)
  bill e (Page.charge g 0 (26::charges)) g (layout k i n v)

theorem chargesEq (e k i n x v g : Nat) (tail : List Nat) :
    Page.charge g 0 (26::(if e ≠ 0 then [50] else reads k i n x v ++ tail)) =
    Page.charge g 0 (26::(if e ≠ 0 then [50] else DictRead.reads k i n x v ++ tail)) := by
  split
  · rfl
  exact pathExact _ _ _ _ _ _ _

theorem readExact (k i n x t g : Nat) (hn : n ≤ 2) (hx : x < 256) :
    read k i n x t g = DictRead.run k i n x t g := by
  simp only [read,pickExact _ _ _ _ hn hx,layoutExact _ _ _ _ hn,continuationExact,bill,DictRead.run]
  simp only [chargesEq]

def write (k i n x t g : Nat) :=
  let hit := common_updateHit n x
  let del := t == 5
  let put := !del && common_updateApply (k%6) hit
  let err := common_updateError t
  let setup := if common_updateBuilder k t then [18,18,18] else []
  let fees := if err = 0 then List.replicate n 100 ++ (if del ∧ n = 2 then [100] else []) ++
    List.replicate (common_updateNodes n hit put del) 500 ++ [5] else [50]
  bill err (Page.charge g 0 (setup ++ 26::fees)) g [common_updateMask n x put del,put.toNat,
    common_updateOld k i hit,common_updateFlag (k%6) hit]

theorem writeExact (k i n x t g : Nat) : write k i n x t g = DictWrite.run k i n x t g := by
  simp only [write,updateHit,updateApply,updateNodes,updateError,updateBuilder,updateMask,updateOld,
    updateFlag,bill,DictWrite.run,DictWrite.charges,DictWrite.layout]
  rfl

def lookup (n x : Nat) :=
  common_trieMatch n ([3,3,6,6,2,3,3][x]?.getD 0) ([2,6,2,6,1,3,7][x]?.getD 0)

theorem table : ∀ n : Fin 3, ∀ x : Fin 7, lookup n x = DictPrefix.lookup n (DictPrefix.bits x) := by decide

def modify (k n x : Nat) :=
  let change := common_trieEdit k n x
  (if k = 3 ∧ n = 2 ∧ change then [100] else []) ++
    List.replicate (common_trieCells k n x change) 500

theorem changes (k n x : Nat) (hn : n ≤ 2) : modify k n x = DictPrefix.modify k n x := by
  simp only [modify,trieCells k n x hn]
  simp only [trieEdit,DictPrefix.modify]
  cases DictPrefix.change k n x <;> simp
  by_cases h : k = 3
  · by_cases b : n = 2 <;> simp [h,b]
  simp [h]
  by_cases a : n = 0 <;> by_cases b : n = 2 <;> by_cases c : x = 0 <;> simp [a,b,c]

def costs (k n x t e v : Nat) :=
  let route := common_trieRoute k v
  if t = 0 ∧ k ≠ 8 then List.replicate n 100 ++
    (if k < 4 then modify k n x
    else if k ≥ 10 then (if common_trieCut n x (k == 11) then [500] else [])
    else if e = 0 ∧ route ≥ 2 then (if route = 4 then [18,5,18] else [18]) else [])
  else []

theorem prefixCosts (k n x t e : Nat) (hn : n ≤ 2) (ok : e = DictPrefix.error k t (DictPrefix.lookup n (DictPrefix.bits x))) :
    costs k n x t e (DictPrefix.lookup n (DictPrefix.bits x)) = DictPrefix.cost k n x t e := by
  unfold DictPrefix.error at ok
  simp only [costs,changes k n x hn,trieRoute,DictPrefix.route,common_trieCut,DictPrefix.cost]
  grind

def prefixValues (k n x v : Nat) :=
  if k < 4 then
    let change := common_trieEdit k n x
    let put := change && k ≠ 3
    [common_updateMask n (if x = 0 then 42 else 170) put (change && !put),put.toNat,change.toNat]
  else if k = 8 then [1,8,0]
  else if k ≥ 10 then [(decide (x < n)).toNat,x,(k == 11).toNat]
  else [v,common_trieUsed v,common_trieRoute k v]

theorem valuesExact (k n x : Nat) :
    prefixValues k n x (DictPrefix.lookup n (DictPrefix.bits x)) = DictPrefix.layout k n x := by
  simp only [prefixValues,trieEdit,updateMask,common_trieUsed,trieRoute,DictPrefix.layout,DictPrefix.update]

def prefixRun (k n x t g : Nat) :=
  let hit := lookup n x
  let e := common_trieFault k t hit
  let fees := common_trieBase k :: (costs k n x t e hit ++ [if e ≠ 0 then 50 else 5])
  bill e (Page.charge g 0 fees) g (prefixValues k n x hit)

theorem prefixExact (k n x t g : Nat) (hn : n ≤ 2) (hx : x ≤ 6) :
    prefixRun k n x t g = DictPrefix.run k n x t g := by
  have tab : lookup n x = DictPrefix.lookup n (DictPrefix.bits x) := table ⟨n,by omega⟩ ⟨x,by omega⟩
  simp only [prefixRun,tab,trieFault,trieBase,prefixCosts _ _ _ _ _ hn rfl,valuesExact,bill,DictPrefix.run]
  simp [ite_not]

abbrev Tokens := List Nat

def lengthFor (op : Nat) := if 2036 ≤ op ∧ op ≤ 2038 then 6 else ReplayState.lengthFor op

def width (k : Nat) := if k = 1 ∨ k = 3 then 3 else if k = 4 then 12 else if k ≥ 9 then 4 else 6

def readCheck (k i n x t g : Nat) :=
  decide (k ≤ 10 ∧ n ≤ 2 ∧ x ≤ 255 ∧ t ≤ 4 ∧ g ≤ 1400 ∧ i < width k)

def writeCheck (k i n x t g : Nat) :=
  decide (k ≤ 12 ∧ n ≤ 2 ∧ (x = 42 ∨ x = 170) ∧ (t ≤ 4 ∨ t = 5 ∧ k = 12) ∧
    g ≤ 2400 ∧ i < (if k < 6 then 6 else 3))

def trieCheck (k i n x t g : Nat) :=
  decide (k ≤ 11 ∧ n ≤ 2 ∧ x ≤ 6 ∧ t ≤ 5 ∧ g ≤ 2400 ∧
    (if k ≥ 10 then i < 3 ∧ x < 2 else i = 0) ∧
    (k < 4 → x < 2 ∨ (0 < n ∧ (x = 2 ∨ x = 4))) ∧
    (if k = 8 then n = 1 ∧ x = 0 ∧ (t = 0 ∨ t ≥ 4)
     else if k = 9 then 0 < n ∧ t ≠ 3 else t ≤ 3))

def route (raw : Bool) (key op : Nat) (args : Tokens) : Option Tokens :=
  match op,args with
  | 2036,[k,i,n,x,t,g] =>
    if readCheck k i n x t g then
      some (tagged key (if raw then read k i n x t g else DictRead.run k i n x t g))
    else none
  | 2037,[k,i,n,x,t,g] =>
    if writeCheck k i n x t g then
      some (tagged key (if raw then write k i n x t g else DictWrite.run k i n x t g))
    else none
  | 2038,[k,i,n,x,t,g] =>
    if trieCheck k i n x t g then
      some (tagged key (if raw then prefixRun k n x t g else DictPrefix.run k n x t g))
    else none
  | _,_ => ReplayState.route raw key op args

theorem routeExact : route true = route false := by
  funext key op args
  unfold route
  split
  · split
    · rename_i h
      simp only [readCheck,decide_eq_true_eq] at h
      simp [readExact _ _ _ _ _ _ h.2.1 (Nat.lt_succ_of_le h.2.2.1)]
    · rfl
  · simp [writeExact]
  · split
    · rename_i h
      simp only [trieCheck,decide_eq_true_eq] at h
      simp [prefixExact _ _ _ _ _ h.2.1 h.2.2.1]
    · rfl
  · rw [ReplayState.routeExact]
end ReplayDict
#print axioms ReplayDict.rankPair
#print axioms ReplayDict.pickExact
#print axioms ReplayDict.layoutExact
#print axioms ReplayDict.freeStep
#print axioms ReplayDict.pathExact
#print axioms ReplayDict.continuationExact
#print axioms ReplayDict.chargesEq
#print axioms ReplayDict.readExact
#print axioms ReplayDict.writeExact
#print axioms ReplayDict.table
#print axioms ReplayDict.changes
#print axioms ReplayDict.prefixCosts
#print axioms ReplayDict.valuesExact
#print axioms ReplayDict.prefixExact
#print axioms ReplayDict.routeExact
