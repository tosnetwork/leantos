namespace ReplayLoops
open Machine
open VMMap (loopCount loopSkip repeatRoute repeatDelta repeatVisits repeatStatus)
abbrev Tokens := List Nat
abbrev Result := Nat × Nat × List Nat
open Machine.LoopFlow

-- Once an attempted charge crosses the budget, later steps keep that charge.
def pay (g u : Nat) (xs : Tokens) := xs.foldl (common_loopStep g) u

theorem splitPay (g u : Nat) (xs ys : Tokens) :
    pay g u (xs ++ ys) = pay g (pay g u xs) ys := List.foldl_append

theorem frozen (g u : Nat) (xs : Tokens) (h : g < u) : pay g u xs = u := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change pay g (common_loopStep g u x) xs = u
    simpa only [common_loopStep,h,↓reduceIte] using ih

theorem metered (g u : Nat) (xs : Tokens) (h : u ≤ g) :
    pay g u xs = Page.charge g u xs ∧ pay g u xs = Builder.spend g u xs := by
  induction xs generalizing u with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    change pay g (common_loopStep g u x) xs = _ ∧ pay g (common_loopStep g u x) xs = _
    simp only [common_loopStep,Nat.not_lt.mpr h,↓reduceIte,Page.charge,Builder.spend,gt_iff_lt]
    split
    · exact ⟨frozen _ _ _ (by omega),frozen _ _ _ (by omega)⟩
    · exact ih _ (by omega)

def finish (g code v u : Nat) : Result :=
  if u > g then (14,u,[u]) else if code = 11 then (11,u,[0])
  else if code = 1 then (1,u,[100,v]) else (0,u,[100,v,9])

-- One visit uses the expanded inner costs. Only outer visits recurse.
def visits (g code inc : Nat) (body post : Tokens) : Nat → Nat → Nat → Result
  | 0,u,v => finish g code v (pay g u post)
  | f+1,u,v => if u > g then finish g code v (pay g u post)
    else visits g code inc body post f (pay g u body) (v+inc)

theorem visitsExact (g code inc : Nat) (body post : Tokens) (f u v : Nat) :
    visits g code inc body post f u v =
    finish g code (v+f*inc) (pay g u (cycles f body ++ post)) := by
  induction f generalizing u v with
  | zero => simp [visits,cycles]
  | succ f ih =>
    rw [visits]
    split
    · rename_i low
      rw [frozen _ _ _ low,frozen _ _ _ low]
      simp [finish,low]
    · rw [ih,show cycles (f+1) body = body ++ cycles f body by simp [cycles,List.replicate_succ],
          List.append_assoc,←splitPay,Nat.succ_mul]
      congr 1
      omega

def bodyCost (b : Bool) (k m r : Nat) :=
  [18,18,common_loopPrice (if b then 8 else 0)] ++
  (if r = 0 then cycles m [18,5]
   else (if k = 3 then [18] else []) ++ [26] ++ (if r = 3 then [50] else [])) ++
  (if r < 2 then [18,5] else [])

theorem priceWidth (b : Bool) : common_loopPrice (if b then 8 else 0) = RepeatPair.width b := by
  cases b <;> rfl

theorem setupExact (g : Nat) (a : Bool) :
    (if g < 18 then 18 else 18 + common_loopPrice (if a then 8 else 0)) =
    pay g 0 [18,RepeatPair.width a] := by
  simp [pay,common_loopStep,priceWidth]

def nested (a b k m n g : Nat) :=
  let r := if n = 0 then 0 else common_repeatRoute k m (b == 1)
  let code := common_repeatStatus r (a == 1)
  let u := if g < 18 then 18 else 18 + common_loopPrice (if a == 1 then 8 else 0)
  visits g code (common_repeatDelta k m + if r < 2 then 1 else 0)
    (bodyCost (b == 1) k m r) (if code = 0 then [18,5] else []) (common_repeatVisits r n) u 42

theorem countExact (r n : Nat) :
    RepeatPair.visits (if n = 0 then 0 else r) n = RepeatPair.visits r n := by
  by_cases h : n = 0
  · simp [h,RepeatPair.visits]
  · simp [h]

theorem nestedExact (a b k m n g : Nat) : nested a b k m n g = RepeatPair.run a b k m n g := by
  rw [nested,setupExact]
  simp only [repeatRoute,repeatVisits,countExact,repeatStatus,repeatDelta,visitsExact,
    bodyCost,priceWidth,←splitPay,RepeatPair.exactRun,RepeatPair.evaluate,
    RepeatPair.outcome,RepeatPair.path,List.append_assoc,RepeatPair.cycle]
  rw [(metered _ _ _ (Nat.zero_le _)).1]
  rfl

def ticks (xs : Tokens) : Nat → Tokens
  | 0 => []
  | n+1 => xs ++ ticks xs n

theorem ticksExact (xs : Tokens) (n : Nat) : ticks xs n = cycles n xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ticks,ih,cycles,List.replicate_succ]

theorem truncated (g n : Nat) (pre xs tail alt : Tokens) (h : 0 < xs.sum)
    (long : g / xs.sum + 1 ≤ n) :
    let f := g / xs.sum + 1
    pay g 0 (pre ++ ticks xs n ++ tail) = pay g 0 (pre ++ ticks xs f ++ alt) ∧
      g < pay g 0 (pre ++ ticks xs f ++ alt) := by
  intro f
  have high : g < 0 + (pre ++ cycles f xs).sum := by
    simp only [List.sum_append, cycleSum]
    have hh := Nat.mod_add_div g xs.sum
    have hl := Nat.mod_lt g h
    rw [Nat.mul_comm] at hh
    unfold f
    rw [Nat.succ_mul]
    omega
  rw [ticksExact,ticksExact,(metered _ _ _ (Nat.zero_le _)).1,(metered _ _ _ (Nat.zero_le _)).1]
  have cut := RepeatPair.unpaidPrefix (pre ++ cycles f xs) alt g 0 (Nat.zero_le _) high
  have rest := RepeatPair.unpaidPrefix (pre ++ cycles f xs) (cycles (n-f) xs ++ tail) g 0 (Nat.zero_le _) high
  rw [←List.append_assoc,List.append_assoc pre,←RepeatPair.repeatAppend,Nat.add_sub_of_le long] at rest
  exact ⟨rest.1.trans cut.1.symm,cut.1 ▸ cut.2⟩

theorem sentinel (g : Nat) (hg : g ≤ 4096) (pre tail : Tokens) :
    pay g 0 (pre ++ ticks [18,18,26,5] 4096 ++ tail) =
    pay g 0 (pre ++ ticks [18,18,26,5] (g/67+1) ++ []) ∧
    g < pay g 0 (pre ++ ticks [18,18,26,5] (g/67+1) ++ []) :=
  truncated g 4096 pre [18,18,26,5] tail [] (by decide) (by simp;omega)

-- A zero countdown in UNTIL or AGAIN uses a gas-bounded prefix.
def normal (g f left : Nat) :=
  if f = 0 then ticks [18,5] (min left (g/23+1))
  else if f = 2 then ticks [18,5,18,5] left ++ [18,5]
  else if left = 0 then ticks [18,18,26,5] (g/67+1)
  else ticks [18,18,26,5] (left-1) ++ [18,18,26] ++ (if f = 3 then [] else [5])

theorem normalExact (g f n : Nat) (h : f < 4) :
    normal g f (if f = 0 then common_loopCount n else n) = work g f n := by
  have hc := congrArg Prod.snd (loopCount n)
  change common_loopCount n = count n at hc
  have : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> by_cases hz : n = 0 <;>
    simp [normal,hc,work,ticksExact,hz] <;> rfl

def trace (g k m n p : Nat) : Nat × Tokens × Tokens :=
  let f := k%8/2
  let pre := (if f = 2 then [18] else []) ++ (if k%2 = 0 then [18] else []) ++ [common_loopPrice k]
  let err := if f = 0 then common_loopFault n else 0
  let left := if f = 0 then common_loopCount n else n
  let escape := m ≠ 0 ∧ ¬ common_loopSkip f left
  let start := pre ++ (if f = 2 then [18,5] else [])
  if err ≠ 0 then (err,pre ++ [50],[0])
  else if escape ∧ m = 2 then (11,start ++ [26,50],[0])
  else
    let alt := decide (escape ∨ f = 3)
    let tail := common_loopTail k alt
    let charge := if escape then start ++ [26] else pre ++ normal g f left
    let value := if escape then (if f = 0 then 42 else n) else if f = 0 then 42 + left else 0
    (if common_loopAlt k alt then 1 else 0, charge ++ (if tail then [18,5] else []),
      (if p = 1 then [100] else []) ++ [value] ++ (if tail then [9] else []))

theorem traceExact (g k m n p : Nat) (hp : p ≤ 1) : trace g k m n p = LoopFlow.plan g k m n p := by
  have hc := Prod.mk.inj (loopCount n)
  have save : (if p = 1 then [100] else []) = List.replicate p 100 := by
    rcases (show p = 0 ∨ p = 1 by omega) with rfl|rfl <;> rfl
  have hn := normalExact g (k%8/2) n (by omega)
  rw [hc.2] at hn
  simp only [trace,LoopFlow.plan,LoopFlow.setup,common_loopPrice,hc.1,hc.2,loopSkip,hn,save,common_loopTail,
    common_loopAlt]
  grind

def single (g k m n p : Nat) : Result :=
  let (status,steps,stack) := trace g k m n p
  let u := pay g 0 steps
  if u > g then (14,u,[u]) else (status,u,stack)

theorem singleExact (g k m n p : Nat) (hp : p ≤ 1) :
    single g k m n p = LoopFlow.run g k m n p := by
  simp only [single,traceExact _ _ _ _ _ hp,LoopFlow.run,(metered g 0 _ (Nat.zero_le _)).2,gt_iff_lt]

open ReplayState (tagged)
def lengthFor (op : Nat) := if op = 2021 then 5 else if op = 2048 then 6 else ReplayPage.lengthFor op

def route (raw : Bool) (key op : Nat) (args : Tokens) : Option Tokens :=
  match op,args with
  | 2021,[g,k,m,n,p] =>
    if g ≤ 4096 ∧ k < 16 ∧ m ≤ 2 ∧ p ≤ 1 ∧ n ≤ 39 ∧ (n ≤ 32 ∨ k%8 < 2) then
      some (tagged key (if raw then single g k m n p else LoopFlow.run g k m n p))
    else none
  | 2048,[a,b,k,m,n,g] =>
    if a < 2 ∧ b < 2 ∧ k < 4 ∧ m ≤ 10 ∧ n ≤ 2147483647 ∧ g ≤ 4096 then
      some (tagged key (if raw then nested a b k m n g else RepeatPair.run a b k m n g))
    else none
  | _,_ => ReplayPage.route raw key op args

theorem routeExact : route true = route false := by
  funext key op args
  unfold route
  split
  · rename_i g k m n p
    split
    · rename_i h
      simp [singleExact _ _ _ _ _ h.2.2.2.1]
    · rfl
  · simp [nestedExact]
  · rw [ReplayPage.routeExact]
end ReplayLoops
#print axioms ReplayLoops.splitPay
#print axioms ReplayLoops.frozen
#print axioms ReplayLoops.metered
#print axioms ReplayLoops.visitsExact
#print axioms ReplayLoops.priceWidth
#print axioms ReplayLoops.setupExact
#print axioms ReplayLoops.countExact
#print axioms ReplayLoops.nestedExact
#print axioms ReplayLoops.ticksExact
#print axioms ReplayLoops.truncated
#print axioms ReplayLoops.sentinel
#print axioms ReplayLoops.normalExact
#print axioms ReplayLoops.traceExact
#print axioms ReplayLoops.singleExact
#print axioms ReplayLoops.routeExact
