
namespace ReplayBinding
open Machine
open VMMap (catchInputs catchCount catchSetup catchEntry catchSaved catchReason closureLiteral closurePair closureBind closureNeed closureSpill)

open ReplayState (tagged)

abbrev Trace := Nat × List Nat × List Nat

def runTrace (g : Nat) (r : Trace) :=
  let cost := Page.charge g 0 r.2.1
  if cost > g then (14,cost,[cost]) else (r.1,cost,r.2.2)

def markers (first last : Nat) := ((List.range last).drop first).map (100 + ·)

theorem markersEq (first last : Nat) :
    markers first last = (CatchFlow.stack last).drop first := by
  simp [markers,CatchFlow.stack]

theorem prefixEq (p n : Nat) (h : p ≤ n) :
    markers 0 p = (CatchFlow.stack n).take p := by
  simp [markers,CatchFlow.stack,← List.map_take,List.take_range,Nat.min_eq_left h]

def returned (k n m : Nat) :=
  let why := common_catchReason k m
  if why = 0 then markers (common_catchSaved k n) n ++ [7]
  else if m = 2 then [] else [0,why,8]

def catchSteps (k n m : Nat) : Trace :=
  let setup := List.replicate (common_catchSetup m) 18 ++ [26]
  let err := common_catchEntry k n m
  if err ≠ 0 then (err,setup ++ [50],[0]) else
  let why := common_catchReason k m
  let status := common_catchExit k m
  let body := if why = 11 then [26] else [18,5]
  let hand := if why = 0 then [] else if m = 2 then [50,26] else [50,18,5]
  let paid := setup ++ body ++ hand
  if status = 0 then
    let xs := returned k n m
    let keep := common_catchCount k xs.length
    (0,paid ++ [18,5],markers 0 (common_catchSaved k n) ++ xs.drop (xs.length-keep) ++ [9])
  else (status,paid ++ (if status = 13 then [26] else []) ++ [50],[0])

theorem catchSafety (k n m : Nat) (hk : k ≤ 256) (hn : n ≤ 17)
    (ok : common_catchEntry k n m = 0) (out : common_catchExit k m = 0) :
    common_catchInputs k ≤ n ∧ common_catchSaved k n ≤ n ∧ (returned k n m).length ≤ 18 ∧
    common_catchCount k (returned k n m).length ≤ (returned k n m).length := by
  rw [catchEntry _ _ _ hk] at ok
  have small : m < 5 := by unfold CatchFlow.entry at ok; grind
  have valid := (CatchFlow.valid k n m small).mp ok
  have body : m ≠ 2 := by unfold common_catchExit at out; grind
  have reason := catchReason k n m hk ok body
  simp only [common_catchExit,reason,catchCount _ _ hk] at out
  simp only [catchInputs k hk,catchSaved k n hk,valid,CatchFlow.savedBound,true_and,
    returned,reason,markersEq,catchCount _ _ hk]
  simp [CatchFlow.stack] at out ⊢
  grind

theorem catchStepsExact (k n m : Nat) (hk : k ≤ 256) :
    catchSteps k n m = CatchFlow.execute k n m := by
  by_cases ok : CatchFlow.entry k n m = 0
  · have small : m < 5 := by unfold CatchFlow.entry at ok; grind
    by_cases nested : m = 2
    · subst m
      simp [catchSteps,catchSetup,catchEntry _ _ _ hk,ok,common_catchReason,common_catchExit,
        CatchFlow.execute,CatchFlow.protectedBody]
    have reason := catchReason k n m hk ok nested
    simp only [catchSteps,catchSetup,catchEntry _ _ _ hk,ok,returned,catchSaved k n hk,
      prefixEq _ _ (CatchFlow.savedBound _ _),markersEq,common_catchExit,reason,catchCount _ _ hk,
      CatchFlow.execute,CatchFlow.protectedBody,CatchFlow.handler,CatchFlow.tailValues]
    by_cases why : m = 1 ∨ m = 4 <;>
      by_cases ar : CatchFlow.arity k 3 > 3 <;>
      by_cases too : CatchFlow.arity k (((CatchFlow.stack n).drop (CatchFlow.saved k n) ++ [7]).length) >
          (((CatchFlow.stack n).drop (CatchFlow.saved k n) ++ [7]).length) <;>
      by_cases high : m < 3 <;>
      simp [why,ar,high,nested] <;> grind
  · simp [catchSteps,catchSetup,catchEntry _ _ _ hk,ok,CatchFlow.execute]

theorem catchExact (k n m g : Nat) (hk : k ≤ 256) :
    runTrace g (catchSteps k n m) = CatchFlow.run k n m g := by
  rw [catchStepsExact k n m hk]
  unfold CatchFlow.run
  generalize CatchFlow.execute k n m = tr
  obtain ⟨e,c,out⟩ := tr
  simp only [runTrace]
  split <;> split <;> first | rfl | omega

def filtered (xs : List Nat) := xs.filter (· != 0)

theorem chargeFilter (g n : Nat) (xs : List Nat) (h : n ≤ g) :
    Page.charge g n (filtered xs) = Page.charge g n xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    by_cases zero : x = 0
    · subst x
      simp [filtered,Page.charge,Nat.not_lt.mpr h] at ih ⊢
      exact ih n h
    · have eq : filtered (x::xs) = x :: filtered xs := by simp [filtered,zero]
      simp only [eq,Page.charge]
      split
      · rfl
      · exact ih _ (by omega)

theorem lit (p : Nat) :
    filtered [common_closureLiteral p] = filtered (ClosureFlow.literal p) := by
  rw [closureLiteral]
  unfold ClosureFlow.literal
  split
  · rfl
  split <;> rfl

def extraArgs (k p r : Nat) :=
  let left := if k = 2 ∨ k = 3 ∨ k = 6 then [common_closureLiteral p] else []
  let right := if k = 3 ∨ k = 4 ∨ k = 6 then [common_closureLiteral r] else []
  left ++ right

def specArgs (k p r : Nat) :=
  match k with
  | 2 => ClosureFlow.literal p
  | 3 | 6 => ClosureFlow.literal p ++ ClosureFlow.literal r
  | 4 => ClosureFlow.literal r
  | _ => []

def before (k p r m n : Nat) :=
  let code := if (k = 1 ∨ k = 2) ∨ m = 1 then []
    else if k ≥ 5 then [22] else if m = 2 then [18,26] else [18]
  List.replicate (n-255) 34 ++ code ++ extraArgs k p r ++ [26]

theorem parts (xs ys : List Nat) :
    filtered (xs ++ ys) = filtered xs ++ filtered ys := List.filter_append _ _

theorem argsEq (k p r : Nat) (hk : k ≤ 7) :
    filtered (extraArgs k p r) = filtered (specArgs k p r) := by
  have cases8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  unfold extraArgs
  simp only [parts]
  rcases cases8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [specArgs,lit,parts,show filtered [] = [] by rfl]

theorem beforeEq (k p r m n : Nat) (hk : k ≤ 7) :
    filtered (before k p r m n) = filtered (ClosureFlow.setup k p r m n) := by
  unfold before ClosureFlow.setup
  have eq : (ClosureFlow.returning k || m == 1) = true ↔ (k = 1 ∨ k = 2) ∨ m = 1 := by simp [ClosureFlow.returning]
  simp only [eq,parts]
  exact congrArg (fun ys => (filtered (List.replicate (n-255) 34) ++
    filtered (if (k = 1 ∨ k = 2) ∨ m = 1 then [] else if k ≥ 5 then [22] else if m = 2 then [18,26] else [18])) ++ ys ++ filtered [26]) (argsEq k p r hk)

def check (k p r m n : Nat) :=
  if p = 259 ∨ (k = 4 ∧ m = 1 ∧ n = 0) then 2
  else if common_closurePair p r = 0 then common_closureBind p m n else common_closurePair p r

theorem checkEq (k p r m n : Nat) : check k p r m n = ClosureFlow.entry k p r m n := by
  unfold check
  split
  · rename_i h
    simp [ClosureFlow.entry,h]
  · rename_i h
    split
    · exact closureBind k p r m n (by grind) (by grind) (by assumption)
    · exact closurePair k p r m n (by grind) (by grind) (by assumption)

theorem closureSafety (k p r m n : Nat) (hn : n ≤ 257) (ok : check k p r m n = 0) :
    p ≤ n ∧ (m = 2 → p ≤ 1) ∧
    (common_closureNeed p r m n ≤ n-p → common_closureNeed p r m n < 65536) := by
  rw [checkEq] at ok
  have bound := ClosureFlow.copyBound _ _ _ _ _ ok
  unfold ClosureFlow.entry at ok
  grind

def jumpStack (p extra n : Nat) :=
  markers (n-p) n ++ markers (n-p-extra) (n-p)

theorem jumpEq (p extra n : Nat) :
    jumpStack p extra n = ClosureFlow.bound (CatchFlow.stack n) p extra := by
  have h := prefixEq (n-p) n (by omega)
  simp only [jumpStack,ClosureFlow.bound]
  have size : (CatchFlow.stack n).length = n := by simp [CatchFlow.stack]
  rw [size,← h]
  simp [markersEq,CatchFlow.stack]

def closureSteps (k p r m n : Nat) : Trace :=
  let prep := before k p r m n
  let err := check k p r m n
  if err ≠ 0 then (err,prep ++ [50],[0])
  else if k = 1 ∨ k = 2 then
    (0,prep ++ [common_closureSpill (n-p),18,5,common_closureReturn p n],markers 0 n ++ [p])
  else
    let part := prep ++ [common_closureSpill p,18]
    let need := common_closureNeed p r m n
    if need > n-p then (2,part ++ [50],[0])
    else (0,part ++ [common_closureJump p need n,18,5],jumpStack p need n ++ [7])

def normalize (r : Trace) : Trace := (r.1,filtered r.2.1,r.2.2)

theorem normalized (g : Nat) (r : Trace) : runTrace g (normalize r) = runTrace g r := by
  simp [runTrace,normalize,chargeFilter]

theorem costReturn (n p : Nat) :
    filtered [common_closureSpill (n-p),18,5,common_closureReturn p n] =
    filtered (if n = p then [18,5] else [ClosureFlow.spill (n-p),18,5,ClosureFlow.spill (n+1)]) := by
  by_cases same : n = p
  · subst p
    simp [Nat.sub_self,common_closureReturn,common_closureSpill,filtered]
  · simp [common_closureReturn,same,closureSpill]

theorem costJump (p c n : Nat) :
    common_closureJump p c n = if p = 0 ∧ c = n then 0 else ClosureFlow.spill (p+c) := by
  simp [common_closureJump,closureSpill]
  grind

theorem closureExact (k p r m n g : Nat) (hk : k ≤ 7) :
    runTrace g (closureSteps k p r m n) = ClosureFlow.run k p r m n g := by
  change runTrace g _ = runTrace g (ClosureFlow.execute k p r m n)
  rw [← normalized,← normalized g (ClosureFlow.execute k p r m n)]
  congr 1
  by_cases ok : ClosureFlow.entry k p r m n = 0
  · by_cases ret : k = 1 ∨ k = 2
    · simp only [closureSteps,ClosureFlow.execute,checkEq,ok,ret,ClosureFlow.returning,
        normalize,ne_eq,not_true_eq_false,↓reduceIte,parts,beforeEq _ _ _ _ _ hk,costReturn,
        markersEq,List.drop_zero]
      simp [ret,parts]
    · have jump : ClosureFlow.returning k = false := by simp [ClosureFlow.returning];grind
      by_cases fits : ClosureFlow.need p r m n > n-p <;>
        simp only [closureSteps,ClosureFlow.execute,checkEq,ok,ret,jump,closureNeed,normalize,
          ne_eq,not_true_eq_false,↓reduceIte,parts,beforeEq _ _ _ _ _ hk,closureSpill,
          Bool.false_eq_true,fits,costJump,jumpEq]
  · simp [closureSteps,ClosureFlow.execute,checkEq,ok,normalize,parts,beforeEq _ _ _ _ _ hk]

abbrev Tokens := List Nat
def lengthFor (op : Nat) :=
  if op = 2026 then 4 else if op = 2027 then 6 else ReplayRuntime.lengthFor op

def catchCheck (k n m g : Nat) :=
  decide (k ≤ 256 ∧ n ≤ 17 ∧ m ≤ 8 ∧ g ≤ 1000)

def closureCheck (k p r m n g : Nat) :=
  decide (k ≤ 7 ∧ p ≤ 260 ∧ r ≤ 260 ∧ m ≤ 2 ∧ n ≤ 257 ∧ g ≤ 2000)

theorem catchAdmission (k n m g : Nat) :
    catchCheck k n m g = !(k > 256 || n > 17 || m > 8 || g > 1000) := by
  apply Bool.eq_iff_iff.mpr
  simp [catchCheck,and_assoc]

theorem closureAdmission (k p r m n g : Nat) :
    closureCheck k p r m n g =
      !(k > 7 || p > 260 || r > 260 || m > 2 || n > 257 || g > 2000) := by
  apply Bool.eq_iff_iff.mpr
  simp [closureCheck,and_assoc]

def route (raw : Bool) (key op : Nat) (args : Tokens) : Option Tokens :=
  match op,args with
  | 2026,[k,n,m,g] =>
    if catchCheck k n m g then
      some (tagged key (if raw then runTrace g (catchSteps k n m) else CatchFlow.run k n m g))
    else none
  | 2027,[k,p,r,m,n,g] =>
    if closureCheck k p r m n g then
      some (tagged key (if raw then runTrace g (closureSteps k p r m n) else ClosureFlow.run k p r m n g))
    else none
  | _,_ => ReplayRuntime.route raw key op args

theorem routeExact : route true = route false := by
  funext key op args
  unfold route
  split
  · split
    · rename_i h
      simp only [catchCheck,decide_eq_true_eq] at h
      simp [catchExact _ _ _ _ h.1]
    · rfl
  · split
    · rename_i h
      simp only [closureCheck,decide_eq_true_eq] at h
      simp [closureExact _ _ _ _ _ _ h.1]
    · rfl
  · rw [ReplayRuntime.routeExact]
end ReplayBinding
#print axioms ReplayBinding.markersEq
#print axioms ReplayBinding.prefixEq
#print axioms ReplayBinding.catchSafety
#print axioms ReplayBinding.catchStepsExact
#print axioms ReplayBinding.catchExact
#print axioms ReplayBinding.chargeFilter
#print axioms ReplayBinding.lit
#print axioms ReplayBinding.parts
#print axioms ReplayBinding.argsEq
#print axioms ReplayBinding.beforeEq
#print axioms ReplayBinding.checkEq
#print axioms ReplayBinding.closureSafety
#print axioms ReplayBinding.jumpEq
#print axioms ReplayBinding.normalized
#print axioms ReplayBinding.costReturn
#print axioms ReplayBinding.costJump
#print axioms ReplayBinding.closureExact
#print axioms ReplayBinding.catchAdmission
#print axioms ReplayBinding.closureAdmission
#print axioms ReplayBinding.routeExact
