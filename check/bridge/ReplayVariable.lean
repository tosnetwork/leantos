namespace ReplayVariable
open Machine
open VMMap (pathCode flowConts flowArgs flowPrice flowFault flowPath prunedWidth merkleWidth depthOk)

abbrev Tokens := List Nat
abbrev Result := Nat × Nat × List Nat
open ReplayState (tagged)

def checkDepths : Nat → Tokens → Bool
  | 0,_ => true
  | k+1,hi::lo::xs => common_depthOk hi lo && checkDepths k xs
  | _,_ => false

theorem depthsExact (k : Nat) (xs : Tokens) (h : xs.length = 2*k) :
    checkDepths k xs = SpecialEnd.depths xs := by
  induction k generalizing xs with
  | zero => simp at h;subst xs;rfl
  | succ k ih =>
    match xs with
    | [] => simp at h
    | [_] => simp at h;omega
    | hi::lo::xs =>
      simp only [List.length_cons] at h
      rw [checkDepths,depthOk,ih xs (by omega)]

def matchesBytes : Tokens → Tokens → Bool
  | data,[] => data.all (· == 0)
  | x::xs,y::ys => x == y && matchesBytes xs ys
  | [],_::_ => false

theorem zeros (xs : Tokens) (n : Nat) (h : xs.length = n) :
    xs.all (· == 0) = true ↔ xs = List.replicate n 0 := by
  subst n
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.all_cons,List.length_cons,List.replicate_succ,Bool.and_eq_true,
      beq_iff_eq,List.cons.injEq,ih]

theorem matchesExact (data hashes : Tokens) (n : Nat) (h : data.length = hashes.length+n) :
    matchesBytes data hashes = true ↔ data = hashes ++ List.replicate n 0 := by
  induction hashes generalizing data with
  | nil => simp [matchesBytes,zeros data n (by simpa using h)]
  | cons y ys ih =>
    cases data with
    | nil => simp at h;omega
    | cons x xs =>
      simp only [List.length_cons] at h
      simp only [matchesBytes,Bool.and_eq_true,beq_iff_eq,ih xs (by omega),List.cons_append,List.cons.injEq]

def checkChild (n r arity : Nat) (xs hashes : Tokens) : Option Nat :=
  if r = arity ∧ n = common_merkleWidth r ∧ matchesBytes xs hashes then some 0 else none

theorem childExact (n r a : Nat) (xs hs : Tokens) (sz : xs.length+1 = (n+7)/8)
    (count : hs.length = 32*r) :
    checkChild n r a xs hs = (if SpecialEnd.merkle n r a xs hs then some 0 else none) := by
  simp only [checkChild,merkleWidth]
  by_cases ok : r = a ∧ n = common_merkleWidth r
  · obtain ⟨rfl,szn⟩ := ok
    have width : xs.length = hs.length+2*r := by unfold common_merkleWidth at szn;omega
    simp only [matchesExact xs hs _ width]
  · grind

def checkMask (n r m : Nat) (xs : Tokens) : Option Nat :=
  let k := m%2 + m/2%2 + m/4%2
  if n ≥ 16 ∧ r = 0 ∧ m ≠ 0 ∧ m ≤ 7 ∧ n = common_prunedWidth k ∧
    checkDepths k (xs.drop (32*k)) then some m else none

theorem maskExact (n r m : Nat) (xs : Tokens) (sz : xs.length+2 = (n+7)/8) :
    checkMask n r m xs = (if SpecialEnd.pruned n r m xs then some m else none) := by
  simp only [checkMask,prunedWidth,SpecialEnd.count]
  let k := m%2 + m/2%2 + m/4%2
  by_cases ok : n = common_prunedWidth k
  · have width : (xs.drop (32*k)).length = 2*k := by
      rw [List.length_drop];unfold common_prunedWidth at ok;omega
    rw [depthsExact k _ width]
    unfold common_prunedWidth at *
    grind
  · grind

def exotic (n r : Nat) (data hs : Tokens) : Option Nat :=
  if n < 8 then none else
  match data with
  | 1::m::xs => checkMask n r m xs
  | 2::_ => if n = 264 ∧ r = 0 then some 0 else none
  | 3::xs => checkChild n r 1 xs hs
  | 4::xs => checkChild n r 2 xs hs
  | _ => none

theorem exoticExact (n r : Nat) (data hs : Tokens)
    (sz : data.length = (n+7)/8) (count : hs.length = 32*r) :
    exotic n r data hs = SpecialEnd.validate n r data hs := by
  unfold exotic
  split
  · rename_i small
    have bound : data.length ≤ 1 := by omega
    match data with
    | [] => rfl
    | _::_::_ => simp at bound
    | [k] =>
      unfold SpecialEnd.validate
      split <;> simp [SpecialEnd.merkle] <;> grind
  · unfold SpecialEnd.validate
    split <;> try simp only [List.length_cons] at sz
    · exact maskExact _ _ _ _ sz
    · rfl
    · exact childExact _ _ _ _ _ sz count
    · exact childExact _ _ _ _ _ sz count
    · split <;> grind

def rawOutcome (tag flag : Nat) (v : Option Nat) : Nat × Nat :=
  let err := common_endOperand tag flag
  if err ≠ 0 then (err,0) else
    let e := common_specialFault (decide (flag > 1)) v.isSome
    (e,if e = 0 ∧ flag > 1 then v.getD 0 else 0)

theorem outcomeExact (tag flag : Nat) (v : Option Nat) :
    rawOutcome tag flag v = SpecialEnd.outcome tag flag v := by
  cases v <;> simp [rawOutcome,common_endOperand,common_specialFault,SpecialEnd.outcome] <;> grind

def special (g tag flag : Nat) (v : Option Nat) : Result :=
  let endCost := (if tag = 4 then [18,18,18] else []) ++ [26]
  let cost := endCost ++ if common_endOperand tag flag = 0 then [500] else []
  let result := rawOutcome tag flag v
  let gas := Builder.spend g 0 (cost ++ [if result.1 = 0 then 5 else 50])
  if g < gas then (14,gas,[gas]) else (result.1,gas,[result.2])

def report (r : Nat × Nat × Nat) : Result := (r.1,r.2.1,[r.2.2])

theorem specialExact (g tag flag n r : Nat) (data hs : Tokens)
    (sz : data.length = (n+7)/8) (count : hs.length = 32*r) :
    special g tag flag (exotic n r data hs) =
    report (SpecialEnd.run g tag flag (SpecialEnd.validate n r data hs)) := by
  have ok : common_endOperand tag flag = 0 ↔ tag = 4 ∧ flag ≠ 0 := by unfold common_endOperand;grind
  simp only [special,exoticExact n r data hs sz count,outcomeExact,ok,SpecialEnd.run,report]
  grind

def pairs (p : Nat) := if p = 3 ∨ p = 5 then 2 else if p ≠ 1 ∧ p ≠ 2 then 1 else 0
def pushed (p x y : Nat) :=
  (if p = 3 ∨ p = 4 then [7] else []) ++ (if p = 5 then [8] else []) ++
    (if p = 6 then [x] else []) ++ (if p = 7 then [y] else []) ++
    (if p ≠ 1 ∧ p ≠ 2 ∧ p ≠ 4 then [9] else [])

theorem controlCases (p : Flow.Path) (x y : Nat) :
    (List.replicate (pairs (pathCode p)) [18,5]).flatten = Flow.suffix p ∧
    pushed (pathCode p) x y = Flow.markers p x y ∧
    (pathCode p = 2 ↔ p = .alt) := by cases p <;> simp [pairs,pathCode,pushed,Flow.suffix,Flow.markers]

def testAt (a : Nat) (xs : Tokens) :=
  if a ≠ 0 ∧ xs.length ≥ a then xs[xs.length-a]?.getD 0 else 0

def controlError (k c : Nat) (xs : Tokens) :=
  let a := common_flowArgs k
  common_flowFault xs.length c a (common_flowConts k) (testAt a xs == 3)
    (decide (k = 15 ∧ xs.length ≥ 2 ∧ (xs.getLast?.getD 0 = 3 ↔ xs[xs.length-2]?.getD 0 ≠ 3)))

theorem controlFaultExact (k c : Nat) (xs : Tokens) :
    controlError k c xs = Flow.fault k c xs := by
  have e (a : Nat) : (testAt a xs == 3) =
      decide (a ≠ 0 ∧ xs.length ≥ a ∧ xs[xs.length-a]?.getD 0 = 3) := by
    apply Bool.eq_iff_iff.mpr
    simp [testAt];grind
  simp only [controlError,e,flowConts,flowArgs,flowFault]

theorem successDepth (k c : Nat) (xs : Tokens) (ok : Flow.fault k c xs = 0) :
    Flow.args k ≤ xs.length := by unfold Flow.fault at ok;grind

theorem pathExact (k : Nat) (xs : Tokens) (ok : Flow.args k ≤ xs.length) :
    Flow.route k (testAt (Flow.args k) xs != 0) =
    Flow.route k (xs[xs.length - Flow.args k]?.getD 0 != 0) := by
  by_cases h : Flow.args k = 0
  · simp [h,testAt]
  · simp [testAt,h,ok]

theorem stackExact (k : Nat) (xs : Tokens) (b : Bool) (ok : Flow.args k ≤ xs.length) :
    Flow.markers (Flow.route k b) (xs[xs.length-2]?.getD 0) (xs.getLast?.getD 0) =
    Flow.markers (Flow.route k b) (xs[xs.length-Flow.args k+1]?.getD 0)
      (xs[xs.length-Flow.args k+2]?.getD 0) := by
  by_cases h : k < 14
  · unfold Flow.route
    split <;> cases b <;> first | rfl | grind
  · have a : Flow.args k = 3 := by unfold Flow.args;grind
    rw [show xs.length-Flow.args k+1 = xs.length-2 by omega,
        show xs.length-Flow.args k+2 = xs.length-1 by omega,List.getLast?_eq_getElem?]

def controlRun (g k c : Nat) (xs : Tokens) : Result :=
  let a := common_flowArgs k
  let err := controlError k c xs
  let path := common_flowPath k (testAt a xs != 0)
  let tail := if err = 0 then (List.replicate (pairs path) [18,5]).flatten else [50]
  let used := Builder.spend g 0 (List.replicate c 18 ++ [common_flowPrice k] ++ tail)
  if used > g then (14,used,[used])
  else if err ≠ 0 then (err,used,[0])
  else (if path = 2 then 1 else 0,used,
    xs.take (xs.length-a) ++ pushed path (xs[xs.length-2]?.getD 0) (xs.getLast?.getD 0))

theorem controlExact (g k c : Nat) (xs : Tokens) :
    controlRun g k c xs = Flow.run g k c xs := by
  simp only [controlRun,Flow.run,controlFaultExact,flowArgs,flowPrice,flowPath]
  by_cases h : Flow.fault k c xs = 0
  · have a := successDepth _ _ _ h
    have q (p : Flow.Path) := controlCases p (xs[xs.length-2]?.getD 0) (xs.getLast?.getD 0)
    simp only [pathExact k xs a, (q _).1, (q _).2.1, (q _).2.2, stackExact k xs _ a]
  · simp [h]

def maskFromData (data : Tokens) :=
  if data.head? = some 1 then data[1]?.getD 0 else 0

theorem maskLookup (n r : Nat) (data hs : Tokens) (mask : Nat)
    (ok : exotic n r data hs = some mask) : maskFromData data = mask := by
  unfold exotic at ok
  split at ok
  · contradiction
  split at ok <;> simp [maskFromData] <;> grind [checkMask,checkChild]

def actual (g tag flag n r : Nat) (data hs : Tokens) : Result :=
  let pass := (exotic n r data hs).isSome
  let operand := common_endOperand tag flag
  let code := if operand = 0 then common_specialFault (decide (flag > 1)) pass else operand
  let mask := if code = 0 ∧ flag > 1 then maskFromData data else 0
  let gas := Builder.spend g 0 ((if tag = 4 then [18,18,18] else []) ++ [26] ++
    (if operand = 0 then [500] else []) ++ [if code = 0 then 5 else 50])
  if g < gas then (14,gas,[gas]) else (code,gas,[mask])

theorem actualExact (g tag flag n r : Nat) (data hs : Tokens)
    (sz : data.length = (n+7)/8) (count : hs.length = 32*r) :
    actual g tag flag n r data hs =
      report (SpecialEnd.run g tag flag (SpecialEnd.validate n r data hs)) := by
  rw [←specialExact _ _ _ _ _ _ _ sz count]
  simp only [actual,special,rawOutcome]
  by_cases operand : common_endOperand tag flag = 0
  · cases v : exotic n r data hs with
    | none => simp [operand,common_specialFault];grind
    | some m => simp [operand,common_specialFault,maskLookup _ _ _ _ _ v]
  · simp [operand]

theorem controlAdmission (k c n : Nat) (xs : Tokens) :
    (k < 16 ∧ c ≤ 2 ∧ n ≤ 4 ∧ xs.length = n ∧ xs.all (· ≤ 6) ∧ c ≤ common_flowConts k) ↔
    (k ≤ 15 ∧ c ≤ Flow.conts k ∧ n ≤ 4 ∧ xs.length = n ∧ xs.all (· ≤ 6)) := by
  have : Flow.conts k ≤ 2 := by unfold Flow.conts;grind
  rw [flowConts]
  grind

def route (raw : Bool) (key op : Nat) (args : Tokens) : Option Tokens :=
  match op,args with
  | 2015,g::tag::flag::n::r::bytes =>
    let size := (n+7)/8
    if g < 2^32 ∧ tag ≤ 4 ∧ flag ≤ 4 ∧ n ≤ 1023 ∧ r ≤ 4 ∧
      bytes.length = size+32*r ∧ bytes.all (· ≤ 255) then
      let data := bytes.take size
      let hs := bytes.drop size
      some (tagged key (if raw then actual g tag flag n r data hs
        else report (SpecialEnd.run g tag flag (SpecialEnd.validate n r data hs))))
    else none
  | 2017,g::k::c::n::xs =>
    if g < 2^32 ∧ k < 16 ∧ c ≤ 2 ∧ n ≤ 4 ∧ xs.length = n ∧
      xs.all (· ≤ 6) ∧ c ≤ common_flowConts k then
      some (tagged key (if raw then controlRun g k c xs else Flow.run g k c xs))
    else none
  | _,_ => ReplayFixed.route raw key op args

theorem routeExact : route true = route false := by
  funext key op args
  unfold route
  split
  · rename_i g tag flag n r bytes
    simp only
    split
    · rename_i h
      have sz : (bytes.take ((n+7)/8)).length = (n+7)/8 := by rw [List.length_take];omega
      have count : (bytes.drop ((n+7)/8)).length = 32*r := by rw [List.length_drop];omega
      simp [actualExact g tag flag n r _ _ sz count]
    · rfl
  · simp [controlExact]
  · rw [ReplayFixed.routeExact]
end ReplayVariable
#print axioms ReplayVariable.depthsExact
#print axioms ReplayVariable.zeros
#print axioms ReplayVariable.matchesExact
#print axioms ReplayVariable.childExact
#print axioms ReplayVariable.maskExact
#print axioms ReplayVariable.exoticExact
#print axioms ReplayVariable.outcomeExact
#print axioms ReplayVariable.specialExact
#print axioms ReplayVariable.controlCases
#print axioms ReplayVariable.controlFaultExact
#print axioms ReplayVariable.successDepth
#print axioms ReplayVariable.pathExact
#print axioms ReplayVariable.stackExact
#print axioms ReplayVariable.controlExact
#print axioms ReplayVariable.maskLookup
#print axioms ReplayVariable.actualExact
#print axioms ReplayVariable.controlAdmission
#print axioms ReplayVariable.routeExact
