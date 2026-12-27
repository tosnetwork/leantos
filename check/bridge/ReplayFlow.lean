namespace ReplayFlow
open Machine
open VMMap (targetCode targetRefs targetStack targetFault targetPath targetView argCount argLiteral argPriority argCont argEntry argRestore throwForm throwFault throwTaken throwFinish)
open ReplayState (tagged)
abbrev Result := Nat × Nat × List Nat

def throwRun (g k x f n : Nat) : Result :=
  let e := common_throwFault x f
  let stop := decide (e ≠ 0) || common_throwTaken k f
  let v := common_throwGas g (common_throwPrice k) stop
  let code := common_throwExit g v e (if stop then x else 0)
  if code = 65536 then (65536,v,[v])
  else if stop then (code,v,[if common_throwArg k && e == 0 then 42 else 0])
  else if n = 0 then (0,v,[9]) else (0,v,[100,9])

theorem throwExact (g k x f n : Nat) (hk : k ≤ 14) :
    throwRun g k x f n = ThrowFlow.run g k x f n := by
  have ⟨price,arg⟩ := Prod.mk.inj (throwForm k hk)
  have hs := Prod.mk.inj (throwFinish g k x f n)
  simp only [throwRun,throwFault,throwTaken k f hk,price,arg]
  rw [hs.2,hs.1]
  by_cases he : ThrowFlow.fault x f = 0
  · have h : x ≤ 65535 := by unfold ThrowFlow.fault at he;grind
    cases hb : ThrowFlow.takeBranch k f <;> simp [ThrowFlow.run,ThrowFlow.plan,he,hb] <;> grind
  · have h : ThrowFlow.fault x f < 65536 := by unfold ThrowFlow.fault;grind
    simp [ThrowFlow.run,ThrowFlow.plan,he]
    grind

def unsignedBit (m pos : Nat) (neg : Bool) : Bool :=
  (if neg then 4294967296 - m else m) / (2^pos) % 2 == 1

theorem boundary32 (p : Nat) (hp : p < 32) :
    (4294967296 : Int) = (2^(31-p) * 2) * 2^p := by
  rw [← Int.pow_succ,← Int.pow_add,show 31-p+1+p = 32 by omega]
  decide

theorem bitExact (m pos : Nat) (neg : Bool) (hm : m < 2^32) (hp : pos < 32) :
    unsignedBit m pos neg = RefFlow.bit m pos neg := by
  have t (w : Nat) : (w / 2^pos % 2 == 1) = (((w:Int) / 2^pos % 2) == 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    rw [← Int.natCast_inj]
    simp only [Int.natCast_emod,Int.natCast_ediv,Int.natCast_pow,Int.natCast_one]
    rfl
  cases neg
  · exact t m
  · unfold unsignedBit RefFlow.bit
    simp only [↓reduceIte]
    rw [t,Int.ofNat_sub (by omega)]
    have q : ((4294967296 : Nat):Int) - m = -(m:Int) + (2^(31-pos)*2)*2^pos := by
      rw [← boundary32 pos hp];omega
    rw [q,Int.add_mul_ediv_right _ _ (by exact Int.pow_ne_zero (by decide)),Int.add_mul_emod_self_right]

def isCall (path : Nat) := path == 2 || path == 3 || path == 5
def referenceCost (path : Nat) :=
  let pairs := if path = 0 then 0 else if isCall path then 2 else 1
  (if common_targetCold path then [100] else []) ++ (List.replicate pairs [18,5]).flatten

def referenceOutput (path : Nat) :=
  (if path = 2 ∨ path = 4 then [7] else []) ++ (if path = 3 then [8] else []) ++
    (if path = 5 ∨ path = 6 then [6] else []) ++ (if isCall path ∨ path = 1 then [9] else [])

theorem referenceCases (r : RefFlow.Route) :
    referenceCost (targetCode r) = RefFlow.charge r ∧
    referenceOutput (targetCode r) = RefFlow.markers r := by cases r <;> decide

def referenceRun (g k sub r c n t m : Nat) : Result :=
  let err := common_targetFault r (common_targetRefs k) n c (if k ≥ 5 then 1 else 0)
    (common_targetStack k) (decide (k ≥ 5 ∧ t = 2))
  let test := if k ≥ 12 then unsignedBit m (sub%32) (t == 1) != (sub ≥ 32) else m != 0
  let path := common_targetPath k test
  let keep := if k ≥ 5 ∧ k ≤ 11 then n-1 else n
  let used := 26 + 18*c
  if c = 1 ∧ g < 18 then (14,18,[18])
  else if g < used then (14,used,[used])
  else if err ≠ 0 then
    if g < used+50 then (14,used+50,[used+50]) else (err,used+50,[0])
  else
    let u := Builder.spend g used (referenceCost path)
    if g < u then (14,u,[u])
    else (0,u,keep :: [common_targetView k, common_targetCursor k] ++ referenceOutput path)

theorem referenceExact (g k sub r c n t m : Nat) (hm : m < 2^32) (hc : c ≤ 1) :
    referenceRun g k sub r c n t m = RefFlow.run g k sub r c n t m := by
  simp only [referenceRun,RefFlow.run,targetRefs,targetStack,targetFault,targetPath,
    bitExact m (sub%32) (t == 1) hm (by omega),RefFlow.branch,
    (referenceCases _).1,(referenceCases _).2,List.cons_append,targetView]
  by_cases z : RefFlow.fault k r c n t = 0 <;>
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;>
    simp [List.replicate_succ,Builder.spend,z] <;> grind

def argHead (k p r c : Nat) :=
  (if c ≠ 0 then [18] else []) ++
  (if k ≥ 6 ∧ p ≠ 259 then [common_argLiteral p] ++
     (if k = 6 ∨ k = 9 then [common_argLiteral r] else []) else []) ++
  [if k = 5 then 34 else 26]

theorem argHeadExact (k p r c : Nat) : argHead k p r c = ArgFlow.charges k p r c := by
  simp only [argHead,ArgFlow.charges,argLiteral]
  grind

def argError (k p r c n : Nat) :=
  let missing := c = 0 ∧ ¬ArgFlow.returns k
  let e := common_argPriority (decide (p = 259 ∨ missing ∧ n = 0)) p r
  if e = 0 then common_argCont (decide missing) (decide (k = 5 ∨ k = 8 ∨ k = 9)) p n else e

theorem argErrorExact (k p r c n : Nat) :
    argError k p r c n = ArgFlow.fault k p r c n := by
  simp only [argError]
  split
  · exact argCont _ _ _ _ _ (by assumption)
  · exact argPriority _ _ _ _ _ (by assumption)

theorem passedBound (k p r c n : Nat) (ok : argError k p r c n = 0) :
    common_argCount p n ≤ n := by
  rw [argErrorExact] at ok
  rw [argCount]
  unfold ArgFlow.fault at ok
  grind

theorem restoreBounds (k p r c n : Nat) (ok : argError k p r c n = 0) (hn : n ≤ 255) :
    let a := common_argCount p n
    let avail := if ArgFlow.capture k then a else a+1
    let t := common_argCount r avail
    t ≤ avail → n-a ≤ 255 ∧ t ≤ 256 := by
  have := passedBound k p r c n ok
  grind

def invoke (k p r c n : Nat) : ReplayControl.Plan :=
  let steps := argHead k p r c
  let err := argError k p r c n
  if err ≠ 0 then (err,steps ++ [50],[0])
  else
    let costs := steps ++ [common_argEntry (decide (k = 0 ∨ k = 1 ∨ k = 6)) p n]
    let passed := common_argCount p n
    if ArgFlow.returns k then (0,costs,[0,passed])
    else if ArgFlow.jumps k ∨ c = 2 then
      (0,costs ++ (if c = 2 then [18] else []) ++ [18,5],[0,passed,7])
    else
      let saved := n-passed
      let cap := ArgFlow.capture k
      let call := costs ++ [18] ++ (if !cap then [5] else [])
      let avail := if cap then passed else passed+1
      let want := common_argCount r avail
      if want > avail then (2,call ++ [50],[0])
      else
        let suffix := common_argTail cap want
        let seven := common_argMarker cap want
        (0,call ++ [common_argRestore saved avail want,18,5],
          [saved,suffix] ++ (if seven then [7] else []) ++ [9])

theorem invokeExact (k p r c n : Nat) (shape : c = 2 → ¬ ArgFlow.jumps k) :
    invoke k p r c n = ArgFlow.plan k p r c n := by
  simp only [invoke,ArgFlow.plan,argHeadExact,argErrorExact,argEntry,argCount,argRestore]
  by_cases err : ArgFlow.fault k p r c n = 0
  · by_cases ret : ArgFlow.returns k
    · simp [err,ret]
    by_cases jump : ArgFlow.jumps k
    · simp [err,ret,jump,show c ≠ 2 by grind]
    by_cases twice : c = 2
    · simp [ret,jump,twice]
    cases cap : ArgFlow.capture k <;>
      simp [err,ret,jump,twice,common_argTail,common_argMarker] <;> grind
  · simp [err]

theorem argumentExact (g k p r c n : Nat) (shape : c = 2 → ¬ ArgFlow.jumps k) :
    ReplayControl.finish g (invoke k p r c n) = ArgFlow.run g k p r c n := by
  rw [invokeExact _ _ _ _ _ shape]
  rfl
abbrev Tokens := List Nat
def lengthFor (op : Nat) := if op = 2018 then 8 else if op = 2019 then 6 else
  if op = 2020 then 5 else ReplayControl.lengthFor op

def refGuard (g k sub r c n t m : Nat) := decide (g < 2^32 ∧ k < 14 ∧ sub < 64 ∧
  (k ≥ 12 ∨ sub = 0) ∧ r ≤ 2 ∧ c ≤ 1 ∧ n ≤ 2 ∧ t ≤ 2 ∧ m < 2^32 ∧
  r ≤ common_targetRefs k ∧ c ≤ common_targetStack k)

theorem refAdmission (g k sub r c n t m : Nat) :
    refGuard g k sub r c n t m = true ↔ g < 2^32 ∧ k ≤ 13 ∧ sub ≤ 63 ∧
      ¬(k < 12 ∧ sub ≠ 0) ∧ r ≤ RefFlow.need k ∧ c ≤ (RefFlow.takes k).toNat ∧
      n ≤ 2 ∧ t ≤ 2 ∧ m < 2^32 := by
  simp only [refGuard,decide_eq_true_eq,targetRefs,targetStack]
  have : RefFlow.need k ≤ 2 := by unfold RefFlow.need;grind
  have : (RefFlow.takes k).toNat ≤ 1 := by cases RefFlow.takes k <;> decide
  omega

def route (raw : Bool) (key op : Nat) (args : Tokens) : Option Tokens :=
  match op,args with
  | 2018,[g,k,s,r,c,n,t,m] =>
    if refGuard g k s r c n t m then
      some (tagged key (if raw then referenceRun g k s r c n t m else RefFlow.run g k s r c n t m))
    else none
  | 2019,[g,k,p,r,c,n] =>
    if g < 2^32 ∧ k < 10 ∧ p ≤ 259 ∧ r ≤ 258 ∧ c ≤ 2 ∧ n ≤ 255 ∧ (c = 2 → ¬ArgFlow.jumps k) then
      some (tagged key (if raw then ReplayControl.finish g (invoke k p r c n) else ArgFlow.run g k p r c n))
    else none
  | 2020,[g,k,x,f,n] =>
    if g < 2^32 ∧ k < 15 ∧ x ≤ 65538 ∧ f ≤ 65539 ∧ n ≤ 2 then
      some (tagged key (if raw then throwRun g k x f n else ThrowFlow.run g k x f n))
    else none
  | _,_ => ReplayControl.route raw key op args

theorem routeExact : route true = route false := by
  funext key op args
  unfold route
  split
  · split
    · rename_i h
      simp only [refGuard,decide_eq_true_eq] at h
      simp [referenceExact _ _ _ _ _ _ _ _ h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.1]
    · rfl
  · split
    · rename_i h
      simp [argumentExact _ _ _ _ _ _ h.2.2.2.2.2.2]
    · rfl
  · split
    · rename_i h
      simp [throwExact _ _ _ _ _ (Nat.le_of_lt_succ h.2.1)]
    · rfl
  · rw [ReplayControl.routeExact]
end ReplayFlow
#print axioms ReplayFlow.throwExact
#print axioms ReplayFlow.boundary32
#print axioms ReplayFlow.bitExact
#print axioms ReplayFlow.referenceCases
#print axioms ReplayFlow.referenceExact
#print axioms ReplayFlow.argHeadExact
#print axioms ReplayFlow.argErrorExact
#print axioms ReplayFlow.passedBound
#print axioms ReplayFlow.restoreBounds
#print axioms ReplayFlow.invokeExact
#print axioms ReplayFlow.argumentExact
#print axioms ReplayFlow.refAdmission
#print axioms ReplayFlow.routeExact
