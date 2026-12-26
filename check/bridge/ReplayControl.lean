namespace ReplayControl
open Machine
open VMMap (registerValid registerSaved registerFault registerMarker registerDestination registerLiteral)
open ReplayState (tagged)
abbrev Plan := Nat × List Nat × List Nat

def marker (s v : List Nat) (x : Nat) : List Nat × List Nat :=
  (s ++ [18] ++ [26],v ++ [x])

theorem markerExact (s v : List Nat) (x : Nat) :
    marker s v x = (s ++ ExitFlow.markers [x],v ++ [x]) := by simp [marker,ExitFlow.markers]

-- The id is inserted only on the dictionary route.
def exitBody (k a m : Nat) : Plan :=
  let alt := a == 1
  let p := common_exitPrice k
  if 2 ≤ m ∧ m ≤ 5 then
    (common_exitFault k m,(if m ≠ 2 then [18] else []) ++ (if m ≥ 4 then [18] else []) ++ [p,50],[0])
  else if k < 3 then
    let sv := common_exitSlot k alt (m == 1)
    let t := marker ([18] ++ (if m = 1 then [18,26] else []) ++ [18,p,18]) [] 7
    if sv = 0 then (a,t) else
      let u := marker t.1 t.2 sv
      (0,if alt && (m == 1 || k == 2) then marker u.1 u.2 sv else u)
  else if k < 6 then
    let s := [18,p,26] ++ (if m = 6 then [18,26,18,26,18] else [])
    if m = 6 ∨ common_exitHook k (m == 1) then
      let t := marker s [] 7
      (a,if m = 6 ∧ !common_exitSaved k alt then marker t.1 t.2 (if alt then 9 else 8) else t)
    else (m,s,[])
  else if k < 8 then ((common_exitThen k alt).toNat,marker [18,p,18] [] 7)
  else if k = 8 then (if alt then 0 else 1,[p,26],[])
  else if k = 9 then
    let t := marker [18,p] [] 7
    (0,marker (t.1 ++ [18]) (t.2 ++ [a]) 9)
  else if k < 12 then
    let t := marker ([18,26,p,26] ++ (if m = 1 then [18,26,18] else [])) [] 7
    let more := common_exitSame k alt (m == 1)
    (a,if more ≠ 0 then marker t.1 t.2 more else t)
  else
    let t := marker ([18,26,p] ++ (if k = 15 then [18] else [])) [] 7
    (a,if common_exitResume k alt (m == 1) then marker t.1 t.2 9 else t)

def exitPlan (k a m i : Nat) : Plan :=
  let t := exitBody k a m
  if k ≥ 12 ∧ m ≤ 1 then (t.1,t.2.1,i::t.2.2) else t

def exitShape (k m : Nat) : Bool := m ≤ 1 || (k < 12 && m ≤ 5) || (3 ≤ k && k ≤ 5 && m == 6)

set_option maxHeartbeats 5000000 in
theorem exitFinite : ∀ (k : Fin 16) (a : Fin 2) (m : Fin 7), exitShape k m →
    exitPlan k a m 0 = ExitFlow.plan k a m 0 := by decide +kernel

theorem exitPlanExact (k a m i : Nat) (h : k < 16 ∧ a ≤ 1 ∧ m ≤ 6 ∧ exitShape k m) :
    exitPlan k a m i = ExitFlow.plan k a m i := by
  have e := exitFinite ⟨k,by omega⟩ ⟨a,by omega⟩ ⟨m,by omega⟩ h.2.2.2
  change exitPlan k a m 0 = ExitFlow.plan k a m 0 at e
  by_cases lo : k < 12
  · simp [exitPlan, ExitFlow.plan,show ¬k ≥ 12 by omega,lo] at e ⊢
    exact e
  · have hh := h.2.2.2
    simp [exitShape] at hh
    have mm : m ≤ 1 := by omega
    simp [exitPlan,ExitFlow.plan,ExitFlow.dict,mm,show k ≥ 12 by omega,
      show ¬2 ≤ m by omega,show ¬k < 3 by omega,show ¬k < 6 by omega,
      show ¬k < 8 by omega,show k ≠ 8 by omega,show k ≠ 9 by omega,lo] at e ⊢
    exact e

def finish (g : Nat) (t : Plan) : Nat × Nat × List Nat :=
  let c := Builder.spend g 0 t.2.1
  if c > g then (14,c,[c]) else (t.1,c,t.2.2)

theorem exitExact (g k a m i : Nat) (h : k < 16 ∧ a ≤ 1 ∧ m ≤ 6 ∧ exitShape k m) :
    finish g (exitPlan k a m i) = ExitFlow.run g k a m i := by
  rw [exitPlanExact _ _ _ _ h]
  rfl

def regValue (s : List Nat) (i : Nat) (live : Bool) :=
  if i ≠ 7 then s ++ [18] else
    s ++ (if live then [18] else []) ++ [26] ++ (if live then [1] else [])

theorem valueExact (s : List Nat) (i : Nat) (live : Bool) :
    regValue s i live = s ++ Register.value i live := by
  cases live <;> simp [regValue,Register.value] <;> split <;> rfl

def self (k i m : Nat) := decide (6 ≤ k ∧ k ≤ 8 ∧ i = common_regDestination k m)
def direct (k i : Nat) := k == 0 || k == 9 || k == 1 || k == 10 || (k == 5 && i == 0)
def bad (k m : Nat) := decide (m = 1 ∧ k ≠ 8 ∨ m = 3)
def setup (k i m : Nat) : List Nat :=
  let setOp := k == 2 || k == 11
  let many := decide (k ≥ 12)
  if m = 4 then List.replicate (k-9) 18
  else if bad k m then [18] ++ (if setOp then [18] else [])
  else if m ≠ 2 ∧ !self k i m then
    let s := [26] ++ if !direct k i && !setOp && !many then [18,26] else []
    let s := regValue s i (k == 0 || k == 9)
    let s := s ++ (if k == 0 || k == 9 || many || (k ≥ 5 && k ≤ 8 && !direct k i) then [26] else [])
      ++ (if many || setOp then [18] else [])
    if k = 5 ∧ i ≠ 0 then regValue s i true else s
  else []

def readSteps (k i : Nat) : List Nat :=
  let s := if direct k i then [] else
    let start := if k ≠ 2 ∧ k ≠ 11 ∧ k < 12 then [26] else []
    (if k ≠ 5 then regValue start i true ++ [26] else start) ++ [18]
  s ++ (if k ≠ 0 ∧ k ≠ 9 then [26] else []) ++ (if i < 4 then [18,18] else [])
    ++ (if i = 7 then [26] else []) ++ [18,18]

def regShape (k i m : Nat) :=
  (k ≥ 9 || Register.legal i) && (k < 12 || i ≤ 7) && (m != 3 || k == 2 || k ≥ 11)

set_option maxHeartbeats 8000000 in
theorem setupFinite : ∀ (k : Fin 14) (i : Fin 18) (m : Fin 5), regShape k i m →
    setup k i m = Register.before k i m := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem readFinite : ∀ (k : Fin 14) (i : Fin 18),
    readSteps k i = Register.after k i := by decide +kernel

def instruction (k i x : Nat) : List Nat :=
  (if k ≥ 9 ∧ k ≠ 12 then [common_regLiteral (if k ≥ 12 then x else i)] else [])
    ++ [if k = 12 then 34 else 26]

theorem instrExact (k i x : Nat) (hk : k ≤ 13) : instruction k i x = Register.op k i x := by
  by_cases h : k < 9
  · simp [instruction,Register.op,h,show ¬k ≥ 9 by omega,show k ≠ 12 by omega]
  by_cases e : k = 12
  · subst k;rfl
  rw [registerLiteral k i x (by omega) hk e]
  simp [instruction,e,show k ≥ 9 by omega]

def fault (k i x m : Nat) :=
  common_regFault k (m == 2) (if k ≥ 12 then common_regSaved x 6 else !(common_regValid i)) (bad k m)

theorem faultExact (k i x m : Nat) (sh : regShape k i m) :
    fault k i x m = Register.fault k i x m := by
  unfold fault bad
  rw [registerValid,registerSaved x 6 (by decide)]
  apply registerFault
  simp [regShape] at sh
  grind

theorem successBound (k i x m : Nat) (sh : regShape k i m) (ok : fault k i x m = 0) :
    i ≤ 7 := by
  rw [faultExact _ _ _ _ sh] at ok
  simp [regShape,Register.legal] at sh
  simp [Register.fault,Register.legal] at ok
  grind

def loop (g : Nat) : Nat → Nat → Nat
  | 0,u => u
  | n+1,u =>
    if u > g then u else if u+18 > g then u+18 else if u+36 > g then u+36
    else if u+54 > g then u+54 else loop g n (u+104)

theorem loopExact (g n u : Nat) (large : u+104*n > g) (start : u ≤ g) :
    let v := loop g n u
    v = Builder.spend g u (LoopFlow.cycles n [18,18,18,50]) ∧ v > g := by
  induction n generalizing u with
  | zero => simp at large;omega
  | succ n ih =>
    rw [Nat.mul_succ] at large
    simp only [loop,LoopFlow.cycles,List.replicate_succ,List.flatten_cons,
      List.cons_append,List.nil_append,Builder.spend,Nat.add_assoc]
    simp only [show 18+18=36 by decide,show 18+36=54 by decide,show 18+50=68 by decide,show 18+68=86 by decide,show 18+86=104 by decide]
    have l := ih (u+104) (by omega)
    unfold LoopFlow.cycles at l
    cases n with
    | zero => simp only [loop];grind
    | succ n =>
      by_cases h : u+104 > g
      · rw [loop,ite_eq_left h]
        grind
      · specialize l (by omega)
        grind

theorem prefixExact (g u : Nat) (s t : List Nat) (start : u ≤ g) :
    Builder.spend g u (s ++ t) =
    let used := Builder.spend g u s
    if used > g then used else Builder.spend g used t := by
  induction s generalizing u with
  | nil =>
    cases t with
    | nil => simp [Builder.spend]
    | cons x xs => simp [Builder.spend];grind
  | cons x xs ih =>
    simp only [List.cons_append,Builder.spend]
    split
    · simp_all
    · exact ih _ (by omega)

def regs (g k i x m : Nat) : Nat × Nat × List Nat :=
  let e := fault k i x m
  let s := setup k i m ++ instruction k i x
  let c := Builder.spend g 0 (s ++ (if e ≠ 0 then [50] else
    if self k i m then [26,18] else readSteps k i))
  if c > g then (14,c,[c])
  else if e ≠ 0 ∧ k ≥ 12 ∧ i = 2 ∧ m = 0 then
    let v := loop g (g/104+1) c
    (14,v,[v])
  else if e ≠ 0 then (e,c,[0])
  else if self k i m then (i,c,[])
  else (0,c,[common_regMarker i (k == 0 || k == 9 || (k ≥ 12 && !common_regSaved x i))])

theorem registersExact (g k i x m : Nat) (h : k ≤ 13 ∧ i ≤ 17 ∧ m ≤ 4 ∧ regShape k i m) :
    regs g k i x m = Register.run g k i x m := by
  have a : setup k i m = Register.before k i m :=
    setupFinite ⟨k,by omega⟩ ⟨i,by omega⟩ ⟨m,by omega⟩ h.2.2.2
  have b : readSteps k i = Register.after k i :=
    readFinite ⟨k,by omega⟩ ⟨i,by omega⟩
  have c := faultExact k i x m h.2.2.2
  have d : self k i m = Register.selfSave k i m := by
    apply Bool.eq_iff_iff.mpr
    simp only [self,decide_eq_true_eq,registerDestination]
  simp only [regs,Register.run,Register.plan,a,b,c,d,instrExact k i x h.1]
  by_cases err : Register.fault k i x m ≠ 0
  · simp only [ne_eq] at err ⊢
    simp only [err,not_false_eq_true,↓reduceIte,true_and]
    by_cases recur : k ≥ 12 ∧ i = 2 ∧ m = 0
    · simp only [eq_true recur,↓reduceIte]
      let s := Register.before k i m ++ Register.op k i x ++ [50]
      rw [prefixExact g 0 s (LoopFlow.cycles (g/104+1) [18,18,18,50]) (by omega)]
      by_cases over : Builder.spend g 0 s > g
      · simp only [s,gt_iff_lt] at over ⊢
        simp only [over,↓reduceIte]
      · have z := loopExact g (g/104+1) (Builder.spend g 0 s) (by omega) (by omega)
        simp only [s,gt_iff_lt] at over z ⊢
        simp only [over,↓reduceIte,← z.1,z.2]
    · simp [recur]
  · have bound := successBound k i x m h.2.2.2 (by grind)
    simp only [ne_eq] at err ⊢
    simp only [show (¬Register.fault k i x m = 0) = False from eq_false err,↓reduceIte,false_and,registerSaved x i bound,registerMarker]
    split <;> rfl

abbrev Tokens := List Nat
def lengthFor (op : Nat) := if op = 2022 ∨ op = 2023 then 5 else ReplayCheckpoint.lengthFor op

def route (raw : Bool) (key op : Nat) (args : Tokens) : Option Tokens :=
  match op,args with
  | 2022,[g,k,i,x,m] =>
    if g ≤ 1000 ∧ x ≤ 255 ∧ k ≤ 13 ∧ i ≤ 17 ∧ m ≤ 4 ∧ regShape k i m then
      some (tagged key (if raw then regs g k i x m else Register.run g k i x m))
    else none
  | 2023,[g,k,a,m,i] =>
    if g ≤ 1000 ∧ i < 16384 ∧ k < 16 ∧ a ≤ 1 ∧ m ≤ 6 ∧ exitShape k m then
      some (tagged key (if raw then finish g (exitPlan k a m i) else ExitFlow.run g k a m i))
    else none
  | _,_ => ReplayCheckpoint.route raw key op args

theorem routeExact : route true = route false := by
  funext key op args
  unfold route
  split
  · split
    · rename_i h
      simp [registersExact _ _ _ _ _ h.2.2]
    · rfl
  · split
    · rename_i h
      simp [exitExact _ _ _ _ _ h.2.2]
    · rfl
  · rw [ReplayCheckpoint.routeExact]
end ReplayControl
#print axioms ReplayControl.markerExact
#print axioms ReplayControl.exitFinite
#print axioms ReplayControl.exitPlanExact
#print axioms ReplayControl.exitExact
#print axioms ReplayControl.valueExact
#print axioms ReplayControl.setupFinite
#print axioms ReplayControl.readFinite
#print axioms ReplayControl.instrExact
#print axioms ReplayControl.faultExact
#print axioms ReplayControl.successBound
#print axioms ReplayControl.loopExact
#print axioms ReplayControl.prefixExact
#print axioms ReplayControl.registersExact
#print axioms ReplayControl.routeExact
