namespace VMMap
open Machine

theorem flowConts (k : Nat) : common_flowConts k = Flow.conts k := by
  unfold common_flowConts Flow.conts
  grind

theorem flowArgs (k : Nat) : common_flowArgs k = Flow.args k := rfl

theorem flowPrice (k : Nat) : common_flowPrice k = Flow.width k := by
  unfold common_flowPrice Flow.width
  grind

theorem flowFault (k count : Nat) (xs : List Nat) :
    common_flowFault xs.length count (Flow.args k) (Flow.conts k)
      (decide (Flow.args k ≠ 0 ∧ xs.length ≥ Flow.args k ∧ xs[xs.length-Flow.args k]?.getD 0 = 3))
      (decide (k = 15 ∧ xs.length ≥ 2 ∧
        (xs.getLast?.getD 0 = 3 ↔ xs[xs.length-2]?.getD 0 ≠ 3))) = Flow.fault k count xs := by
  simp only [common_flowFault,Flow.fault,Flow.conts,Flow.args]
  grind

def pathCode : Flow.Path → Nat
  | .fall => 0
  | .ret => 1
  | .alt => 2
  | .callA => 3
  | .jumpA => 4
  | .callB => 5
  | .first => 6
  | .second => 7

theorem flowPath (k : Nat) (b : Bool) :
    common_flowPath k b = pathCode (Flow.route k b) := by
  unfold Flow.route
  split <;> cases b <;> simp [pathCode,common_flowPath] <;> grind

theorem targetRefs (k : Nat) : common_targetRefs k = RefFlow.need k := by
  unfold common_targetRefs RefFlow.need
  grind

theorem targetStack (k : Nat) : common_targetStack k = (RefFlow.takes k).toNat := by
  simp [common_targetStack, RefFlow.takes, Bool.toNat]
  grind

theorem targetFault (k r c n t : Nat) :
    common_targetFault r (RefFlow.need k) n c (if k ≥ 5 then 1 else 0)
      (RefFlow.takes k).toNat (decide (k ≥ 5 ∧ t = 2)) =
      RefFlow.fault k r c n t := by
  simp only [common_targetFault,common_flowFault,RefFlow.fault]
  grind

def targetCode : RefFlow.Route → Nat
  | .done => 0
  | .skip => 1
  | .callFirst => 2
  | .callSecond => 3
  | .jumpFirst => 4
  | .callInline => 5
  | .jumpInline => 6

theorem targetPath (k : Nat) (b : Bool) :
    common_targetPath k b = targetCode (RefFlow.route k b) := by
  unfold RefFlow.route
  split <;> cases b <;> simp [targetCode,common_targetPath] <;> grind

theorem targetCold (r : RefFlow.Route) :
    RefFlow.charge r =
      (if common_targetCold (targetCode r) then [100] else []) ++
        (RefFlow.markers r).flatMap (fun _ => [18,5]) := by
  cases r <;> rfl

theorem targetView (k : Nat) :
    [common_targetView k,common_targetCursor k] = RefFlow.view k := by
  unfold RefFlow.view
  split <;> simp [common_targetView,common_targetCursor] <;> grind

theorem argCount (x n : Nat) : common_argCount x n = ArgFlow.count x n := rfl

theorem argBad (x : Nat) : common_argBad x = ArgFlow.bad x := by
  unfold common_argBad ArgFlow.bad
  grind

theorem argLiteral (x : Nat) : common_argLiteral x = ArgFlow.literal x := by
  unfold common_argLiteral ArgFlow.literal
  grind

theorem argPriority (k p r c n : Nat) :
    let missing := c = 0 ∧ ¬ArgFlow.returns k
    let err := common_argPriority (decide (p = 259 ∨ missing ∧ n = 0)) p r
    err ≠ 0 → err = ArgFlow.fault k p r c n := by
  simp only [common_argPriority,argBad,ArgFlow.fault]
  grind

theorem argCont (k p r c n : Nat) :
    let missing := c = 0 ∧ ¬ArgFlow.returns k
    let err := common_argPriority (decide (p = 259 ∨ missing ∧ n = 0)) p r
    err = 0 → common_argCont (decide missing) (decide (k = 5 ∨ k = 8 ∨ k = 9)) p n =
      ArgFlow.fault k p r c n := by
  simp only [common_argPriority,argBad,ArgFlow.fault,common_argCont,argCount]
  grind

theorem argEntry (k p n : Nat) :
    common_argEntry (decide (k = 0 ∨ k = 1 ∨ k = 6)) p n = ArgFlow.entry k p n := by
  simp only [common_argEntry,ArgFlow.entry]
  grind

theorem argRestore (s a t : Nat) : common_argRestore s a t = ArgFlow.restore s a t := by
  unfold common_argRestore ArgFlow.restore
  grind

theorem argTail (k p r c n : Nat) (ok : ArgFlow.fault k p r c n = 0)
    (normal : ¬ ArgFlow.returns k ∧ ¬ ArgFlow.jumps k ∧ c ≠ 2) :
    let a := ArgFlow.count p n
    let avail := if ArgFlow.capture k then a else a+1
    let t := ArgFlow.count r avail
    t ≤ avail → (ArgFlow.plan k p r c n).2.2 =
      (n-a) :: common_argTail (ArgFlow.capture k) t ::
      (if common_argMarker (ArgFlow.capture k) t then [7,9] else [9]) := by
  intro a avail t fits
  unfold ArgFlow.plan
  simp only [ok,normal.1,normal.2.1,normal.2.2,ne_eq,not_true_eq_false,ite_false]
  simp only [common_argTail,common_argMarker]
  grind

theorem throwForm (k : Nat) (h : k ≤ 14) :
    (common_throwPrice k,common_throwArg k) = (ThrowFlow.price k,ThrowFlow.hasArg k) := by
  simp [common_throwPrice,common_throwArg,ThrowFlow.price,ThrowFlow.hasArg]
  grind

theorem throwFault (x f : Nat) : common_throwFault x f = ThrowFlow.fault x f := by
  unfold common_throwFault ThrowFlow.fault
  grind

theorem throwTaken (k f : Nat) (h : k ≤ 14) :
    common_throwTaken k f = ThrowFlow.takeBranch k f := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases f <;> simp [common_throwTaken,ThrowFlow.takeBranch]

theorem throwFinish (g k x f n : Nat) :
    let err := ThrowFlow.fault x f
    let stop := decide (err ≠ 0) || ThrowFlow.takeBranch k f
    let spent := common_throwGas g (ThrowFlow.price k) stop
    let run := ThrowFlow.run g k x f n
    (spent,common_throwExit g spent err (if stop then x else 0)) = (run.2.1,run.1) := by
  by_cases he : ThrowFlow.fault x f = 0 <;> cases hb : ThrowFlow.takeBranch k f <;>
    simp [ThrowFlow.run, ThrowFlow.plan,he,hb,common_throwGas,common_throwExit,Builder.spend] <;>
    grind

theorem loopCount (n : Nat) :
    (common_loopFault n,common_loopCount n) = (LoopFlow.fault n,LoopFlow.count n) := by
  simp only [common_loopFault,common_loopCount,LoopFlow.fault,LoopFlow.count]
  grind

theorem loopPrice (k : Nat) : (LoopFlow.setup k).getLast? = some (common_loopPrice k) := by
  simp [LoopFlow.setup,common_loopPrice]

theorem loopSkip (f n : Nat) :
    common_loopSkip f (if f = 0 then LoopFlow.count n else n) = true ↔
      (f = 0 ∧ LoopFlow.count n = 0) ∨ (f = 2 ∧ n = 0) := by
  simp only [common_loopSkip]
  grind

theorem loopReturn (g k m n p : Nat) :
    let f := k%8/2
    let skip := common_loopSkip f (if f = 0 then LoopFlow.count n else n)
    let early := decide (m ≠ 0) && !skip
    let alt := early || decide (f = 3)
    let result := LoopFlow.plan g k m n p
    result.1 < 2 →
      (result.1 = (common_loopAlt k alt).toNat ∧
        result.2.2.length = p + 1 + (common_loopTail k alt).toNat) := by
  have h := loopSkip (k%8/2) n
  simp only [LoopFlow.plan, common_loopTail, common_loopAlt, Bool.toNat]
  by_cases hz : k%8/2 = 0
  · simp only [hz,ite_true] at *
    by_cases bad : LoopFlow.fault n ≠ 0
    · simp only [LoopFlow.fault] at *
      grind
    · simp only [bad,ite_false]
      split
      · simp
      · simp [h]
        grind
  · simp only [hz,ite_false] at *
    simp only [ne_eq,not_true_eq_false,ite_false]
    split
    · simp
    · simp [h]
      grind

theorem loopStep (g b a : Nat) :
    common_loopStep b g a = Builder.spend b 0 [g,a] := by
  simp [common_loopStep, Builder.spend]

theorem registerValid (i : Nat) : common_regValid i = Register.legal i := by
  simp [common_regValid,Register.legal]
  grind

theorem registerSaved (x i : Nat) (bound : i ≤ 7) :
    common_regSaved x i = Register.saved x i := by
  have hw : common_regWeight i = 2^i := by
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  simp [common_regSaved,hw,Register.saved]
  grind

theorem registerFault (k i x m : Nat) (imm : k < 9 → Register.legal i = true) :
    common_regFault k (m == 2)
      (if k ≥ 12 then Register.saved x 6 else !(Register.legal i))
      (decide (m = 1 ∧ k ≠ 8 ∨ m = 3)) = Register.fault k i x m := by
  simp only [common_regFault, Register.fault]
  grind

theorem registerMarker (i : Nat) (live : Bool) :
    common_regMarker i live = Register.tag i live := rfl

theorem registerDestination (k i m : Nat) :
    Register.selfSave k i m = true ↔ 6 ≤ k ∧ k ≤ 8 ∧ i = common_regDestination k m := by
  simp [Register.selfSave, common_regDestination]
  grind

theorem registerLiteral (k i x : Nat) (lo : 9 ≤ k) (hi : k ≤ 13) (dynamic : k ≠ 12) :
    Register.op k i x = [common_regLiteral (if k ≥ 12 then x else i),26] := by
  simp only [Register.op, common_regLiteral]
  grind

theorem exitSlot (k m : Nat) (alt : Bool) (hk : k < 3) :
    common_exitSlot k alt (m == 1) = ExitFlow.slot k m alt.toNat := by
  cases alt <;> simp [common_exitSlot, ExitFlow.slot] <;> grind

theorem exitSaved (k : Nat) (alt : Bool) :
    common_exitSaved k alt = ExitFlow.saved k alt.toNat := by
  cases alt <;> simp [common_exitSaved,ExitFlow.saved] <;> grind

theorem exitHook (k m : Nat) (hk : 3 ≤ k) (mode : m ≤ 1) :
    common_exitHook k (m == 1) = ExitFlow.hook k m := by
  simp [common_exitHook,ExitFlow.hook]
  grind

theorem exitThen (k i m : Nat) (alt : Bool) (lo : 6 ≤ k) (hi : k < 8)
    (mode : ¬ (2 ≤ m ∧ m ≤ 5)) :
    (common_exitThen k alt).toNat = (ExitFlow.plan k alt.toNat m i).1 := by
  simp only [common_exitThen, ExitFlow.plan]
  grind

theorem exitSame (k m : Nat) (alt : Bool) (lo : 10 ≤ k) (hi : k ≤ 11) :
    common_exitSame k alt (m == 1) = (ExitFlow.same k alt.toNat m).head?.getD 0 := by
  cases alt <;> simp [common_exitSame,ExitFlow.same] <;> grind

theorem exitResume (k m : Nat) (alt : Bool) (hk : k ≤ 15) (mode : m ≤ 1) :
    common_exitResume k alt (m == 1) = ExitFlow.resumes k alt.toNat m := by
  cases alt <;> simp [common_exitResume, ExitFlow.resumes] <;> grind

theorem exitPrice (k : Nat) : common_exitPrice k = ExitFlow.price k := by
  unfold common_exitPrice ExitFlow.price
  grind

theorem exitFault (k m a i : Nat) (mode : 2 ≤ m ∧ m ≤ 5) :
    common_exitFault k m = (ExitFlow.plan k a m i).1 := by
  simp only [ExitFlow.plan,mode,common_exitFault,Nat.min_def]
  grind

end VMMap

#print axioms VMMap.flowConts
#print axioms VMMap.flowArgs
#print axioms VMMap.flowPrice
#print axioms VMMap.flowFault
#print axioms VMMap.flowPath
#print axioms VMMap.targetRefs
#print axioms VMMap.targetStack
#print axioms VMMap.targetFault
#print axioms VMMap.targetPath
#print axioms VMMap.targetCold
#print axioms VMMap.targetView
#print axioms VMMap.argCount
#print axioms VMMap.argBad
#print axioms VMMap.argLiteral
#print axioms VMMap.argPriority
#print axioms VMMap.argCont
#print axioms VMMap.argEntry
#print axioms VMMap.argRestore
#print axioms VMMap.argTail
#print axioms VMMap.throwForm
#print axioms VMMap.throwFault
#print axioms VMMap.throwTaken
#print axioms VMMap.throwFinish
#print axioms VMMap.loopCount
#print axioms VMMap.loopPrice
#print axioms VMMap.loopSkip
#print axioms VMMap.loopReturn
#print axioms VMMap.loopStep
#print axioms VMMap.registerValid
#print axioms VMMap.registerSaved
#print axioms VMMap.registerFault
#print axioms VMMap.registerMarker
#print axioms VMMap.registerDestination
#print axioms VMMap.registerLiteral
#print axioms VMMap.exitSlot
#print axioms VMMap.exitSaved
#print axioms VMMap.exitHook
#print axioms VMMap.exitThen
#print axioms VMMap.exitSame
#print axioms VMMap.exitResume
#print axioms VMMap.exitPrice
#print axioms VMMap.exitFault
