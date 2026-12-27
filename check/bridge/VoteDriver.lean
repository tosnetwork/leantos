-- Appended to the shared decisions and record terms by decision_map.py.
namespace VoteDriver
open Simplex LEANTOS DecisionMap
open CommitteeDriver (Args Report decimal line)
def ballot (x : Fin 7) : SlotVote Nat :=
  if x.val < 3 then .notarize x.val else if x.val < 6 then .finalize (x.val-3) else .skip

def compareVote (x y : Fin 7) := common_pair (x.val/3) (y.val/3) (decide (x.val%3 = y.val%3))
def verdict (x y : Fin 7) :=
  if LEANTOS.incompatible (ballot x) (ballot y) then 2 else if ballot x = ballot y then 1 else 0

theorem classify : ∀ x y : Fin 7, compareVote x y = verdict x y := by decide
theorem small : ∀ x y : Fin 7, verdict x y ≤ 2 := by decide

def scan (x : Fin 7) (seen : List (Fin 7)) :=
  seen.foldl (fun i p => common_highest i (compareVote p x)) 0

def rating (x : Fin 7) (seen : List (Fin 7)) :=
  seen.foldr (fun p i => max i (verdict p x)) 0

theorem scanAll (x : Fin 7) (seen : List (Fin 7)) (n : Nat) :
    seen.foldl (fun i p => common_highest i (compareVote p x)) n = max n (rating x seen) := by
  induction seen generalizing n with
  | nil => simp [rating]
  | cons p ps ih =>
    rw [List.foldl_cons,ih,classify]
    simp only [rating,List.foldr_cons,common_highest]
    split <;> omega

theorem scanMap : scan = rating := by
  funext x seen
  simp [scan,scanAll]

theorem bound (x : Fin 7) (seen : List (Fin 7)) : rating x seen ≤ 2 := by
  induction seen with
  | nil => simp [rating]
  | cons p ps ih =>
    change max (rating x ps) (verdict p x) ≤ 2; have := small p x; omega

def votes (f : Fin 7 → List (Fin 7) → Nat) : Nat → Nat → List (Fin 7) → Nat → Option Nat
  | 0, t, _, out => if t = 0 then some out else none
  | n+1, t, seen, out =>
    if t = 0 then some out else
    if h : 1 ≤ t%10 ∧ t%10 ≤ 7 then
      let x : Fin 7 := ⟨t%10-1,by omega⟩
      let v := f x seen
      votes f n (t/10) (if v = 0 then seen ++ [x] else seen) (common_roll out v)
    else none

theorem enoughDigits (n t : Nat) (h : t < 10^n) :
    ∀ seen out, votes rating (n+1) t seen out = votes rating n t seen out := by
  induction n generalizing t with
  | zero => simp only [Nat.pow_zero] at h; simp [votes, show t = 0 by omega]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    intro seen out
    conv => lhs; rw [votes]
    conv => rhs; rw [votes]
    split
    · rfl
    split
    · exact ih _ (by omega) _ _
    · rfl

theorem fitDigits (n t : Nat) (seen : List (Fin 7)) (out k : Nat)
    (h : (out+1)*3^n ≤ 2^32) (ok : votes rating n t seen out = some k) : k < 2^32 := by
  induction n generalizing t seen out with
  | zero => simp [votes] at ok; simp at h; omega
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm (3^n),← Nat.mul_assoc] at h
    rw [votes] at ok
    split at ok
    · have := Nat.le_mul_of_pos_right ((out+1)*3) (show 0 < 3^n by exact Nat.pow_pos (by decide))
      simp at ok
      omega
    split at ok
    · apply ih _ _ _ _ ok
      apply Nat.le_trans _ h
      apply Nat.mul_le_mul_right
      simp only [common_roll,Nat.add_mul,Nat.one_mul]
      rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.succ_le_succ (bound _ _)) _
    · contradiction

theorem voteCommand (t : Nat) (h : t < 2^32) :
    votes scan 10 t [] 1 = votes rating 11 t [] 1 ∧
    ∀ k, votes scan 10 t [] 1 = some k → k < 2^32 := by
  rw [scanMap]
  exact ⟨(enoughDigits 10 t (by omega) [] 1).symm,fun k => fitDigits 10 t [] 1 k (by decide)⟩

def covered : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, m => if m%2 = 1 then 1 + covered k (m/2) else 0

theorem interval (k m : Nat) :
    k ≤ covered k m ↔ ∀ i < k, m.testBit i = true := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [covered]
    constructor
    · intro h i hi
      split at h
      · cases i with
        | zero => simp [Nat.testBit_zero, *]
        | succ j => rw [Nat.testBit_succ]; exact (ih _).mp (by omega) j (by omega)
      · omega
    · intro h
      have low := h 0 (by omega)
      simp [Nat.testBit_zero] at low
      have rest := (ih (m/2)).mpr (fun i hi => by rw [← Nat.testBit_succ]; exact h _ (by omega))
      rw [ite_eq_left low]
      omega

theorem coverBound (k m : Nat) : covered k m ≤ k := by
  induction k generalizing m with
  | zero => simp [covered]
  | succ k ih => have := ih (m/2);rw [covered];split <;> omega

def rawParent (s a f : Nat) (o : Bool) (e m : Nat) :=
  common_parent s a f o e (a+covered (s-a) m)

theorem parentCommand (s a f : Nat) (o : Bool) (e m : Nat) (he : e ≤ 2) :
    rawParent s a f o e m = LEANTOS.parent s a f o.toNat e m := by
  apply mapped _ _ _ _ _ _ _ he
  simp only [List.all_eq_true,List.mem_range,← interval]
  omega

def faultRun (f1 f2 : Bool) : Nat → Nat → List Nat → Option Nat
  | _, flags, [] => some flags
  | p, flags, e::rest =>
    if e = 1 ∧ f1 ∨ e = 4 ∧ f2 then some flags else
    let q := common_step p e
    if q < 9 then faultRun f1 f2 q (if e = 3 then 1 else if e = 6 then 3 else flags) rest else none

theorem faults (f : Nat) :
    faultRun (decide (f = 1)) (decide (f = 2 ∨ f = 3)) 0 0 [0,1,2,3,4,5,6] =
      some (common_faultFlags f) := by
  by_cases h : f = 1
  · subst f; decide
  by_cases h2 : f = 2
  · subst f; decide
  by_cases h3 : f = 3
  · subst f; decide
  simp only [h, h2, h3, or_self, decide_false, common_faultFlags, ↓reduceIte]
  decide

abbrev Row := Nat → String → Args → Option (Nat × String × Args)

def rows (parse : Row) : Nat → Nat → Args → Report
  | _, _, [] => (true,"")
  | 0, _, _::_ => (false,"")
  | n+1, acc, k::xs =>
    match parse acc k xs with
    | none => (false,"")
    | some (state,out,rest) =>
      let next := rows parse n state rest
      (next.1,out ++ next.2)

def num (s : String) := decimal 32 s

def result (raw : Bool) (m : Nat) (xs : List Nat) : Option Nat :=
  match m,xs with
  | 0,[t] => votes (if raw then scan else rating) 10 t [] 1
  | 1,[s,a,f,o,e,b] =>
    if o ≤ 1 ∧ e ≤ 2 then
      some (if raw then rawParent s a f (o == 1) e b else LEANTOS.parent s a f (o == 1).toNat e b)
    else none
  | 2,[p,e] =>
    if p ≤ 8 ∧ e ≤ 10 then some (if raw then common_step p e else LEANTOS.step p e) else none
  | 3,[f] =>
    if raw then faultRun (decide (f = 1)) (decide (f = 2 ∨ f = 3)) 0 0 [0,1,2,3,4,5,6]
    else some (common_faultFlags f)
  | _,_ => none

def replay (raw : Bool) : Row := fun _ k xs => do
  let mode::args := xs | none
  let m ← num mode
  let arity := if m = 1 then 6 else if m = 2 then 2 else 1
  let values ← (args.take arity).mapM num
  let answer ← result raw m values
  return (0,k ++ " " ++ line [answer],args.drop arity)

theorem decision : result true = result false := by
  funext m xs
  unfold result
  split
  · simp [scanMap]
  · split
    · rename_i h; simp [parentCommand _ _ _ _ _ _ h.2]
    · rfl
  · split
    · rename_i p e h
      exact congrArg some (DecisionMap.step ⟨p,by omega⟩ ⟨e,by omega⟩)
    · rfl
  · exact faults _
  · rfl

theorem replayCommand (args : Args) :
    rows (replay true) args.length 0 args = rows (replay false) args.length 0 args := by
  unfold replay
  rw [decision]

def cursor (raw : Bool) (d i n : Nat) (l b : Bool) :=
  if raw then
    let next := common_next d i n l b
    (next, if next = d then n else d)
  else (Recovery.advance n d ⟨i,l,b⟩, Recovery.emit n d ⟨i,l,b⟩)

theorem transition : cursor true = cursor false := by
  funext d i n l b
  simp [cursor,advance,Recovery.advance,Recovery.emit]
  grind

theorem cursorBound (d i n : Nat) (l b : Bool) (h : d ≤ n) :
    d ≤ (cursor true d i n l b).1 ∧ (cursor true d i n l b).1 ≤ n := by
  rw [transition]
  simp [cursor,Recovery.advance]
  split <;> omega

def archived (raw : Bool) (master shard size pos target flags : Nat) :=
  let l := flags.testBit 0
  let b := flags.testBit 1
  if target = 0 then [(cursor raw master pos size l b).1, shard,size] else
  let (next,slot) := cursor raw shard pos master l b
  [master,next,if raw then common_globalSlot master size slot else
    if next = shard then size else shard]

theorem archive (master shard size pos target flags : Nat) :
    archived true master shard size pos target flags = archived false master shard size pos target flags := by
  simp only [archived,transition]
  simp [cursor,Recovery.advance,Recovery.emit,common_globalSlot]
  grind

def delivery (raw : Bool) (a bits : Nat) :=
  let d := bits.testBit 0
  let mid := (if raw then common_sourceStage else Recovery.sourceStage) a d (bits.testBit 1)
  let last := (if raw then common_sourceRelease else Recovery.sourceRelease) mid d (bits.testBit 2)
  (mid,last)

theorem stages : delivery true = delivery false := by
  have stage : common_sourceStage = Recovery.sourceStage := funext fun a =>
    funext fun b => funext fun c => sourceStage a b c
  have final : common_sourceRelease = Recovery.sourceRelease := funext fun a =>
    funext fun b => funext fun c => sourceRelease a b c
  funext a b
  simp [delivery,stage,final]

theorem stageBound (a b : Nat) (ha : a ≤ 2) :
    (delivery true a b).1 ≤ 2 ∧ (delivery true a b).2 ≤ 2 := by
  rw [stages]
  simp [delivery,Recovery.sourceStage,Recovery.sourceRelease]
  grind

def startup (raw : Bool) (m w : Nat) :=
  let first := (if raw then common_durablePrefix else Recovery.durablePrefix)
    (m.testBit 0) (m.testBit 1) (m.testBit 2) (m.testBit 3)
  let next := if raw then common_repair else Recovery.repair
  let a := next first (w.testBit 0)
  let b := next a (w.testBit 1)
  [first,a,b,next b (w.testBit 2)]

theorem start : startup true = startup false := by
  have beginPhase : common_durablePrefix = Recovery.durablePrefix := funext fun a =>
    funext fun b => funext fun c => funext fun d => durablePrefix a b c d
  have write : common_repair = Recovery.repair := funext fun a => funext fun b => repair a b
  funext m w
  simp [startup,beginPhase,write]

theorem startBound : ∀ m : Fin 16, ∀ w : Fin 8, (startup true m w).all (· ≤ 5) = true := by
  decide +kernel

def waitAck (raw : Bool) :=
  if raw then common_ack else Recovery.acknowledge

theorem acknowledged : waitAck true = waitAck false := by
  funext a b c d e f
  exact ack a b c d e f

def attempts (raw : Bool) (a flags : Nat) :=
  let (u,v) := delivery raw a flags
  let (j,k) := delivery raw v (flags >>> 3)
  let (p,q) := delivery raw k (flags >>> 6)
  line [u,v] ++ line [j,k] ++ line [p,q]

def recoverRow (raw : Bool) (mode : String) : Row := fun state key args => do
  let x ← num key
  if mode = "delivery" then
    let w::rest := args | none
    let flags ← decimal 16 w
    guard (x ≤ 2 ∧ flags < 512)
    return (state,attempts raw x flags,rest)
  if mode = "startup" then
    let w::rest := args | none
    let writes ← decimal 8 w
    guard (x < 16 ∧ writes < 8)
    return (state,line (startup raw x writes),rest)
  if mode = "archive" then
    let m::s::t::p::b::rest := args | none
    let master ← num m
    let shard ← num s
    let target ← decimal 8 t
    let pos ← num p
    let flags ← decimal 8 b
    guard (shard ≤ master ∧ master ≤ x ∧ target ≤ 1 ∧ flags ≤ 3)
    return (state,line (archived raw master shard x pos target flags),rest)
  if mode = "queue" then
    let r::m::f::b::rest := args | none
    let ready ← num r
    let msg ← num m
    let front ← num f
    let durable ← num b
    guard (durable ≤ 1 ∧ state ≤ ready)
    let next := waitAck raw state x ready msg front (durable == 1)
    return (next,line [next],rest)
  let size ← num mode
  let f::rest := args | none
  let flags ← num f
  guard (flags < 4 ∧ state ≤ size)
  let (next,slot) := cursor raw state x size (flags.testBit 0) (flags.testBit 1)
  return (next,line [next,slot],rest)

def recovery (raw : Bool) : Args → Report
  | [] => (false,"")
  | mode::args =>
    if mode ∈ ["delivery","archive","startup","queue"] ∨ (num mode).isSome then
      rows (recoverRow raw mode) args.length 0 args
    else (false,"")

theorem recoveryCommand : recovery true = recovery false := by
  have archiveMap : archived true = archived false := funext fun a =>
    funext fun b => funext fun c => funext fun d => funext fun e => funext fun f => archive a b c d e f
  have sameRow : recoverRow true = recoverRow false := by
    unfold recoverRow attempts
    rw [archiveMap,transition,stages,start,acknowledged]
  funext args
  cases args <;> simp only [recovery,sameRow]
end VoteDriver

#print axioms VoteDriver.classify
#print axioms VoteDriver.scanAll
#print axioms VoteDriver.scanMap
#print axioms VoteDriver.bound
#print axioms VoteDriver.enoughDigits
#print axioms VoteDriver.fitDigits
#print axioms VoteDriver.voteCommand
#print axioms VoteDriver.interval
#print axioms VoteDriver.coverBound
#print axioms VoteDriver.parentCommand
#print axioms VoteDriver.faults
#print axioms VoteDriver.decision
#print axioms VoteDriver.replayCommand
#print axioms VoteDriver.transition
#print axioms VoteDriver.cursorBound
#print axioms VoteDriver.archive
#print axioms VoteDriver.stages
#print axioms VoteDriver.stageBound
#print axioms VoteDriver.start
#print axioms VoteDriver.startBound
#print axioms VoteDriver.acknowledged
#print axioms VoteDriver.recoveryCommand
