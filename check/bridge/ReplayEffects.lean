
namespace ReplayEffects
open Machine
open VMMap (actionAppend actionMode actionFee actionFault actionTag actionBytes actionDepth childBase childReject childLimit childSpent childCharge childExtra childStatus childSlots)

open ReplayState (bill tagged)

def action (k m x t g : Nat) :=
  let e := common_actionFault k (common_actionLegal k m) x t
  let n := common_actionDepth k x
  let append := common_actionAppend k m
  let costs := if e ≠ 0 then [50] else
    (if n = 0 then [] else [100,25]) ++ (if n = 2 then [100] else []) ++
      (if append then [500] else []) ++ [5]
  let size := if k = 1 ∨ k = 2 then common_actionBytes x else 0
  bill e (Page.charge g 0 (26 :: costs)) g
    [append.toNat,common_actionMode k m,common_actionFee k x,common_actionTag k,size]

theorem actionExact (k m x t g : Nat) (hx : x ≤ 6) : action k m x t g = Action.run k m x t g := by
  have costs := actionDepth k m x
  dsimp only at costs
  rw [actionAppend] at costs
  simp only [action, actionFault k m x t hx, ← costs, Action.run, bill, ite_not, Action.layout,
    actionAppend, actionMode, actionFee, actionTag]
  by_cases e : Action.fault k m x t = 0
  · have size : (if k = 1 ∨ k = 2 then common_actionBytes x else 0) = Action.reserveSize k x := by
      split
      · exact actionBytes k m x t (by assumption) hx e
      · rename_i no
        simp [Action.reserveSize,no]
    rw [size]
  · simp [e]

def outputs (status spent want : Nat) (xs : List Nat) :=
  if status = 0 then xs.drop (xs.length-want) else if status = 14 then [spent] else [0]

theorem payload (m r t lim spent : Nat) :
    outputs (Child.result m r t lim spent).1 spent (if m ≥ 256 then r else (Child.values m).length)
      (Child.values m) = (Child.result m r t lim spent).2 := by
  unfold Child.result
  split
  · rfl
  split
  · rfl
  split
  · rename_i h
    simp [outputs,Nat.not_le.mpr h]
  split
  · rfl
  · rename_i h _
    simp [outputs,Nat.le_of_not_lt h]

theorem sliceBound (m r t lim spent : Nat) (ok : (Child.result m r t lim spent).1 = 0) :
    (if m ≥ 256 then r else (Child.values m).length) ≤ (Child.values m).length := by
  unfold Child.result at ok
  split <;> grind

def resume (m r l t g start : Nat) :=
  let lim := common_childLimit m l (g-start)
  let spent := common_childSpent lim t
  let paid := start + common_childCharge lim spent
  let used := if paid ≤ g then paid+5 else paid
  let xs := if common_childExtra m then [10,11,0,7] else [10,11,7]
  let want := if m ≥ 256 then r else xs.length
  let status := common_childStatus lim spent t want xs.length
  if used > g then (14,used,[used]) else
    (0,used,status::spent::common_childSlots m::outputs status spent want xs)

theorem twoBills (g start c : Nat) :
    (if start+c ≤ g then start+c+5 else start+c) = Page.charge g start [c,5] := by
  simp [Page.charge]
  split <;> split <;> omega

theorem resumeExact (m r l t g start : Nat) :
    resume m r l t g start = Child.resume m r l t g start := by
  simp only [resume,childLimit,childSpent,childCharge,twoBills,childExtra,childStatus,childSlots,
    payload,Child.resume]

def child (k m r l t g : Nat) : Nat × Nat × List Nat :=
  let b := common_childBase k
  let early := common_childReject m t
  let (used,err) := if early = 0 ∧ b ≤ g then
    (b+40, if t = 1 then 2 else if t = 2 then 7 else if t = 3 then 5 else 0)
    else (b,early)
  let paid := if err ≠ 0 ∧ used ≤ g then used+50 else used
  if paid > g then (14,paid,[paid])
  else if err ≠ 0 then (err,paid,[0])
  else resume m r l t g paid

theorem charges (b early e g : Nat) (success : Nat → Nat × Nat × List Nat) :
    (let (used,err) := if early = 0 ∧ b ≤ g then (b+40,e) else (b,early)
     let paid := if err ≠ 0 ∧ used ≤ g then used+50 else used
     if paid > g then (14,paid,[paid])
     else if err ≠ 0 then (err,paid,[0])
     else success paid) =
    (let err := if early ≠ 0 then early else e
     let costs := if early = 0 then [b,40] else [b]
     let paid := Page.charge g 0 (costs ++ if err = 0 then [] else [50])
     if g < paid then (14,paid,[paid])
     else if err ≠ 0 then (err,paid,[0])
     else success paid) := by
  by_cases h : early = 0
  · by_cases hb : b ≤ g
    · by_cases he : e = 0 <;> simp [h,hb,he,Page.charge,Nat.not_lt.mpr hb] <;> grind
    · simp [h,hb,Nat.lt_of_not_le hb, Page.charge]
  · by_cases hb : b ≤ g <;> simp [h,hb,Page.charge] <;> grind

theorem childExact (k m r l t g : Nat) : child k m r l t g = Child.run k m r l t g := by
  simp only [child,childBase,childReject,resumeExact,Child.run]
  exact charges _ _ _ _ (Child.resume m r l t g)

abbrev Tokens := List Nat

def lengthFor (op : Nat) :=
  if op = 2039 then 5 else if op = 2040 then 6 else ReplayDict.lengthFor op

def width (k : Nat) := [3,7,7,1,1,4,3][k]?.getD 0

theorem widthBound (k : Nat) (h : k ≤ 6) : width k ≤ 7 := by
  have small : ∀ i : Fin 7, width i.val ≤ 7 := by decide
  exact small ⟨k,by omega⟩

def actionCheck (k m x t g : Nat) :=
  decide (k ≤ 6 ∧ x < width k ∧ m ≤ 2048 ∧ t ≤ 4 ∧ g ≤ 1200 ∧
    (k ≠ 3 ∨ m = 0 ∧ t < 3) ∧ (t ≠ 4 ∨ k = 2))

def childCheck (k m r l t g : Nat) :=
  decide (k < 2 ∧ m < 4096 ∧ r ≤ 5 ∧ l ≤ 300 ∧ t ≤ 6 ∧ g ≤ 600 ∧
    (k = 1 ∨ t ≠ 4 ∧ t ≠ 5))

def route (raw : Bool) (key op : Nat) (args : Tokens) : Option Tokens :=
  match op,args with
  | 2039,[k,m,x,t,g] =>
    if actionCheck k m x t g then
      some (tagged key (if raw then action k m x t g else Action.run k m x t g))
    else none
  | 2040,[k,m,r,l,t,g] =>
    if childCheck k m r l t g then
      some (tagged key (if raw then child k m r l t g else Child.run k m r l t g))
    else none
  | _,_ => ReplayDict.route raw key op args

theorem actionAdmission (k m x t g : Nat) :
    actionCheck k m x t g =
      !(k > 6 || x ≥ width k || m > 2048 || t > 4 || g > 1200 ||
        (k == 3 && (m != 0 || t ≥ 3)) || (t == 4 && k != 2)) := by
  apply Bool.eq_iff_iff.mpr
  simp [actionCheck]
  grind

theorem childAdmission (k m r l t g : Nat) :
    childCheck k m r l t g =
      !(k > 1 || m ≥ 4096 || r > 5 || l > 300 || t > 6 || g > 600 ||
        (k == 0 && (t == 4 || t == 5))) := by
  apply Bool.eq_iff_iff.mpr
  simp [childCheck]
  grind

theorem childWidth (m start t l g : Nat) (h : start ≤ g) (high : g ≤ 600) :
    let lim := common_childLimit m l (g-start)
    let spent := common_childSpent lim t
    lim+1 < 65536 ∧ spent < 65536 ∧ start+common_childCharge lim spent+5 < 65536 := by
  simp only [childLimit,childSpent,childCharge]
  have bound := Child.bound m l (g-start)
  unfold Child.spent Child.debit
  grind

theorem actionWidth (k m x : Nat) :
    26 + (Action.costs k m x).sum ≤ 756 := by
  unfold Action.costs
  split <;> split <;> simp <;> try split <;> decide

theorem routeExact : route true = route false := by
  funext key op args
  unfold route
  split
  · split
    · rename_i h
      simp only [actionCheck,decide_eq_true_eq] at h
      have bound := widthBound _ h.1
      simp [actionExact _ _ _ _ _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h.2.1 bound))]
    · rfl
  · simp [childExact]
  · rw [ReplayDict.routeExact]
end ReplayEffects
#print axioms ReplayEffects.actionExact
#print axioms ReplayEffects.payload
#print axioms ReplayEffects.sliceBound
#print axioms ReplayEffects.twoBills
#print axioms ReplayEffects.resumeExact
#print axioms ReplayEffects.charges
#print axioms ReplayEffects.childExact
#print axioms ReplayEffects.widthBound
#print axioms ReplayEffects.actionAdmission
#print axioms ReplayEffects.childAdmission
#print axioms ReplayEffects.childWidth
#print axioms ReplayEffects.actionWidth
#print axioms ReplayEffects.routeExact
