
namespace ReplayCheckpoint
open Machine
open VMMap (checkpointSave checkpointPublish checkpointResume checkpointStatus nestedWidth nestedDispatch nestedExit nestedFinish creditLimit creditPay creditLeft creditSnapshot)

open ReplayState (tagged)
open Checkpoint (State Event Receipt)

def emit (code n : Nat) (s : State) (stack : List Nat) : Receipt :=
  (code,n,common_checkpointPublish code s.1.1 s.2.1 ::
    common_checkpointPublish code s.1.2 s.2.2 :: stack)

def step (s : State) (tag : Nat) : State :=
  let a := common_checkpointSave tag s.1.1 s.2.1
  let b := common_checkpointSave tag s.1.2 s.2.2
  let x := if tag = 1 ∨ tag = 3 then tag else s.1.1
  let y := if tag = 2 ∨ tag = 4 then tag else s.1.2
  ((x,y),(a,b))

def paidEvents (g code : Nat) (stack : List Nat) (used : Nat) (s : State) : List Event → Receipt
  | [] => emit code used s stack
  | (cost,tag)::rest =>
    let n := used+cost
    if n > g then emit 14 n s [n]
    else paidEvents g code stack n (step s tag) rest

theorem eventEq (g code used : Nat) (stack : List Nat) (s : State) (path : List Event) :
    paidEvents g code stack used s path = Checkpoint.exec g code stack used s path := by
  induction path generalizing used s with
  | nil => simp [paidEvents,emit,checkpointPublish,Checkpoint.exec,Checkpoint.finish]
  | cons e es ih =>
    obtain ⟨cost,tag⟩ := e
    simp only [paidEvents,emit,step,checkpointPublish,checkpointSave,ih,Checkpoint.exec,
      Checkpoint.finish,Checkpoint.advance]

theorem price (k : Nat) : common_flowPrice k = Flow.width k := by
  unfold common_flowPrice Flow.width
  grind

def path (m : Nat) (jump : Bool) (k : Nat) (tail : Bool) : List Event :=
  [(18,0),(26,1),(18,0),(26,2)] ++ (if m%2 = 1 then [(26,5)] else []) ++
  [(18,0),(18,0),(18,0),(common_flowPrice (if jump then 1 else 0),0),(26,3)] ++
  (if m ≥ 2 then [(26,5)] else []) ++ [(26,4)] ++
  (if k = 0 then [(common_gasFinish 0,0)] else if k = 3 then [(26,0),(50,0)]
    else [(common_flowPrice (k+1),0)]) ++
  (if common_checkpointResume jump k then
     (if tail then [(26,0),(50,0)] else [(18,0),(common_gasFinish 0,0)]) else [])

def checkpoint (m j k t g : Nat) : Receipt :=
  let resumed := common_checkpointResume (j == 1) k
  let code := common_checkpointStatus k resumed (t == 1)
  let stack := if code = 16 then [0] else if resumed then [7] else []
  paidEvents g code stack 0 ((0,0),(0,0)) (path m (j == 1) k (t == 1))

theorem checkpointExact (m j k t g : Nat) :
    checkpoint m j k t g = Checkpoint.run m j k t g := by
  simp only [checkpoint,path,price,eventEq,checkpointStatus,checkpointResume,Checkpoint.run,
    Checkpoint.program]
  rfl

def creditLoop (cap : Nat) (s : Credit.State) : List Nat → Credit.State × Bool
  | [] => (s,true)
  | op::ops =>
    let used := s.used+26
    let total := common_creditLimit op s.budget cap
    if common_creditPay used s.budget total then
      creditLoop cap ⟨total,common_creditLeft op s.credit,common_creditSnapshot op s.saved,used⟩ ops
    else ({s with used := used},false)

theorem creditLoopEq (cap : Nat) (s : Credit.State) (ops : List Nat) :
    creditLoop cap s ops = Credit.execute cap s ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [creditLoop,Credit.execute,creditLimit,creditPay,creditLeft,creditSnapshot,ih,
      Credit.allowed,Credit.update]
    rfl

theorem usedEq (cap : Nat) (s : Credit.State) (ops : List Nat)
    (ok : (Credit.execute cap s ops).2) :
    (Credit.execute cap s ops).1.used = s.used + ops.length * 26 := by
  induction ops generalizing s with
  | nil => simp [Credit.execute]
  | cons op ops ih =>
    by_cases pay : Credit.allowed cap s op
    · simp [Credit.execute,pay] at ok ⊢
      rw [ih _ ok]
      simp [Credit.update]
      omega
    · simp [Credit.execute,pay] at ok

def credit (a b t c m : Nat) : Receipt :=
  let (s,ok) := creditLoop m ⟨c,c,0,0⟩ [a,b]
  let n := s.used+26
  let total := if n ≤ s.budget then n + (if t = 1 then 50 else 5) else n
  if !ok then (14,s.used,[s.saved,s.credit,s.budget,s.used])
  else if total > s.budget then (14,total,[s.saved,s.credit,s.budget,total])
  else if t = 1 then (16,total,[s.saved,s.credit,s.budget,0])
  else (0,total,[1,s.credit,s.budget,78])

theorem creditExact (a b t c m : Nat) : credit a b t c m = Credit.run a b t c m := by
  have h := usedEq m ⟨c,c,0,0⟩ [a,b]
  simp only [credit,creditLoopEq,Credit.run,Credit.report]
  generalize Credit.execute m ⟨c,c,0,0⟩ [a,b] = result at *
  obtain ⟨s,ok⟩ := result
  cases ok <;> simp at h ⊢ <;> grind

def fees (code : Nat) := [if code = 0 then 18 else 26,common_nestedFinish code]

def down : Nat → List Nat
  | 0 => []
  | i+1 => [common_nestedWidth (i+1),18,26] ++ down i

def unfoldOne (t : Nested.Trace) (i h y : Nat) : Nested.Trace :=
  let route := common_nestedDispatch t.1 h
  let stack := if route = 0 then t.2.2 else if h = 0 then [0,t.1,2+2*i] else [0,t.1]
  let cost := t.2.1 ++ (if route = 0 then [] else fees h) ++
    (if route = 2 then [] else fees y)
  let out := if route ≠ 2 ∧ y = 0 then stack ++ [3+2*i] else stack
  (common_nestedExit t.1 h y,cost,out)

def expose (i : Nat) (t : Nested.Trace) : Nested.Trace :=
  (t.1,down i ++ t.2.1,if t.1 = 0 then t.2.2 else [0])

theorem unfoldEq (t : Nested.Trace) (i h y : Nat) :
    expose (i+1) (unfoldOne t i h y) =
      Nested.wrap (expose i t) ⟨i+1,h,y⟩ := by
  have a : 2*(i+1) = 2+2*i := by omega
  have b : 2+2*i+1 = 3+2*i := by omega
  by_cases c : t.1 = 0 <;> by_cases e : h = 0 <;> by_cases u : y = 0 <;>
    simp [expose,unfoldOne,fees,down,nestedDispatch,nestedExit,nestedFinish,nestedWidth,
      Nested.wrap,Nested.setup,Nested.dispatch,Nested.result,Nested.fees,a,b,c,e,u]

def unwind (mask : Nat) : Nat → Nested.Trace × Nat
  | 0 =>
    let code := if mask%2 = 0 then 0 else 11
    ((code,fees code,if code = 0 then [100,101,1] else [100,101]),mask/2)
  | i+1 =>
    let (t,bits) := unwind mask i
    let h := if bits%2 = 0 then 0 else 12+2*i
    let y := if bits%4 < 2 then 0 else 13+2*i
    (unfoldOne t i h y,bits/4)

theorem digits (m i : Nat) : (unwind m i).2 = m / 2^(2*i+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [unwind,ih,Nat.div_div_eq_div_mul]
    rw [show 2*(i+1)+1 = 2*i+1+2 by omega,Nat.pow_add 2 (2*i+1) 2]

theorem handlerBit (m i : Nat) :
    (if (unwind m i).2%2 = 0 then 0 else 12+2*i) = Nested.marker m (2*i+1) := by
  simp [digits,Nested.marker,Nat.testBit_eq_decide_div_mod_eq]
  split <;> split <;> omega

theorem tailBit (m i : Nat) :
    (if (unwind m i).2%4 < 2 then 0 else 13+2*i) = Nested.marker m (2*i+2) := by
  have eq : m / 2^(2*i+2) = m / 2^(2*i+1) / 2 := by
    rw [Nat.div_div_eq_div_mul,Nat.pow_succ 2 (2*i+1)]
  simp only [digits,Nested.marker,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,eq]
  split <;> split <;> omega

theorem unwindExact (m d : Nat) : expose d (unwind m d).1 = Nested.trace d m := by
  induction d with
  | zero =>
    by_cases bit : m%2 = 0
    · simp [expose,unwind,down,fees,common_nestedFinish,Nested.trace,Nested.marker,
        Nested.frames,Nested.chain,Nested.fees,Nested.finish,Nat.testBit_eq_decide_div_mod_eq,bit]
    · have one : m%2 = 1 := by omega
      simp [expose,unwind,down,fees,common_nestedFinish,Nested.trace,Nested.marker,
        Nested.frames,Nested.chain,Nested.fees,Nested.finish,Nat.testBit_eq_decide_div_mod_eq,one]
  | succ d ih =>
    simp only [unwind,handlerBit,tailBit,unfoldEq,ih,Nested.trace,Nested.frames,Nested.chain,
      List.range_succ,List.map_append,List.map_singleton,List.foldl_append,List.foldl_cons,List.foldl_nil]

def nested (d m g : Nat) : Receipt :=
  let t := (unwind m d).1
  let used := Page.charge g 0 (down d ++ t.2.1)
  if used > g then (14,used,[used]) else (t.1,used,if t.1 = 0 then t.2.2 else [0])

theorem nestedExact (d m g : Nat) : nested d m g = Nested.run d m g := by
  rw [Nested.run,← unwindExact]
  rfl

abbrev Tokens := List Nat
def lengthFor (op : Nat) :=
  if op = 2045 then 5 else if op = 2046 then 3 else if op = 2047 then 5 else ReplayBinding.lengthFor op

def checkpointCheck (m j k t g : Nat) :=
  decide (m < 4 ∧ j < 2 ∧ k < 4 ∧ t < 2 ∧ g ≤ 400)

def nestedCheck (d m g : Nat) :=
  decide (2 ≤ d ∧ d ≤ 4 ∧ g ≤ 1000 ∧ m < (if d = 2 then 32 else if d = 3 then 128 else 512))

def creditCheck (a b t c m : Nat) :=
  decide (a ≤ 10003 ∧ b ≤ 10003 ∧ t ≤ 1 ∧ 0 < c ∧ c ≤ m ∧ m ≤ 10000)

theorem checkpointAdmission (m j k t g : Nat) :
    checkpointCheck m j k t g = !(m ≥ 4 || j ≥ 2 || k ≥ 4 || t ≥ 2 || g > 400) := by
  apply Bool.eq_iff_iff.mpr
  simp [checkpointCheck,and_assoc]

theorem nestedAdmission (d m g : Nat) :
    nestedCheck d m g = !(d < 2 || d > 4 || m ≥ 2^(2*d+1) || g > 1000) := by
  apply Bool.eq_iff_iff.mpr
  by_cases ok : 2 ≤ d ∧ d ≤ 4
  · rcases (show d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl|rfl|rfl <;>
      simp [nestedCheck] <;> grind
  · simp [nestedCheck];omega

theorem creditAdmission (a b t c m : Nat) :
    creditCheck a b t c m = !(a > 10003 || b > 10003 || t > 1 || c = 0 || c > m || m > 10000) := by
  apply Bool.eq_iff_iff.mpr
  simp [creditCheck]
  omega

def route (raw : Bool) (key op : Nat) (args : Tokens) : Option Tokens :=
  match op,args with
  | 2045,[m,j,k,t,g] =>
    if checkpointCheck m j k t g then
      some (tagged key (if raw then checkpoint m j k t g else Checkpoint.run m j k t g))
    else none
  | 2046,[d,m,g] =>
    if nestedCheck d m g then
      some (tagged key (if raw then nested d m g else Nested.run d m g))
    else none
  | 2047,[a,b,t,c,m] =>
    if creditCheck a b t c m then
      some (tagged key (if raw then credit a b t c m else Credit.run a b t c m))
    else none
  | _,_ => ReplayBinding.route raw key op args

theorem routeExact : route true = route false := by
  funext key op args
  unfold route
  split
  · simp [checkpointExact]
  · simp [nestedExact]
  · simp [creditExact]
  · rw [ReplayBinding.routeExact]

structure Row where
  key : Nat
  op : Nat
  args : Tokens
  goodKey : key < 2^64
  known : 0 < lengthFor op
  width : args.length = lengthFor op

def Row.tokens (r : Row) := r.key::r.op::r.args
def Row.expected (r : Row) := route false r.key r.op r.args

def next (raw : Bool) (key op : Nat) (xs : Tokens) : Option (Tokens × Tokens) := do
  let n := lengthFor op
  guard (key < 2^64 ∧ n > 0 ∧ n ≤ xs.length)
  let out ← route raw key op (xs.take n)
  return (out,xs.drop n)

theorem boundary (r : Row) (suffix : Tokens) :
    next true r.key r.op (r.args ++ suffix) = r.expected.map (fun out => (out,suffix)) := by
  have ok : lengthFor r.op ≤ (r.args ++ suffix).length := by simp [r.width]
  simp only [next,guard,ok,r.goodKey,r.known,and_self,↓reduceIte]
  rw [routeExact,← r.width]
  simp [Row.expected]
  cases route false r.key r.op r.args <;> rfl

inductive End where
  | complete
  | refused
  | outside
  deriving DecidableEq,Repr
abbrev Report := End × List Tokens

def stream (raw : Bool) : Nat → Tokens → Report
  | _,[] => (.complete,[])
  | _,[_] => (.refused,[])
  | 0,_::_::_ => (.refused,[])
  | n+1,key::op::xs =>
    if lengthFor op = 0 then (.outside,[]) else
    match next raw key op xs with
    | none => (.refused,[])
    | some (out,rest) =>
      let t := stream raw n rest
      (t.1,out::t.2)

def expected : List Row → Report
  | [] => (.complete,[])
  | a::rs =>
    match a.expected with
    | none => (.refused,[])
    | some out =>
      let t := expected rs
      (t.1,out::t.2)

theorem mixed (rs : List Row) (fuel : Nat) (enough : rs.length ≤ fuel) :
    stream true fuel (rs.flatMap Row.tokens) = expected rs := by
  induction rs generalizing fuel with
  | nil => simp [stream,expected]
  | cons r rs ih =>
    cases fuel with
    | zero => simp at enough
    | succ n =>
      simp only [List.flatMap_cons,Row.tokens,List.cons_append,stream,Nat.ne_of_gt r.known,
        ↓reduceIte,boundary,expected]
      cases r.expected <;> simp [ih n (by simpa using enough)]

theorem allTokens (fuel : Nat) (xs : Tokens) :
    stream true fuel xs = stream false fuel xs := by
  induction fuel generalizing xs with
  | zero => cases xs with
    | nil => rfl
    | cons a ys => cases ys <;> rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons a ys =>
      cases ys with
      | nil => rfl
      | cons b zs =>
        have p : next true = next false := by unfold next;rw [routeExact]
        rw [stream,stream,p]
        simp only [ih]

theorem short (n k op : Nat) (xs : Tokens) (h : xs.length < lengthFor op) :
    stream true (n+1) (k::op::xs) = (.refused,[]) := by
  have ne : lengthFor op ≠ 0 := by omega
  have lt : ¬lengthFor op ≤ xs.length := by omega
  simp [stream,ne,next,guard,lt]
  rfl

theorem enoughFuel (rs : List Row) : rs.length ≤ (rs.flatMap Row.tokens).length := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have : 2 ≤ a.tokens.length := by simp [Row.tokens]
    omega

theorem retained (rs : List Row) (tail : Tokens) (fuel : Nat) (limit : rs.length ≤ fuel)
    (ok : (expected rs).1 = .complete) :
    stream true fuel (rs.flatMap Row.tokens ++ tail) =
      let follow := stream true (fuel-rs.length) tail
      (follow.1,(expected rs).2 ++ follow.2) := by
  induction rs generalizing fuel with
  | nil => simp [expected]
  | cons r rs ih =>
    cases fuel with
    | zero => simp at limit
    | succ n =>
      simp only [List.flatMap_cons,Row.tokens,List.cons_append,List.append_assoc,stream,
        Nat.ne_of_gt r.known,↓reduceIte,boundary,expected,List.length_cons,Nat.succ_sub_succ_eq_sub]
      cases h : r.expected <;> simp [expected,h] at ok
      simp only [Option.map_some]
      simp [ih n (by simpa using limit) ok]
-- Fix the framing shared by the two streams independently of their equality.
#guard (((List.range 15).map (2026 + ·) ++ [2045,2046,2047]).map lengthFor) ==
  [4,6,7,6,3,5,15,7,137,6,6,6,6,5,6,5,3,5]
#guard stream true 2 [23512,2028,2,4,6,8,2,44,4096,34989,2027,3,32,2,2,4,2000] =
  (.complete,[[23512,5,102,0],[34989,2,172,0]])
#guard stream true 2 [23512,2028,2,4,6,8,2,44,4096,34989,2027,3,32] =
  (.refused,[[23512,5,102,0]])
#guard stream true 1 [2^64,2046,4,65,45] = (.refused,[])
#guard stream true 1 [0,2041] = (.outside,[])
end ReplayCheckpoint
#print axioms ReplayCheckpoint.eventEq
#print axioms ReplayCheckpoint.price
#print axioms ReplayCheckpoint.checkpointExact
#print axioms ReplayCheckpoint.creditLoopEq
#print axioms ReplayCheckpoint.usedEq
#print axioms ReplayCheckpoint.creditExact
#print axioms ReplayCheckpoint.unfoldEq
#print axioms ReplayCheckpoint.digits
#print axioms ReplayCheckpoint.handlerBit
#print axioms ReplayCheckpoint.tailBit
#print axioms ReplayCheckpoint.unwindExact
#print axioms ReplayCheckpoint.nestedExact
#print axioms ReplayCheckpoint.checkpointAdmission
#print axioms ReplayCheckpoint.nestedAdmission
#print axioms ReplayCheckpoint.creditAdmission
#print axioms ReplayCheckpoint.routeExact
#print axioms ReplayCheckpoint.boundary
#print axioms ReplayCheckpoint.mixed
#print axioms ReplayCheckpoint.allTokens
#print axioms ReplayCheckpoint.short
#print axioms ReplayCheckpoint.enoughFuel
#print axioms ReplayCheckpoint.retained
