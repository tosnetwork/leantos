-- Appended after the shared decisions by check/decision_map.py.
-- Compare the register loop with the network path, including completed rows before rejection.
section

open TransferPath Transfer
open DecisionMap (txMode txCost txStatus txProcess txDecision sendStatus backStatus)
namespace TransferDriver
def args (c : Config) (t : Registers) (e : Input) :=
  let p := prices c t.account
  let q := p.route (destinationReg t e)
  let cost := if t.md = 0 then p.msg.forward e.ext else 0
  let gas := if e.kind ≤ 1 then 0 else p.gas.fee e.used
  let due := (c.price (c.chain t.account)).rent.due e.storage e.seconds e.owed
  let fee := q.forward e.size
  TransferBody.process t.md e.kind (t.balances t.account) t.incoming cost due gas e.amount
    fee (q.first fee) q.cell e.size.cells (e.pay == 1) (e.ignore == 1)
def normalized (c : Config) (s : State) (e : Input) :=
  let p := prices c (self s)
  let q := p.route (dest s e)
  let m := msg s e
  let gas := if e.kind ≤ 1 then 0 else p.gas.fee e.used
  let fee := q.forward e.size
  TransferBody.process (txMode m) e.kind (s.bal (self s)) m.credit (txCost p m)
    (observation c s e).rent gas e.amount fee (q.first fee) q.cell e.size.cells
    (e.pay == 1) (e.ignore == 1)

theorem values (c : Config) (t : Registers) (s : State) (e : Input) (i : Nat)
    (g : represents i t s) (ok : pre c s e i) : args c t e = normalized c s e := by
  obtain ⟨live,_,_⟩ := guard _ _ _ _ ok
  obtain ⟨a,b⟩ := g.2.2.2.2.2 live
  have dst : destinationReg t e = dest s e := by simp [destinationReg,dest,b]
  have md : t.md = txMode (msg s e) := by
    rw [g.2.2.2.2.1]
    cases h : s.slot <;> simp [msg,h,txMode]
  have cr : t.incoming = (msg s e).credit := by
    rw [g.2.2.1]
    cases h : s.slot <;> simp [msg,h,Inbound.credit]
  have cost : (if t.md = 0 then (prices c (self s)).msg.forward e.ext else 0) =
      txCost (prices c (self s)) (msg s e) := by
    rw [md]
    cases h : s.slot <;> simp [msg,h,txMode,txCost]
    split <;> simp
  unfold args normalized
  dsimp only
  rw [g.1,dst,a,cr,cost,md]
  rfl
end TransferDriver

open TransferPath Transfer
open DecisionMap (txMode txCost txStatus txProcess txDecision sendStatus backStatus)
namespace TransferDriver

def check (c : Config) (t : Registers) (e : Input) (i : Nat) : Bool :=
  let own := c.price (c.chain t.account)
  let p := prices c t.account
  let q := p.route (destinationReg t e)
  let fee := q.forward e.size
  let cost := if t.md = 0 then p.msg.forward e.ext else 0
  let gas := if e.kind ≤ 1 then 0 else p.gas.fee e.used
  (i == 0 || t.md != 0) && shape e &&
    width [own.rent.bit,own.rent.cell] 63 && width [q.firstFrac] 16 && width [fee] 112 &&
    width [t.balances t.account,t.incoming,e.amount] 120 && decide (q.first fee ≤ fee) &&
    decide (t.md ≤ 2 ∧ e.kind ≤ 4) &&
    !(t.md == 0 && t.incoming != 0 || t.md > 0 && cost != 0 || e.kind == 1 && gas != 0)

theorem before (c : Config) (t : Registers) (s : State) (e : Input) (i : Nat)
    (g : represents i t s) : check c t e i = pre c s e i := by
  have eq : (i == 0 || t.md != 0) = (i == 0 || s.slot.isSome) := by
    apply Bool.eq_iff_iff.mpr
    simpa using available t s i g
  by_cases live : i = 0 ∨ s.slot.isSome
  · obtain ⟨a,b⟩ := g.2.2.2.2.2 live
    have dst : destinationReg t e = dest s e := by simp [destinationReg,dest,b]
    have md : t.md = txMode (msg s e) := by
      rw [g.2.2.2.2.1]
      cases h : s.slot <;> simp [msg,h,txMode]
    have cr : t.incoming = (msg s e).credit := by
      rw [g.2.2.1]
      cases h : s.slot <;> simp [msg,h,Inbound.credit]
    have cost : (if t.md = 0 then (prices c (self s)).msg.forward e.ext else 0) =
        txCost (prices c (self s)) (msg s e) := by
      rw [md]
      cases h : s.slot <;> simp [msg,h,txMode,txCost]
      split <;> simp
    unfold check pre
    dsimp only
    rw [eq,g.1,dst,a,cr,cost,md]
  · have no : (i == 0 || s.slot.isSome) = false := by
      apply Bool.eq_false_iff.mpr
      simpa using live
    simp only [check,pre,eq,no,Bool.false_and]
end TransferDriver

open TransferPath Transfer
open DecisionMap (txMode txCost txStatus txProcess txDecision sendStatus backStatus)
namespace TransferDriver

set_option maxHeartbeats 700000 in
theorem arguments (c : Config) (s : State) (e : Input) (k : e.kind ≤ 4) :
    normalized c s e = TransferOutcome.lower (prices c (self s)) (s.bal (self s)) (msg s e)
      (observation c s e) := by
  have h : e.kind = 0 ∨ e.kind = 1 ∨ e.kind = 2 ∨ e.kind = 3 ∨ e.kind = 4 := by omega
  rcases h with h|h|h|h|h <;> cases q : s.slot <;>
    simp [normalized,TransferOutcome.lower,observation,compute,msg,txMode,txCost,dest,origin,h,q]
  all_goals first
    | rfl
    | (rename_i m; guard_hyp m : Msg Bool; cases hb : m.bounce)
    | skip
  all_goals simp [TransferBody.process]

def pack (r : TransferOutcome.Result) : TransferPath.Tuple :=
  let (code,bal,owed,imp,rent,gas,charge,out,carry) := r
  ⟨code,bal,owed,imp,rent,gas,charge,out,carry⟩

theorem encoding (s : State) (r : Option (Outcome Bool)) :
    pack (TransferOutcome.observe (s.bal (self s)) r) = encode s r := by
  cases r with
  | none => rfl
  | some x =>
    rcases x with ⟨_,_,_,_,_,_,a,b,m⟩
    cases a <;> cases b <;> cases m <;> rfl

theorem call (c : Config) (t : Registers) (s : State) (e : Input) (i : Nat)
    (g : represents i t s) (ok : pre c s e i) :
    pack (args c t e) = encode s (result c s e) := by
  rw [values _ _ _ _ _ g ok, arguments _ _ _ (guard _ _ _ _ ok).2.1,
    TransferOutcome.process _ (self s),encoding]
  rfl
end TransferDriver

open TransferPath Transfer
open DecisionMap (txMode txCost txStatus txProcess txDecision sendStatus backStatus)
namespace TransferDriver

def store (t : Registers) (e : Input) (r : TransferPath.Tuple) : Registers :=
  if r.code = 0 then t else
    let booked := TransferBody.book t.collected t.carry r.cost r.rent r.gas r.action
    ⟨update t.balances t.account r.balance,destinationReg t e,t.account,
      booked.2,r.out,r.carry,TransferPath.mode r.code e⟩

theorem storeEq (t : Registers) (e : Input) (r : TransferPath.Tuple) : store t e r = write t e r := by
  simp [store,write,TransferBody.book,collect,Nat.add_assoc]

def emit (i : Nat) (t : Registers) (e : Input) (r : TransferPath.Tuple) : Line :=
  let fees := if r.code = 0 then 0 else
    (TransferBody.book t.collected t.carry r.cost r.rent r.gas r.action).1
  [i,r.code,t.account.toNat,r.balance,r.debt,r.cost,r.rent,r.gas,r.action,fees,
    (destinationReg t e).toNat,r.out,r.carry,flag r.code e,stack (store t e r)]

theorem step (c : Config) (t : Registers) (s : State) (e : Input) (i : Nat)
    (g : represents i t s) (ok : pre c s e i) :
    represents (i+1) (store t e (pack (args c t e))) (next s (result c s e)) := by
  rw [storeEq,call _ _ _ _ _ g ok]
  exact transfer _ _ _ _ _ g ok

theorem line (c : Config) (t : Registers) (s : State) (e : Input) (i : Nat)
    (g : represents i t s) (ok : pre c s e i) :
    emit i t e (pack (args c t e)) = output i s e (result c s e) := by
  obtain ⟨live,k,_⟩ := guard _ _ _ _ ok
  obtain ⟨a,b⟩ := g.2.2.2.2.2 live
  have dst : destinationReg t e = dest s e := by simp [destinationReg,dest,b]
  unfold emit
  rw [value _ _ _ (step _ _ _ _ _ g ok),call _ _ _ _ _ g ok,dst,a]
  cases h : result c s e with
  | none => rfl
  | some r =>
    have code := (routing c s e r k h).1
    simp [output,encode,code,TransferBody.book,Outcome.fees,Nat.add_assoc]

def execute (c : Config) : Nat → Registers → List Input → Registers × List Line
  | _,t,[] => (t,[])
  | i,t,e::xs =>
    let r := pack (args c t e)
    let tail := execute c (i+1) (store t e r) xs
    (tail.1,emit i t e r :: tail.2)

theorem path (c : Config) (t : Registers) (s : State) (i initial : Nat) (xs : List Input)
    (g : represents i t s) (ok : checks c initial i s xs) :
    represents (i+xs.length) (execute c i t xs).1 (follow c s xs) ∧
    (execute c i t xs).2 = rows c i s xs := by
  induction xs generalizing t s i with
  | nil => exact ⟨g,rfl⟩
  | cons e xs ih =>
    rw [checks,Bool.and_eq_true] at ok
    have p : pre c s e i := by
      have v := ok.1
      simp only [valid,Bool.and_eq_true] at v
      exact v.1.1
    obtain ⟨reg,lines⟩ := ih _ _ _ (step _ _ _ _ _ g p) ok.2
    rw [List.length_cons,show i+(xs.length+1) = i+1+xs.length by omega]
    refine ⟨reg,?_⟩
    simp only [execute,rows,line _ _ _ _ _ g p,lines]
end TransferDriver

open TransferPath Transfer
open DecisionMap (txMode txCost txStatus txProcess txDecision sendStatus backStatus)
namespace TransferDriver
def bookCheck (t : Registers) (r : TransferPath.Tuple) : Bool :=
  if r.code = 0 then true else width [t.collected,t.carry,r.cost,r.rent,r.gas,r.action] 124

theorem collected (c : Config) (t : Registers) (s : State) (e : Input) (i : Nat)
    (g : represents i t s) (ok : pre c s e i) :
    bookCheck t (pack (args c t e)) = bookOK s (result c s e) := by
  rw [call _ _ _ _ _ g ok]
  cases h : result c s e with
  | none => rfl
  | some r =>
    have code := (routing c s e r (guard _ _ _ _ ok).2.1 h).1
    simp [bookCheck,bookOK,encode,code,g.2.1,g.2.2.2.1]

def checked (c : Config) (initial : Nat) : Nat → Registers → List Input → Reply
  | _,_,[] => (true,[])
  | i,t,e::xs =>
    if check c t e i then
      let r := pack (args c t e)
      let u := store t e r
      if bookCheck t r && decide (stack u = initial) then
        let more := checked c initial (i+1) u xs
        (more.1,emit i t e r :: more.2)
      else (false,[])
    else (false,[])

theorem aligned (c : Config) (initial i : Nat) (t : Registers) (s : State) (xs : List Input)
    (g : represents i t s) (suffix : Line) :
    checked c initial i t xs = loop c initial xs.length i s (xs.flatMap fields ++ suffix) := by
  induction xs generalizing t i s with
  | nil => rfl
  | cons e xs ih =>
    rw [checked,before _ _ _ _ _ g,List.length_cons,List.flatMap_cons,List.append_assoc,one]
    by_cases h : pre c s e i
    · have nextReg := step _ _ _ _ _ g h
      simp only [h,ite_true,collected _ _ _ _ _ g h,value _ _ _ nextReg,valid,Bool.true_and,
        ih _ _ _ nextReg,line _ _ _ _ _ g h]
    · simp [valid,h]

theorem initialPath (c : Config) (l r : Nat) (xs : List Input) (suffix : Line) :
    checked c (l+r) 0 ⟨(init l r).bal,false,false,0,0,0,0⟩ xs =
      loop c (l+r) xs.length 0 (init l r) (xs.flatMap fields ++ suffix) :=
  aligned _ _ _ _ _ _ (start l r) _
end TransferDriver

open TransferPath Transfer
open DecisionMap (txMode txCost txStatus txProcess txDecision sendStatus backStatus)
namespace TransferDriver

def live (c : Config) (initial : Nat) : Nat → Nat → Registers → Line → Reply
  | 0,_,_,_ => (true,[])
  | n+1,i,t,ec::eb::rc::rb::secs::owed::kind::used::dst::amount::bounce::pay::ignore::cells::bits::xs =>
    let e : Input := ⟨⟨ec,eb⟩,⟨rc,rb⟩,secs,owed,kind,used,dst,amount,bounce,pay,ignore,⟨cells,bits⟩⟩
    if check c t e i then
      let r := pack (args c t e)
      let u := store t e r
      if bookCheck t r && decide (stack u = initial) then
        let more := live c initial n (i+1) u xs
        (more.1,emit i t e r :: more.2)
      else (false,[])
    else (false,[])
  | _+1,_,_,_ => (false,[])

theorem words (c : Config) (initial n i : Nat) (t : Registers) (s : State) (xs : Line)
    (g : represents i t s) :
    live c initial n i t xs = loop c initial n i s xs := by
  induction n generalizing i t s xs with
  | zero => rfl
  | succ n ih =>
    rcases xs with _|⟨ec,xs⟩
    · rfl
    rcases xs with _|⟨eb,xs⟩
    · rfl
    rcases xs with _|⟨rc,xs⟩
    · rfl
    rcases xs with _|⟨rb,xs⟩
    · rfl
    rcases xs with _|⟨secs,xs⟩
    · rfl
    rcases xs with _|⟨owed,xs⟩
    · rfl
    rcases xs with _|⟨kind,xs⟩
    · rfl
    rcases xs with _|⟨used,xs⟩
    · rfl
    rcases xs with _|⟨dst,xs⟩
    · rfl
    rcases xs with _|⟨amount,xs⟩
    · rfl
    rcases xs with _|⟨bounce,xs⟩
    · rfl
    rcases xs with _|⟨pay,xs⟩
    · rfl
    rcases xs with _|⟨ignore,xs⟩
    · rfl
    rcases xs with _|⟨cells,xs⟩
    · rfl
    rcases xs with _|⟨bits,xs⟩
    · rfl
    rw [live,loop]
    generalize (Input.mk ⟨ec,eb⟩ ⟨rc,rb⟩ secs owed kind used dst amount bounce pay ignore ⟨cells,bits⟩) = e
    by_cases h : pre c s e i
    · have nextReg := step _ _ _ _ _ g h
      simp only [before _ _ _ _ _ g,h,ite_true,collected _ _ _ _ _ g h,value _ _ _ nextReg,
        valid,Bool.true_and,ih _ _ _ _ nextReg,line _ _ _ _ _ g h]
    · simp [before _ _ _ _ _ g,valid,h]

def command (xs : Line) : Reply :=
  match tariff (xs.take 9),tariff ((xs.drop 9).take 9),xs.drop 18 with
  | some a,some b,x::y::left::right::steps::tail =>
    if width (xs.take 18) 64 && width [x,y] 1 && decide (left + right < 2^128) then
      live (config a b x y) (left+right) steps 0 ⟨(init left right).bal,false,false,0,0,0,0⟩ tail
    else (false,[])
  | _,_,_ => (false,[])

theorem driver (xs : Line) : command xs = drive xs := by
  unfold command drive
  generalize tariff (xs.take 9) = a
  generalize tariff ((xs.drop 9).take 9) = b
  generalize xs.drop 18 = tail
  rcases a with _|a <;> try rfl
  rcases b with _|b <;> try rfl
  rcases tail with _|⟨x,_|⟨y,_|⟨l,_|⟨r,_|⟨steps,tail⟩⟩⟩⟩⟩ <;> try rfl
  simp only
  split
  · exact words (config a b x y) (l+r) steps 0 _ _ tail (start l r)
  · rfl
end TransferDriver

namespace TransferDriver

theorem commandPath (a b : Tariff) (x y l r : Nat) (xs : List Input)
    (ok : allowed a b x y l r)
    (h : checks (config a b x y) (l+r) 0 (init l r) xs)
    (sane : ∀ i, (prices (config a b x y) i).Sane) (tail : Line) :
    let c := config a b x y
    let z := follow c (init l r) xs
    let exec := execute c 0 ⟨(init l r).bal,false,false,0,0,0,0⟩ xs
    command (header a b x y l r xs.length ++ (xs.flatMap fields ++ tail)) = (true,exec.2) ∧
      represents xs.length exec.1 z ∧
      Net.Path (prices c) members (net (init l r)) (net z) ∧
      stack exec.1 = l + r := by
  obtain ⟨rowsEq, reach⟩ := TransferPath.complete a b x y l r xs ok h tail
  obtain ⟨reg, lines⟩ := path _ _ _ _ _ _ (start l r) h
  rw [Nat.zero_add] at reg
  have cost := reach.conserves sane (by decide)
  rw [← network, ← network] at cost
  refine ⟨?_,reg,reach,?_⟩
  · rw [driver,lines,rowsEq]
  · rw [value _ _ _ reg,cost]
    simp [total,init,heldBy]
end TransferDriver
end

#print axioms TransferDriver.values
#print axioms TransferDriver.before
#print axioms TransferDriver.arguments
#print axioms TransferDriver.encoding
#print axioms TransferDriver.call
#print axioms TransferDriver.storeEq
#print axioms TransferDriver.step
#print axioms TransferDriver.line
#print axioms TransferDriver.path
#print axioms TransferDriver.collected
#print axioms TransferDriver.aligned
#print axioms TransferDriver.initialPath
#print axioms TransferDriver.words
#print axioms TransferDriver.driver
#print axioms TransferDriver.commandPath
