-- Appended after the shared decisions by check/decision_map.py.
-- Two accounts share a single in-flight message. Status zero preserves the previous state.
section

open Transfer
open DecisionMap (txMode txCost txStatus txProcess txDecision sendStatus backStatus)
namespace TransferPath

structure Tariff where
  msg : MsgPrices
  gas : GasPrices
  rent : RentPrices
structure Config where
  price : Bool → Tariff
  chain : Bool → Bool
def prices (c : Config) (a : Bool) : Prices Bool :=
  let own := c.price (c.chain a)
  ⟨own.msg,fun d => (c.price (c.chain a || c.chain d)).msg,own.gas⟩

structure State where
  bal : Bool → Nat
  slot : Option (Msg Bool)
  pool : Nat

structure Input where
  ext : Size
  storage : Size
  seconds : Nat
  owed : Nat
  kind : Nat
  used : Nat
  dst : Nat
  amount : Nat
  bounce : Nat
  pay : Nat
  ignore : Nat
  size : Size

abbrev Line := List Nat
def self (s : State) := (s.slot.map Msg.dst).getD false
def origin (s : State) := (s.slot.map Msg.src).getD false
def dest (s : State) (e : Input) := if e.kind = 4 then e.dst == 1 else origin s
def msg (s : State) (e : Input) : Inbound Bool :=
  match s.slot with
  | none => .external e.ext
  | some m => .internal m
def arrived (s : State) := (s.slot.map Msg.fwdFee).getD 0
def compute (e : Input) : Compute Bool :=
  match e.kind with
  | 0 => .refused
  | 1 => .skipped
  | 2 => .failed e.used
  | 3 => .done e.used none
  | _ => .done e.used (some ⟨e.dst == 1,e.amount,e.bounce == 1,e.pay == 1,e.ignore == 1,e.size⟩)
def observation (c : Config) (s : State) (e : Input) : Observed Bool :=
  ⟨(c.price (c.chain (self s))).rent.due e.storage e.seconds e.owed,compute e,e.size⟩
def result (c : Config) (s : State) (e : Input) :=
  run (prices c (self s)) (self s) (s.bal (self s)) (msg s e) (observation c s e)

def net (s : State) : Net Bool := ⟨s.bal,s.slot.toList,s.pool⟩
def total (s : State) := s.bal false + s.bal true + heldBy s.slot + s.pool
def commit (s : State) (r : Outcome Bool) : State :=
  ⟨update s.bal (self s) r.balance,r.out,s.pool + r.fees + arrived s⟩
def next (s : State) : Option (Outcome Bool) → State
  | none => s
  | some r => commit s r
def members := [false,true]

theorem both (c : Config) (a b : Bool) :
    (prices c a).route b = (c.price (c.chain a || c.chain b)).msg := rfl

theorem network (s : State) : total s = (net s).total members := by
  cases s with
  | mk b q p => cases q <;> simp [net,total,members,Net.total,heldBy]

theorem accepted (c : Config) (s : State) (e : Input) (r : Outcome Bool)
    (h : result c s e = some r) :
    Net.Step (prices c) members (net s) (net (commit s r)) := by
  have eq : net (commit s r) = (net s).apply (self s) r [] (arrived s) := by
    simp [net,commit,Net.apply,Nat.add_right_comm]
  rw [eq]
  cases s with
  | mk b q p =>
    cases q with
    | none => exact .external (o := observation c _ e) (size := e.ext) (by simp [self,members]) h
    | some m =>
      have mem : m.dst ∈ members := by cases h : m.dst <;> decide
      exact .deliver (m := m) (before := []) (after := []) (o := observation c _ e) mem rfl h

theorem path (c : Config) (a s : State) (e : Input)
    (h : Net.Path (prices c) members (net a) (net s)) :
    Net.Path (prices c) members (net a) (net (next s (result c s e))) := by
  cases he : result c s e with
  | none => exact h
  | some r => exact .step h (accepted c s e r he)

theorem conserved (c : Config) (s : State) (e : Input) (hp : ∀ i, (prices c i).Sane) :
    total (next s (result c s e)) = total s := by
  rw [network,network s]
  exact (path c s s e (.refl _)).conserves hp (by decide)

theorem retry (s : State) : next s none = s := rfl
theorem slot (s : State) (r : Outcome Bool) :
    (commit s r).slot = r.out ∧
    (commit s r).pool = s.pool + arrived s + r.fees ∧
    (commit s r).bal (self s) = r.balance ∧
    (commit s r).bal (!(self s)) = s.bal (!(self s)) := by
  cases h : self s <;> simp [commit,update,h,Nat.add_right_comm]

def hasSlot (code : Nat) := code = 1 ∨ code = 4
def normal (code : Nat) (r : Outcome Bool) (src dst : Bool) (bounce : Bool) :=
  code ≠ 0 ∧ (r.out.isSome = true ↔ hasSlot code) ∧
    ∀ m, r.out = some m →
      m.src = src ∧ m.dst = dst ∧ m.bounce = (code == 1 && bounce) ∧ m.bounced = (code == 4)

theorem forward (p : Prices Bool) (a : Bool) (b : Nat) (s : Send Bool) (d i x g : Nat) :
    let r := send p a b s
    let o : Outcome Bool := ⟨r.1,d,i,x,g,r.2.1,r.2.2.1,.none,r.2.2.2⟩
    normal (txStatus (some o)) o a s.dst s.bounce := by
  cases ig : s.ignoreErrors <;> cases pay : s.payFees <;> simp only [send,ig,pay,ite_true,Bool.false_eq_true,ite_false] <;> split <;>
    simp [normal,hasSlot,txStatus,sendStatus]

theorem back (p : Prices Bool) (a : Bool) (b rem g : Nat) (m : Msg Bool) (size : Size)
    (d i x : Nat) (flag : Bool) :
    let r := sendBack p a b rem g m size
    let o : Outcome Bool := ⟨r.1,d,i,x,g,r.2.1,.none,r.2.2.1,r.2.2.2⟩
    normal (txStatus (some o)) o a m.src flag := by
  simp only [sendBack]
  split <;> simp [normal,hasSlot,txStatus,backStatus]

def toAddr (msg : Inbound Bool) (o : Observed Bool) :=
  match o.compute with
  | .done _ (some m) => m.dst
  | _ => match msg with
    | .external _ => false
    | .internal m => m.src

theorem wiring (p : Prices Bool) (a : Bool) (b : Nat) (m : Inbound Bool) (o : Observed Bool)
    (r : Outcome Bool) (flag : Bool)
    (hb : ∀ u t, o.compute = .done u (some t) → t.bounce = flag)
    (h : run p a b m o = some r) :
    normal (txStatus (some r)) r a (toAddr m o) flag := by
  cases o with
  | mk rent comp sz =>
    unfold run at h
    cases hf : fund p b rent m with
    | none => simp [hf] at h
    | some z =>
      cases comp with
      | refused => simp [hf] at h
      | done u send =>
        cases send with
        | none =>
          simp [hf] at h
          rw [← h.2]
          simp [normal,hasSlot,txStatus,backStatus]
        | some t =>
          have hm := hb u t rfl
          simp [hf] at h
          rw [← h.2,← hm]
          exact forward ..
      | skipped =>
        cases m with
        | external => simp [hf] at h
        | internal x =>
          cases hz : x.bounce <;> simp [hf,hz] at h <;> subst r
          · simp [normal,hasSlot,txStatus,backStatus]
          · exact back ..
      | failed g =>
        cases m with
        | external =>
          simp [hf] at h
          rw [← h.2]
          simp [normal,hasSlot,txStatus,backStatus]
        | internal x =>
          cases hz : x.bounce <;> simp [hf,hz] at h <;> rw [← h.2]
          · simp [normal,hasSlot,txStatus,backStatus]
          · exact back ..
end TransferPath

open Transfer
open DecisionMap (txMode txCost txStatus txProcess txDecision sendStatus backStatus)
namespace TransferPath

theorem status (c : Config) (s : State) (e : Input) :
    txStatus (result c s e) = txDecision (prices c (self s)) (s.bal (self s))
      (msg s e) (observation c s e) := txProcess ..

theorem destination (c : Config) (s : State) (e : Input) (k : e.kind ≤ 4) :
    toAddr (msg s e) (observation c s e) = dest s e := by
  have h : e.kind = 0 ∨ e.kind = 1 ∨ e.kind = 2 ∨ e.kind = 3 ∨ e.kind = 4 := by omega
  rcases h with h|h|h|h|h <;> cases q : s.slot <;>
    simp [toAddr,msg,observation,compute,dest,origin,h,q]

theorem routing (c : Config) (s : State) (e : Input) (r : Outcome Bool)
    (k : e.kind ≤ 4) (h : result c s e = some r) :
    normal (txStatus (some r)) r (self s) (dest s e) (e.bounce == 1) := by
  rw [← destination c s e k]
  apply wiring _ _ _ _ _ _ _ _ h
  intro u t he
  simp only [observation,compute] at he
  split at he <;> simp_all
  rw [← he.2]

def flag (status : Nat) (e : Input) := if status = 1 then e.bounce else 0
def mode (t : Nat) (e : Input) := if t = 1 ∨ t = 4 then
    if flag t e = 1 then 1 else 2 else 0

theorem deliver (c : Config) (s : State) (e : Input) (r : Outcome Bool)
    (k : e.kind ≤ 4) (h : result c s e = some r) (m : Msg Bool) (out : r.out = some m) :
    self (commit s r) = dest s e ∧ origin (commit s r) = self s ∧
    arrived (commit s r) = m.fwdFee ∧
    txMode (msg (commit s r) e) = mode (txStatus (some r)) e ∧
    (m.bounced = true ↔ txStatus (some r) = 4) := by
  obtain ⟨_,has,info⟩ := routing c s e r k h
  obtain ⟨a,d,b,f⟩ := info m out
  have cases' := has.mp (by simp [out])
  rcases cases' with low | low <;>
    simp [self,origin,arrived,commit,out,a,d,b,f,low,msg,mode,flag,txMode] <;> rfl

theorem settled (c : Config) (s : State) (e : Input) (r : Outcome Bool)
    (k : e.kind ≤ 4) (h : result c s e = some r) (out : r.out = none) :
    mode (txStatus (some r)) e = 0 := by
  have t := (routing c s e r k h).2.1
  unfold hasSlot at t
  simp [mode, ← t,out]

theorem forwardBound (p : MsgPrices) (s : Size)
    (hl : p.lump < 2^64) (hb : p.bit < 2^64) (hc : p.cell < 2^64)
    (hn : s.cells < 2^32) (hm : s.bits < 2^32) :
    p.forward s < 2^112 := by
  have a := Nat.mul_le_mul (Nat.le_of_lt hb) (Nat.le_of_lt hm)
  have d := Nat.mul_le_mul (Nat.le_of_lt hc) (Nat.le_of_lt hn)
  rw [MsgPrices.forward,shiftUp]
  omega
end TransferPath
namespace TransferPath
theorem flags (e : Input) : flag 1 e = e.bounce ∧ flag 4 e = 0 ∧ mode 4 e = 2 ∧ mode 0 e = 0 := by
  exact ⟨rfl,rfl,rfl,rfl⟩
end TransferPath

open Transfer
open DecisionMap (txMode txCost txStatus txProcess txDecision sendStatus backStatus)
namespace TransferPath
abbrev Reply := Bool × List Line
def width (xs : Line) (n : Nat) := xs.all fun x => decide (x < 2^n)
def fields (e : Input) :=
  [e.ext.cells,e.ext.bits,e.storage.cells,e.storage.bits,e.seconds,e.owed,e.kind,
    e.used,e.dst,e.amount,e.bounce,e.pay,e.ignore,e.size.cells,e.size.bits]
def shape (e : Input) :=
  width [e.ext.cells,e.ext.bits,e.storage.cells,e.storage.bits,e.seconds,e.size.cells,e.size.bits] 32 &&
  width [e.owed,e.used] 64 && width [e.dst,e.bounce,e.pay,e.ignore] 1

def pre (c : Config) (s : State) (e : Input) (i : Nat) : Bool :=
  let own := c.price (c.chain (self s))
  let p := prices c (self s)
  let q := p.route (dest s e)
  let fee := q.forward e.size
  let m := msg s e
  let md := txMode m
  let cost := txCost p m
  let gas := if e.kind ≤ 1 then 0 else p.gas.fee e.used
  (i == 0 || s.slot.isSome) && shape e &&
    width [own.rent.bit,own.rent.cell] 63 && width [q.firstFrac] 16 && width [fee] 112 &&
    width [s.bal (self s),m.credit,e.amount] 120 && decide (q.first fee ≤ fee) &&
    decide (md ≤ 2 ∧ e.kind ≤ 4) &&
    !(md == 0 && m.credit != 0 || md > 0 && cost != 0 || e.kind == 1 && gas != 0)

def bookOK (s : State) : Option (Outcome Bool) → Bool
  | none => true
  | some r => width [s.pool,arrived s,r.importFee,r.rentFee,r.gasFee,r.sendFee] 124

def output (i : Nat) (s : State) (e : Input) (r : Option (Outcome Bool)) : Line :=
  let status := txStatus r
  let o := r.getD ⟨s.bal (self s),0,0,0,0,0,.none,.none,none⟩
  let out := (o.out.map Msg.value).getD 0
  let carry := (o.out.map Msg.fwdFee).getD 0
  [i,status,(self s).toNat,o.balance,o.owed,o.importFee,o.rentFee,o.gasFee,o.sendFee,o.fees,(dest s e).toNat,out,carry,flag status e,total (next s r)]

def valid (c : Config) (initial i : Nat) (s : State) (e : Input) : Bool :=
  let r := result c s e
  pre c s e i && bookOK s r && decide (total (next s r) = initial)

def loop (c : Config) (initial : Nat) : Nat → Nat → State → Line → Reply
  | 0,_,_,_ => (true,[])
  | n+1,i,s,ec::eb::rc::rb::secs::owed::kind::used::dst::amount::bounce::pay::ignore::cells::bits::xs =>
    let e : Input := ⟨⟨ec,eb⟩,⟨rc,rb⟩,secs,owed,kind,used,dst,amount,bounce,pay,ignore,⟨cells,bits⟩⟩
    if valid c initial i s e then
      let r := result c s e
      let tail := loop c initial n (i+1) (next s r) xs
      (tail.1,output i s e r :: tail.2)
    else (false,[])
  | _+1,_,_,_ => (false,[])

def tariff : Line → Option Tariff
  | [l,b,c,f,t,p,u,x,y] => some ⟨⟨l,b,c,f⟩,⟨t,p,u⟩,⟨x,y⟩⟩
  | _ => none

def drive (xs : Line) : Reply :=
  match tariff (xs.take 9),tariff ((xs.drop 9).take 9),xs.drop 18 with
  | some a,some b,x::y::left::right::steps::tail =>
    if width (xs.take 18) 64 && width [x,y] 1 && decide (left + right < 2^128) then
      let c : Config := ⟨fun z => if z then b else a,fun z => (if z then y else x) == 1⟩
      let s : State := ⟨fun z => if z then right else left,none,0⟩
      loop c (left+right) steps 0 s tail
    else (false,[])
  | _,_,_ => (false,[])

theorem guard (c : Config) (s : State) (e : Input) (i : Nat) (h : pre c s e i) :
    (i = 0 ∨ s.slot.isSome) ∧ e.kind ≤ 4 ∧ shape e ∧
    s.bal (self s) < 2^120 ∧ (msg s e).credit < 2^120 ∧ e.amount < 2^120 := by
  simp only [pre,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,_⟩,_⟩,_⟩,w⟩,_⟩,k⟩,_⟩ := h
  simp [width] at w
  exact ⟨a,(of_decide_eq_true k).2,b,w⟩

theorem bookBound (s : State) (r : Outcome Bool) (h : bookOK s (some r)) :
    s.pool + arrived s + r.fees < 2^128 := by
  simp [bookOK,width] at h
  unfold Outcome.fees
  omega

theorem refused (i : Nat) (s : State) (e : Input) :
    output i s e none =
      [i,0,(self s).toNat,s.bal (self s),0,0,0,0,0,0,(dest s e).toNat,0,0,0,total s] := rfl

theorem printed (i : Nat) (s : State) (e : Input) (o : Outcome Bool) :
    output i s e (some o) =
      [i,txStatus (some o),(self s).toNat,o.balance,o.owed,o.importFee,o.rentFee,
        o.gasFee,o.sendFee,o.fees,(dest s e).toNat,(o.out.map Msg.value).getD 0,
        (o.out.map Msg.fwdFee).getD 0,flag (txStatus (some o)) e,total (commit s o)] := rfl

theorem one (c : Config) (initial i n : Nat) (s : State) (e : Input) (tail : Line) :
    loop c initial (n+1) i s (fields e ++ tail) =
      if valid c initial i s e then
        let r := result c s e
        let t := loop c initial n (i+1) (next s r) tail
        (t.1,output i s e r :: t.2)
      else (false,[]) := by rfl

def follow (c : Config) (s : State) (xs : List Input) :=
  xs.foldl (fun t e => next t (result c t e)) s
def checks (c : Config) (initial : Nat) : Nat → State → List Input → Bool
  | _,_,[] => true
  | i,s,e::xs => valid c initial i s e && checks c initial (i+1) (next s (result c s e)) xs
def rows (c : Config) : Nat → State → List Input → List Line
  | _,_,[] => []
  | i,s,e::xs => output i s e (result c s e) :: rows c (i+1) (next s (result c s e)) xs

theorem reachable (c : Config) (a s : State) (xs : List Input)
    (h : Net.Path (prices c) members (net a) (net s)) :
    Net.Path (prices c) members (net a) (net (follow c s xs)) := by
  induction xs generalizing s with
  | nil => exact h
  | cons e xs ih => exact ih _ (path c a s e h)

theorem stream (c : Config) (initial n i : Nat) (s : State) (xs : List Input)
    (h : checks c initial i s xs) (tail : Line) :
    loop c initial (n+xs.length) i s (xs.flatMap fields ++ tail) =
      let t := loop c initial n (i+xs.length) (follow c s xs) tail
      (t.1,rows c i s xs ++ t.2) := by
  induction xs generalizing i s with
  | nil => simp [follow,rows]
  | cons e xs ih =>
    rw [checks,Bool.and_eq_true] at h
    rw [List.length_cons,← Nat.add_assoc,List.flatMap_cons,List.append_assoc,one,ite_eq_left h.1]
    simp only [ih _ _ h.2,rows,follow,List.foldl_cons,List.cons_append,
      show i + 1 + xs.length = i + (xs.length+1) by omega]

def init (left right : Nat) : State := ⟨fun z => if z then right else left,none,0⟩
def config (a b : Tariff) (x y : Nat) : Config :=
  ⟨fun z => if z then b else a,fun z => (if z then y else x) == 1⟩
def data (a : Tariff) : Line :=
  [a.msg.lump,a.msg.bit,a.msg.cell,a.msg.firstFrac,a.gas.flatLimit,a.gas.flatPrice,
   a.gas.price,a.rent.bit,a.rent.cell]
def header (a b : Tariff) (x y l r n : Nat) :=
  data a ++ data b ++ [x,y,l,r,n]
def allowed (a b : Tariff) (x y l r : Nat) :=
  width (data a ++ data b) 64 && width [x,y] 1 && decide (l+r < 2^128)

theorem parse (a b : Tariff) (x y l r n : Nat) (tail : Line) :
    drive (header a b x y l r n ++ tail) =
      if allowed a b x y l r then loop (config a b x y) (l+r) n 0 (init l r) tail
      else (false,[]) := by rfl

theorem complete (a b : Tariff) (x y l r : Nat) (xs : List Input)
    (ok : allowed a b x y l r)
    (h : checks (config a b x y) (l+r) 0 (init l r) xs) (tail : Line) :
    drive (header a b x y l r xs.length ++ (xs.flatMap fields ++ tail)) =
      (true, rows (config a b x y) 0 (init l r) xs) ∧
    Net.Path (prices (config a b x y)) members (net (init l r))
      (net (follow (config a b x y) (init l r) xs)) := by
  refine ⟨?_, reachable _ _ _ _ (.refl _)⟩
  have z := stream _ _ 0 _ _ _ h tail
  rw [Nat.zero_add] at z
  rw [parse,ite_eq_left ok,z]
  simp [loop]

theorem stop (c : Config) (initial n i : Nat) (s : State) (xs : List Input)
    (h : checks c initial i s xs) (tail : Line)
    (bad : loop c initial n (i+xs.length) (follow c s xs) tail = (false,[])) :
    loop c initial (n+xs.length) i s (xs.flatMap fields ++ tail) = (false,rows c i s xs) := by
  rw [stream c initial n i s xs h tail,bad]
  simp

theorem noSlot (c : Config) (initial i n : Nat) (s : State) (e : Input) (tail : Line)
    (later : i ≠ 0) (empty : s.slot = none) :
    loop c initial (n+1) i s (fields e ++ tail) = (false,[]) := by
  simp [one,valid,pre,later,empty]

theorem short (c : Config) (initial i n : Nat) (s : State) (xs : Line) (h : xs.length < 15) :
    loop c initial (n+1) i s xs = (false,[]) := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | [_,_] => rfl
  | [_,_,_] => rfl
  | [_,_,_,_] => rfl
  | [_,_,_,_,_] => rfl
  | [_,_,_,_,_,_] => rfl
  | [_,_,_,_,_,_,_] => rfl
  | [_,_,_,_,_,_,_,_] => rfl
  | [_,_,_,_,_,_,_,_,_] => rfl
  | [_,_,_,_,_,_,_,_,_,_] => rfl
  | [_,_,_,_,_,_,_,_,_,_,_] => rfl
  | [_,_,_,_,_,_,_,_,_,_,_,_] => rfl
  | [_,_,_,_,_,_,_,_,_,_,_,_,_] => rfl
  | [_,_,_,_,_,_,_,_,_,_,_,_,_,_] => rfl
  | _::_::_::_::_::_::_::_::_::_::_::_::_::_::_::_ => simp at h;omega

theorem settledPath (c : Config) (l r : Nat) (xs : List Input)
    (hp : ∀ a, (prices c a).Sane)
    (empty : (follow c (init l r) xs).slot = none) :
    let z := follow c (init l r) xs
    l + r = z.bal false + z.bal true + z.pool := by
  have p := reachable c (init l r) (init l r) xs (.refl _)
  have eq := p.conserves hp (by decide)
  rw [← network, ← network, total, empty] at eq
  simpa [total,init,heldBy] using eq.symm

theorem resume (c : Config) (s : State) (xs ys : List Input) :
    follow c (follow c s xs) ys = follow c s (xs ++ ys) := by simp [follow]
end TransferPath

namespace TransferPath
theorem bookGuard (s : State) (o : Outcome Bool) :
    bookOK s (some o) =
      width [s.pool,arrived s,o.importFee,o.rentFee,o.gasFee,o.sendFee] 124 := by rfl

theorem reject (c : Config) (initial i n : Nat) (s : State) (e : Input) (tail : Line)
    (h : valid c initial i s e = false) :
    loop c initial (n+1) i s (fields e ++ tail) = (false,[]) := by simp [one,h]

theorem invariant (c : Config) (s : State) (e : Input) (initial i : Nat)
    (h : valid c initial i s e) :
    total (next s (result c s e)) = initial := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2
end TransferPath

open Transfer
open DecisionMap (txMode txCost txStatus txProcess txDecision sendStatus backStatus)
namespace TransferPath

structure Registers where
  balances : Bool → Nat
  account : Bool
  previous : Bool
  collected : Nat
  incoming : Nat
  carry : Nat
  md : Nat

structure Tuple where
  code : Nat
  balance : Nat
  debt : Nat
  cost : Nat
  rent : Nat
  gas : Nat
  action : Nat
  out : Nat
  carry : Nat

def encode (s : State) (r : Option (Outcome Bool)) : Tuple :=
  let o := r.getD ⟨s.bal (self s),0,0,0,0,0,.none,.none,none⟩
  ⟨txStatus r,o.balance,o.owed,o.importFee,o.rentFee,o.gasFee,o.sendFee,
    (o.out.map Msg.value).getD 0,(o.out.map Msg.fwdFee).getD 0⟩

def collect (r : Tuple) := r.cost + r.rent + r.gas + r.action
def destinationReg (t : Registers) (e : Input) :=
  if e.kind = 4 then e.dst == 1 else t.previous
def write (t : Registers) (e : Input) (r : Tuple) : Registers :=
  if r.code = 0 then t else
    ⟨update t.balances t.account r.balance,destinationReg t e,t.account,
      t.collected + collect r + t.carry,r.out,r.carry,mode r.code e⟩

def represents (i : Nat) (t : Registers) (s : State) :=
  t.balances = s.bal ∧ t.collected = s.pool ∧ t.incoming = (s.slot.map Msg.value).getD 0 ∧
  t.carry = arrived s ∧
  t.md = (match s.slot with | none => 0 | some m => if m.bounce then 1 else 2) ∧
  ((i = 0 ∨ s.slot.isSome) → t.account = self s ∧ t.previous = origin s)

theorem start (l r : Nat) :
    represents 0 ⟨(init l r).bal,false,false,0,0,0,0⟩ (init l r) :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem available (t : Registers) (s : State) (i : Nat) (g : represents i t s) :
    (i = 0 ∨ t.md ≠ 0) ↔ (i = 0 ∨ s.slot.isSome) := by
  rw [g.2.2.2.2.1]
  cases s.slot <;> simp
  split <;> simp

theorem transfer (c : Config) (t : Registers) (s : State) (e : Input) (i : Nat)
    (g : represents i t s) (ok : pre c s e i) :
    let r := result c s e
    represents (i+1) (write t e (encode s r)) (next s r) := by
  obtain ⟨live,k,_⟩ := guard _ _ _ _ ok
  obtain ⟨a,b⟩ := g.2.2.2.2.2 live
  have dst : destinationReg t e = dest s e := by simp [destinationReg,dest,b]
  cases h : result c s e with
  | none => exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,fun _ => ⟨a,b⟩⟩
  | some r =>
    have code := (routing c s e r k h).1
    simp only [write,encode,Option.getD_some,code,↓reduceIte,next,represents]
    refine ⟨by simp [commit,g.1,a],by simp [commit,collect,Outcome.fees,g.2.1,g.2.2.2.1],rfl,rfl,?_,?_⟩
    · cases o : r.out with
      | none => simp [commit,o,settled c s e r k h o]
      | some m =>
        have z := (deliver c s e r k h m o).2.2.2.1
        simpa [commit,o,msg,txMode] using z.symm
    · intro live'
      have hs : r.out.isSome := by simpa [commit] using live'
      cases o : r.out with
      | none => simp [o] at hs
      | some m =>
        have z := deliver c s e r k h m o
        exact ⟨dst.trans z.1.symm,a.trans z.2.1.symm⟩

def stack (t : Registers) := t.balances false + t.balances true + t.incoming + t.carry + t.collected

theorem value (t : Registers) (s : State) (i : Nat) (g : represents i t s) :
    stack t = total s := by
  unfold stack total
  rw [g.1,g.2.1,g.2.2.1,g.2.2.2.1]
  cases o : s.slot <;> simp [arrived,heldBy,o,Msg.held,Nat.add_assoc]
end TransferPath
end

#print axioms TransferPath.both
#print axioms TransferPath.network
#print axioms TransferPath.accepted
#print axioms TransferPath.path
#print axioms TransferPath.conserved
#print axioms TransferPath.retry
#print axioms TransferPath.slot
#print axioms TransferPath.forward
#print axioms TransferPath.back
#print axioms TransferPath.wiring
#print axioms TransferPath.status
#print axioms TransferPath.destination
#print axioms TransferPath.routing
#print axioms TransferPath.deliver
#print axioms TransferPath.settled
#print axioms TransferPath.forwardBound
#print axioms TransferPath.flags
#print axioms TransferPath.guard
#print axioms TransferPath.bookBound
#print axioms TransferPath.refused
#print axioms TransferPath.printed
#print axioms TransferPath.one
#print axioms TransferPath.reachable
#print axioms TransferPath.stream
#print axioms TransferPath.parse
#print axioms TransferPath.complete
#print axioms TransferPath.stop
#print axioms TransferPath.noSlot
#print axioms TransferPath.short
#print axioms TransferPath.settledPath
#print axioms TransferPath.resume
#print axioms TransferPath.bookGuard
#print axioms TransferPath.reject
#print axioms TransferPath.invariant
#print axioms TransferPath.start
#print axioms TransferPath.available
#print axioms TransferPath.transfer
#print axioms TransferPath.value
