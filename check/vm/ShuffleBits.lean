import ShuffleProgram

namespace Machine.ShuffleBits
open ShuffleProgram

-- Read most significant bit first. Missing lookahead bits select a table
-- entry but never supply a missing operand to the instruction.
def octet (x : Nat) : List Bool :=
  [x.testBit 7,x.testBit 6,x.testBit 5,x.testBit 4,x.testBit 3,x.testBit 2,x.testBit 1,x.testBit 0]

def peek (bs : List Bool) :=
  ((bs.take 8).foldl (fun n b => 2*n + b.toNat) 0) * 2^(8-bs.length)

@[simp] theorem size (x : Nat) : (octet x).length = 8 := rfl

theorem exactByte : ∀ x : Fin 256, peek (octet x) = x.val := by decide +kernel

@[simp] theorem read (x : Nat) (xs : List Bool) (h : x < 256) :
    peek (octet x ++ xs) = x := by
  have e := exactByte ⟨x,h⟩
  simpa [peek,octet] using e

def wide (b : Nat) := b = 16 ∨ b = 17
instance (b : Nat) : Decidable (wide b) := by unfold wide; infer_instance

structure Event where
  fee : Nat
  action : Option Shuffle

def narrow (b : Nat) : Event := ⟨18,some (shuffle b)⟩
def extended (b a : Nat) : Event := ⟨26,(plan b a).bind List.head?⟩

inductive Word where
  | one (b : Fin 64) (h : ¬wide b)
  | two (b : Nat) (h : wide b) (a : Fin 256)

def wire : Word → List Bool
  | .one b _ => octet b
  | .two b _ a => octet b ++ octet a

def event : Word → Event
  | .one b _ => narrow b
  | .two b _ a => extended b a

def fetch (bs : List Bool) : Option (Event × List Bool) :=
  let b := peek bs
  if b ≥ 64 then none
  else if wide b then
    if bs.length < 16 then some (⟨26,none⟩,[])
    else some (extended b (peek (bs.drop 8)),bs.drop 16)
  else if bs.length < 8 then some (⟨18,none⟩,[])
  else some (narrow b,bs.drop 8)

theorem pull (w : Word) (xs : List Bool) :
    fetch (wire w ++ xs) = some (event w,xs) := by
  cases w with
  | one b h =>
    have a : b.val < 256 := by omega
    simp [fetch,wire,event,read _ xs a,h,show ¬b.val ≥ 64 by omega]
    rw [ite_eq_right (by omega)];rfl
  | two b h a =>
    have l : b < 64 := by unfold wide at h; omega
    have u : b < 256 := by omega
    simp [fetch,wire,event,read _ _ u,h,show ¬b ≥ 64 by omega]
    rw [ite_eq_right (by omega)]
    change some (extended b (peek (octet a ++ xs)),xs) = _
    rw [read _ xs a.isLt]

def scan : Nat → List Bool → Option (List Event)
  | 0, _ => none
  | _+1, [] => some []
  | k+1, b::bs => do
    let (e,rest) ← fetch (b::bs)
    return e :: (← scan k rest)

def pack (ws : List Word) := ws.flatMap wire

theorem step (k : Nat) (w : Word) (xs : List Bool) :
    scan (k+1) (wire w ++ xs) = (scan k xs).map (event w :: ·) := by
  have a := pull w xs
  have nz : wire w ++ xs ≠ [] := by cases w <;> simp [wire,octet]
  generalize wire w ++ xs = ys at *
  cases ys with
  | nil => contradiction
  | cons b bs => simp [scan,a]; cases scan k xs <;> rfl

theorem readPrefix (ws : List Word) (xs : List Bool) (k : Nat) :
    scan (k+ws.length) (pack ws ++ xs) = (scan k xs).map (ws.map event ++ ·) := by
  induction ws with
  | nil => simp [pack]
  | cons w ws ih =>
    simp only [pack,List.flatMap_cons,List.append_assoc,List.length_cons,← Nat.add_assoc,step]
    unfold pack at ih
    rw [ih]
    cases scan k xs <;> rfl

theorem complete (ws : List Word) (k : Nat) (enough : ws.length < k) :
    scan k (pack ws) = some (ws.map event) := by
  obtain ⟨n,e⟩ : ∃ n, k = n+1+ws.length := ⟨k-ws.length-1,by omega⟩
  simpa [e,scan] using readPrefix ws [] (n+1)

theorem missing (b : Nat) (h : wide b) (xs : List Bool) (short : xs.length < 8) :
    fetch (octet b ++ xs) = some (⟨26,none⟩,[]) := by
  have a : b < 64 := by unfold wide at h;omega
  simp [fetch,read _ xs (show b < 256 by omega),h,show ¬b ≥ 64 by omega,
    show 8+xs.length < 16 by omega]

theorem tiny (bs : List Bool) (short : bs.length < 8) (inside : peek bs < 64) :
    fetch bs = some (⟨if wide (peek bs) then 26 else 18,none⟩,[]) := by
  unfold fetch
  dsimp only
  split <;> first | omega | split <;> simp_all [show bs.length < 16 by omega]

def decodeBits (bs : List Bool) := scan (bs.length+1) bs

theorem bitLength (ws : List Word) : ws.length ≤ (pack ws).length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    unfold pack at *
    cases w <;> simp only [List.flatMap_cons,wire,List.length_cons,List.length_append,size] <;> omega

theorem program (ws : List Word) : decodeBits (pack ws) = some (ws.map event) :=
  complete ws _ (Nat.lt_succ_of_le (bitLength ws))

theorem truncated (ws : List Word) (bs : List Bool) (e : Event)
    (nz : bs ≠ []) (bad : fetch bs = some (e,[])) :
    decodeBits (pack ws ++ bs) = some (ws.map event ++ [e]) := by
  have le := bitLength ws
  obtain ⟨k,h⟩ : ∃ k, (pack ws ++ bs).length+1 = k+2+ws.length := by
    rw [List.length_append]
    have a : 0 < bs.length := by cases bs <;> simp_all
    exact ⟨(pack ws).length + bs.length - ws.length - 1, by omega⟩
  rw [decodeBits,h,readPrefix]
  cases bs with
  | nil => contradiction
  | cons b bs => simp [scan,bad]

def charge (es : List Event) := (es.map Event.fee).sum

theorem fees (ws : List Word) :
    charge (ws.map event) = 10*ws.length + (pack ws).length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    unfold charge pack at *
    cases w <;> simp [event,wire,narrow,extended] at * <;> omega

def fault (g code cost k : Nat) : Report Nat :=
  if g < cost+50 then ⟨14,cost+50,k+3,[]⟩ else ⟨code,cost+50,k+2,[]⟩

def execute (g : Nat) : List Event → Nat → (Nat → Nat) → Nat → Nat → Report Nat
  | [], n, get, c, k => run g [] n get c k
  | e::es, n, get, c, k =>
    if g < c+e.fee then ⟨14,c+e.fee,k+2,[]⟩ else
      match e.action with
      | none => fault g 6 (c+e.fee) k
      | some s =>
        if n < need s then fault g 2 (c+e.fee) k
        else execute g es (width s n) (fun i => get (slot s i)) (c+e.fee) (k+1)

theorem old (ss : List Shuffle) (g n c k : Nat) (get : Nat → Nat) :
    execute g (ss.map (fun s => ⟨18,some s⟩)) n get c k = run g ss n get c k := by
  induction ss generalizing n c k get with
  | nil => rfl
  | cons s ss ih => simp [execute,run,ih,fault,Nat.add_assoc]

theorem reject (g f n c k : Nat) (get : Nat → Nat) (es : List Event) :
    execute g (⟨f,none⟩::es) n get c k =
      if g < c+f then ⟨14,c+f,k+2,[]⟩ else
      if g < c+f+50 then ⟨14,c+f+50,k+3,[]⟩ else ⟨6,c+f+50,k+2,[]⟩ := by
  rw [execute];rfl

theorem paid (es tail : List Event) (ss : List Shuffle) (g n c k : Nat) (get : Nat → Nat)
    (valid : es.mapM Event.action = some ss) (deep : required ss ≤ n)
    (funds : c + charge es ≤ g) :
    execute g (es ++ tail) n get c k =
      execute g tail (depth ss n) (fun i => get (origin ss i)) (c+charge es) (k+es.length) := by
  induction es generalizing ss n c k get with
  | nil => simp at valid;subst ss;rfl
  | cons e es ih =>
    cases a : e.action with
    | none => simp [List.mapM_cons,a] at valid
    | some s =>
      cases b : es.mapM Event.action with
      | none => simp [List.mapM_cons,a,b] at valid
      | some rest =>
        simp [List.mapM_cons,a,b] at valid
        subst ss
        obtain ⟨x,y⟩ := (more s rest n).mp deep
        have eq : charge (e::es) = e.fee + charge es := by simp [charge]
        rw [eq] at funds
        rw [List.cons_append,execute,ite_eq_right (by omega),a]
        simp only [ite_eq_right (show ¬ n < need s by omega),List.length_cons,eq]
        rw [ih _ _ _ _ _ b y (by omega),Nat.add_assoc c,show k+1+es.length = k+(es.length+1) by omega]
        rfl

theorem success (ws : List Word) (ss : List Shuffle) (g n : Nat)
    (valid : (ws.map event).mapM Event.action = some ss)
    (deep : required ss ≤ n) (funds : 10*ws.length + (pack ws).length + 5 ≤ g) :
    (decodeBits (pack ws)).map (fun es => execute g es n id 0 0) =
      some ⟨0,10*ws.length + (pack ws).length + 5,ws.length+1,
        (List.range (depth ss n)).map (origin ss)⟩ := by
  rw [program]
  have h := paid (ws.map event) [] ss g n 0 0 id valid deep (by rw [fees];omega)
  simp [fees,execute,run,show ¬g < 10*ws.length + (pack ws).length + 5 by omega] at h
  exact congrArg some h

def observe (r : Report Nat) : Nat × Nat × List Nat :=
  if r.code = 6 then (6,r.gas,[0]) else receipt r

theorem wideReceipt (b a n g : Nat) (hb : wide b) :
    observe (execute g [extended b a] n id 0 0) = compound b a n g := by
  have fee : baseGas b = 26 := by rcases hb with rfl | rfl <;> rfl
  have form : plan b a = none ∨ ∃ s, plan b a = some [s] := by
    rcases hb with rfl | rfl
    · simp only [plan];split <;> simp
    · exact Or.inr ⟨_,rfl⟩
  unfold compound
  rw [fee]
  by_cases low : g < 26
  · simp [observe,execute,extended,low,receipt]
  rcases form with e | ⟨s,e⟩
  · by_cases short : g < 76 <;> simp [observe,execute,extended,e,low,receipt,fault,short]
  by_cases short : n < need s
  · by_cases fail : g < 76 <;>
      simp [observe,execute,extended,e,low,receipt,fault,short,fail,sources,Nat.not_le.mpr short]
  by_cases fail : g < 31 <;>
    simp [observe,execute,extended,e,low,receipt,short,fail,sources,run,Nat.le_of_not_gt short]

theorem tailFault (ws : List Word) (ss : List Shuffle) (g n b : Nat) (xs : List Bool)
    (hb : wide b) (short : xs.length < 8)
    (valid : (ws.map event).mapM Event.action = some ss)
    (deep : required ss ≤ n) (funds : 10*ws.length + (pack ws).length ≤ g) :
    let c := 10*ws.length + (pack ws).length
    (decodeBits (pack ws ++ (octet b ++ xs))).map (fun es => execute g es n id 0 0) =
      some (if g < c+26 then ⟨14,c+26,ws.length+2,[]⟩ else
        if g < c+26+50 then ⟨14,c+26+50,ws.length+3,[]⟩ else ⟨6,c+26+50,ws.length+2,[]⟩) := by
  rw [truncated ws _ _ (by simp [octet]) (missing b hb xs short)]
  simp only [Option.map_some,paid _ [⟨26,none⟩] ss g n 0 0 id valid deep (by rw [fees];omega),reject,
    fees,Nat.zero_add,List.length_map]

private def sample (bs : List Nat) (bits n g : Nat) :=
  (decodeBits ((bs.flatMap octet).take bits)).map fun es => observe (execute g es n id 0 0)

#guard sample [] 0 0 5 = some (0,5,[])
#guard sample [0x10] 3 0 68 = some (6,68,[0])
#guard sample [0x11] 7 0 76 = some (6,76,[0])
#guard sample [0x10,0x12] 15 3 76 = some (6,76,[0])
#guard sample [0x10,0x12] 16 3 31 = some (0,31,[0,2,1])
#guard sample [0x10,0x21] 16 0 76 = some (6,76,[0])
#guard sample [0x11,0] 16 0 76 = some (2,76,[0])
#guard sample [0x20,0x11,0x01,0x30] 32 1 67 = some (0,67,[0])
#guard sample [0x20,0x11] 16 1 43 = some (14,44,[44])
#guard sample [0x20,0x11] 16 1 93 = some (14,94,[94])
#guard sample [0x20,0x11] 16 1 94 = some (6,94,[0])
#guard sample [0x40] 8 0 76 = none

end Machine.ShuffleBits
#print axioms Machine.ShuffleBits.size
#print axioms Machine.ShuffleBits.exactByte
#print axioms Machine.ShuffleBits.read
#print axioms Machine.ShuffleBits.pull
#print axioms Machine.ShuffleBits.step
#print axioms Machine.ShuffleBits.readPrefix
#print axioms Machine.ShuffleBits.complete
#print axioms Machine.ShuffleBits.missing
#print axioms Machine.ShuffleBits.tiny
#print axioms Machine.ShuffleBits.bitLength
#print axioms Machine.ShuffleBits.program
#print axioms Machine.ShuffleBits.truncated
#print axioms Machine.ShuffleBits.fees
#print axioms Machine.ShuffleBits.old
#print axioms Machine.ShuffleBits.reject
#print axioms Machine.ShuffleBits.paid
#print axioms Machine.ShuffleBits.success
#print axioms Machine.ShuffleBits.wideReceipt
#print axioms Machine.ShuffleBits.tailFault
