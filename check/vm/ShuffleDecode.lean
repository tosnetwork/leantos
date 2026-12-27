import ShuffleBatch
import ShuffleBits

namespace Machine.ShuffleDecode
open ShuffleBatch (Step body cost)
open ShuffleProgram (required)

-- Operands, in bytes. Unsupported opcodes are filtered separately.
def extra (b : Nat) :=
  if b < 64 ∧ b ≠ 16 ∧ b ≠ 17 then 0
  else if b = 84 then 2
  else if (88 ≤ b ∧ b ≤ 93) ∨ b = 102 then 0 else 1

def supported (b : Nat) : Bool := decide (b < 96 ∨ b = 102 ∨ b = 108)

def value (xs : List Nat) := xs.foldl (fun n x => 256*n+x) 0

def fits (b : Nat) (xs : List Nat) : Bool :=
  supported b && xs.length == extra b && xs.all (· < 256)

inductive Encoded : List Nat → List Step → Prop where
  | nil : Encoded [] []
  | cons {b args bs s ss} (shape : fits b args = true)
      (plan : ShuffleBatch.step b (value args) = some s)
      (tail : Encoded bs ss) : Encoded (b :: (args ++ bs)) (s::ss)

-- Successful decoding consumes the whole input. No recovery on a bad tail.
def decode : List Nat → Option (List Step)
  | [] => some []
  | b::bs =>
    let args := bs.take (extra b)
    if fits b args then do
      let s ← ShuffleBatch.step b (value args)
      return s :: (← decode (bs.drop (extra b)))
    else none
termination_by xs => xs.length
decreasing_by simp; omega

variable {b : Nat} {args bs : List Nat} {s : Step} {ss : List Step}

theorem consume (shape : fits b args = true)
    (plan : ShuffleBatch.step b (value args) = some s) (tail : List Nat) :
    decode (b :: (args ++ tail)) = (decode tail).map (s :: ·) := by
  have len : args.length = extra b := by simp [fits] at shape; exact shape.1.2
  rw [decode]
  simp only [←len,List.take_left,List.drop_left,shape,↓reduceIte,plan]
  cases decode tail <;> rfl

theorem complete (a : Encoded bs ss) : decode bs = some ss := by
  induction a with
  | nil => rw [decode]
  | cons h k _ ih => rw [consume h k,ih];rfl

theorem reconstruct {bs : List Nat} {ss : List Step} (a : decode bs = some ss) : Encoded bs ss := by
  cases original : bs with
  | nil => rw [original,decode] at a;cases a;exact .nil
  | cons b bs =>
    rw [original,decode] at a
    dsimp only at a
    split at a
    · rename_i fit
      obtain ⟨s,h,u⟩ := Option.bind_eq_some_iff.mp a
      obtain ⟨ys,g,k⟩ := Option.bind_eq_some_iff.mp u
      cases k
      have tail := reconstruct g
      simpa using Encoded.cons fit h tail
    contradiction
termination_by bs.length
decreasing_by rw [original]; simp; omega

theorem exactDecode : decode bs = some ss ↔ Encoded bs ss :=
  ⟨reconstruct,complete⟩

theorem unitFee (ok : ShuffleBatch.step b (value args) = some s) :
    s.fee = 10+8*(1+extra b) := by
  unfold ShuffleBatch.step ShuffleProgram.decode at ok
  by_cases narrow : b < 64 ∧ b ≠ 16 ∧ b ≠ 17
  · simp [narrow] at ok
    subst s
    simp [extra,narrow]
  · simp only [ite_eq_right narrow] at ok
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp [baseGas,extra,narrow]
    split <;> try rfl
    split <;> rfl

theorem fees (a : Encoded bs ss) : cost ss = 10*ss.length + 8*bs.length := by
  induction a with
  | nil => rfl
  | @cons b args bs s ss h k _ ih =>
    have fee := unitFee k
    have len : args.length = extra b := by simp [fits] at h;exact h.1.2
    change s.fee + cost ss = _
    simp only [List.length_cons,List.length_append]
    omega

def evaluate (bytes : List Nat) (g : Nat) (st : List Nat) :=
  (decode bytes).map (fun xs => ShuffleBatch.run g xs st 0 0)

theorem execute (g : Nat) (st : List Nat) (r : ShuffleProgram.Report Nat) :
    evaluate bs g st = some r ↔
    ∃ xs, Encoded bs xs ∧ ShuffleBatch.run g xs st 0 0 = r := by
  simp only [evaluate,Option.map_eq_some_iff,exactDecode]

theorem success (g : Nat) (st : List Nat) :
    (∃ r, evaluate bs g st = some r ∧ r.code = 0) ↔
    ∃ xs, Encoded bs xs ∧ ShuffleProgram.required (ShuffleBatch.body xs) ≤ st.length ∧ 10*xs.length + 8*bs.length+5 ≤ g := by
  constructor
  · rintro ⟨r,a,h⟩
    obtain ⟨xs,ok,rfl⟩ := (execute g st r).mp a
    exact ⟨xs,ok,by simpa [fees ok] using (ShuffleBatch.success _ _ _ _ _).mp h⟩
  · rintro ⟨xs,a,h,k⟩
    refine ⟨_,(execute g st _).mpr ⟨xs,a,rfl⟩,?_⟩
    rw [ShuffleBatch.success,fees a,Nat.zero_add]
    exact ⟨h,k⟩

open ShuffleBits (Word wire Event event octet pack)

def octets : Word → List Nat
  | .one b _ => [b.val]
  | .two b _ a => [b,a.val]

theorem bitWire (ws : List Word) : (ws.flatMap octets).flatMap octet = pack ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => cases w <;> simp [octets,pack,wire] at ih ⊢ <;> rw [ih]

theorem ordinary (w : Word) (m : Shuffle) (valid : (event w).action = some m)
    (tail : Encoded bs ss) :
    Encoded (octets w ++ bs) (⟨(event w).fee,[m]⟩::ss) := by
  cases w with
  | one b h =>
    have n : b.val < 64 ∧ b.val ≠ 16 ∧ b.val ≠ 17 := by unfold ShuffleBits.wide at h;omega
    change some (shuffle b.val) = some m at valid
    cases valid
    refine Encoded.cons (b:=b.val) (args:=[]) ?_ ?_ tail
    · simp [fits,supported,extra,n,show b.val < 96 by omega]
    simp [ShuffleBatch.step,ShuffleProgram.decode,n,event,ShuffleBits.narrow]
  | two b h a =>
    refine Encoded.cons (b:=b) (args:=[a.val]) ?_ ?_ tail
    · rcases h with rfl|rfl <;> simp [fits,supported,extra,a.isLt]
    · rcases h with rfl|rfl
      · simp [event,ShuffleBits.extended,Machine.plan] at valid
        split at valid <;> simp_all [ShuffleBatch.step,ShuffleProgram.decode,value,Machine.plan,
          baseGas,event,ShuffleBits.extended]
      · simp [event,ShuffleBits.extended,Machine.plan] at valid
        simp [ShuffleBatch.step,ShuffleProgram.decode,value,Machine.plan,baseGas,event,ShuffleBits.extended,←valid]

theorem materialize (m : Shuffle) (n : Nat) (get : Nat → Nat)
    (h : need m ≤ n) (ok : need m ≤ ((List.range n).map get).length) :
    Compound.perform ((List.range n).map get) m ok =
        (List.range (width m n)).map (fun j => get (slot m j)) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < width m n
  · rw [Compound.atSlot _ _ _ _ (by simpa using hi)]
    have bound : slot m i < n := within m n i h hi
    simp [List.getElem?_map,List.getElem?_range hi,List.getElem?_range bound]
  · rw [List.getElem?_eq_none (by rw [Compound.size];simp;omega),
        List.getElem?_eq_none (by simp;omega)]

theorem bridge (ws : List Word) (moves : List Shuffle)
    (ok : (ws.map event).mapM Event.action = some moves) :
    ∃ xs, Encoded (ws.flatMap octets) xs ∧ cost xs = ShuffleBits.charge (ws.map event) ∧
      ∀ g n c k (get : Nat → Nat),
      ShuffleBatch.run g xs ((List.range n).map get) c k =
      ShuffleBits.execute g (ws.map event) n get c k := by
  induction ws generalizing moves with
  | nil =>
    refine ⟨[],.nil,rfl,?_⟩
    intros
    rfl
  | cons w ws ih =>
    rw [List.map_cons,List.mapM_cons] at ok
    cases m : (event w).action with
    | none => simp [m] at ok
    | some s =>
      cases h : (ws.map event).mapM Event.action with
      | none => simp [h] at ok
      | some ms =>
        obtain ⟨xs,tail,fees,rest⟩ := ih ms h
        refine ⟨_,ordinary w s m tail,?_,?_⟩
        · exact congrArg ((event w).fee + ·) fees
        intro g n c k get
        rw [List.map_cons,ShuffleBatch.run,ShuffleBits.execute]
        by_cases low : g < c + (event w).fee
        · simp [low]
        by_cases short : n < need s
        · simp [low,m,short,Compound.execute,show ¬ need s ≤ n by omega,ShuffleBits.fault]
        have enough : need s ≤ n := by omega
        simp [low,m,short,Compound.execute,enough,materialize s n get enough,rest]

theorem legacy (ws : List Word) (moves : List Shuffle)
    (ok : (ws.map event).mapM Event.action = some moves) (g n : Nat) :
    evaluate (ws.flatMap octets) g (List.range n) =
      (ShuffleBits.decodeBits ((ws.flatMap octets).flatMap octet)).map
        (fun es => ShuffleBits.execute g es n id 0 0) := by
  obtain ⟨xs,a,_,r⟩ := bridge ws moves ok
  rw [bitWire,ShuffleBits.program,evaluate,complete a]
  simpa using congrArg some (r g n 0 0 id)

theorem outside (bad : supported b = false) : decode (b::bs) = none := by
  rw [decode]
  simp [fits,bad]

theorem truncated (h : bs.length < extra b) : decode (b::bs) = none := by
  rw [decode]
  simp [fits, show min (extra b) bs.length ≠ extra b by omega]

theorem invalid (h : ShuffleBatch.step b (value (bs.take (extra b))) = none) :
    decode (b::bs) = none := by
  rw [decode]
  simp [h]

theorem suffix (a : Encoded bs ss) (tail : List Nat) :
    decode (bs ++ tail) = (decode tail).map (ss ++ ·) := by
  induction a with
  | nil => simp
  | cons h k _ ih =>
    rw [List.cons_append,List.append_assoc,consume h k,ih]
    cases decode tail <;> rfl

private def sample (bs : List Nat) (n g : Nat) :=
  (evaluate bs g (List.range n)).map fun r => (r.code,r.gas,r.steps,r.stack)
#guard sample [] 0 5 == some (0,5,1,[])
#guard sample [0x00,0x53,1,0x54,0x70,0x12] 2 83 == some (0,83,4,[0,0,1,1,0,0,1])
#guard sample [0x00,0x53,1,0x54,0x70,0x12] 2 82 == some (14,83,5,[])
#guard sample [0x53,1,0x5b,0x58] 2 112 == some (2,112,4,[])
#guard sample [0x53,1,0x5b,0x58] 2 111 == some (14,112,5,[])
#guard (decode [0x10,0x21]).isNone
#guard (decode [0x54,0x80,0]).isNone
#guard (decode [0x6c,15]).isNone
#guard (decode [0x11]).isNone
#guard (decode [0x54,0x70]).isNone
#guard (decode [0x60]).isNone
#guard (decode [0x56,256]).isNone
#guard (sample [0x3f,0x60] 0 0).isNone
end Machine.ShuffleDecode

#print axioms Machine.ShuffleDecode.consume
#print axioms Machine.ShuffleDecode.complete
#print axioms Machine.ShuffleDecode.reconstruct
#print axioms Machine.ShuffleDecode.exactDecode
#print axioms Machine.ShuffleDecode.unitFee
#print axioms Machine.ShuffleDecode.fees
#print axioms Machine.ShuffleDecode.execute
#print axioms Machine.ShuffleDecode.success
#print axioms Machine.ShuffleDecode.bitWire
#print axioms Machine.ShuffleDecode.ordinary
#print axioms Machine.ShuffleDecode.materialize
#print axioms Machine.ShuffleDecode.bridge
#print axioms Machine.ShuffleDecode.legacy
#print axioms Machine.ShuffleDecode.outside
#print axioms Machine.ShuffleDecode.truncated
#print axioms Machine.ShuffleDecode.invalid
#print axioms Machine.ShuffleDecode.suffix
