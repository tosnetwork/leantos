import ShuffleDecode
import ShuffleFault

namespace Machine.ShuffleRaw
open ShuffleBits (peek octet)
open ShuffleDecode (extra fits supported value Encoded)
open ShuffleFault (Token invalidFee)
open ShuffleBatch (Step)

def operands : Nat → List Bool → List Nat
  | 0, _ => []
  | n+1, bs => peek bs :: operands n (bs.drop 8)

def width (b : Nat) := 8 + 8 * extra b

def fetch (bs : List Bool) : Option Step :=
  let b := peek bs
  if supported b && width b ≤ bs.length then
    ShuffleBatch.step b (value (operands (extra b) (bs.drop 8)))
  else none

def scan (bs : List Bool) : Option (List Token) :=
  if bs.isEmpty then some []
  else match fetch bs with
    | none => (invalidFee bs).map fun f => [.invalid f]
    | some s => (scan (bs.drop (width (peek bs)))).map (.valid s :: ·)
termination_by bs.length
decreasing_by
  have : bs ≠ [] := by intro h;subst bs;contradiction
  have := List.length_pos_iff.mpr this
  simp [width];omega

def bits (a : List Nat) := a.flatMap octet

theorem length (a : List Nat) : (bits a).length = 8*a.length := by
  induction a <;> simp [bits] at * <;> omega

theorem readArgs (a : List Nat) (tail : List Bool) (h : a.all (· < 256) = true) :
    operands a.length (bits a ++ tail) = a := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    simp at h
    have k := ih (by simpa using h.2)
    simp only [bits,List.flatMap_cons,List.append_assoc,List.length_cons,operands,
      ShuffleBits.read _ _ h.1]
    exact congrArg (b :: ·) k

theorem pull {b : Nat} {a : List Nat} {s : Step}
    (h : fits b a = true) (plan : ShuffleBatch.step b (value a) = some s)
    (tail : List Bool) :
    scan (octet b ++ (bits a ++ tail)) = (scan tail).map (.valid s :: ·) := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq] at h
  have bound : b < 256 := by have z := h.1.1; simp [supported] at z;omega
  have args := readArgs a tail h.2
  have sz : width b ≤ (octet b ++ (bits a ++ tail)).length := by
    simp [width,length,h.1.2]
  have f : fetch (octet b ++ (bits a ++ tail)) = some s := by
    simp only [fetch,ShuffleBits.read _ _ bound,h.1.1,sz,decide_true,Bool.and_self,↓reduceIte]
    rw [h.1.2] at args
    exact (congrArg (fun x => ShuffleBatch.step b (value x)) args).trans plan
  have d : (octet b ++ (bits a ++ tail)).drop (width b) = tail := by
    rw [←List.append_assoc,show width b = (octet b ++ bits a).length by simp [width,length,h.1.2],
        List.drop_left]
  rw [scan]
  have ne : octet b ≠ [] := by simp [octet]
  simp [f,ShuffleBits.read _ _ bound,d,ne]

theorem front {a : List Nat} {ss : List Step} (h : Encoded a ss) (tail : List Bool) :
    scan (bits a ++ tail) = (scan tail).map (ss.map Token.valid ++ ·) := by
  induction h with
  | nil => simp [bits]
  | cons shape plan _ ih =>
    simp only [bits,List.flatMap_cons,List.flatMap_append,List.append_assoc] at ih ⊢
    have p := pull shape plan
    unfold bits at p
    rw [p,ih]
    cases scan tail <;> rfl

theorem empty : scan [] = some [] := by rw [scan];rfl

theorem clean {a : List Nat} {ss : List Step} (h : Encoded a ss) :
    scan (bits a) = some (ss.map Token.valid) := by simpa [empty] using front h []

theorem short {tail : List Bool} {f : Nat} (p : invalidFee tail = some f)
    (h : tail.length < width (peek tail)) : scan tail = some [.invalid f] := by
  have ne : tail ≠ [] := by intro e;subst tail;contradiction
  rw [scan]
  simp [ne,fetch,Nat.not_le.mpr h,p]

theorem faulted {a : List Nat} {ss : List Step} (h : Encoded a ss)
    {tail : List Bool} {f : Nat} (p : invalidFee tail = some f)
    (bad : fetch tail = none) :
    scan (bits a ++ tail) = some (ss.map Token.valid ++ [.invalid f]) := by
  have ne : tail ≠ [] := by intro e;subst tail;contradiction
  have e : scan tail = some [.invalid f] := by rw [scan];simp [ne,bad,p]
  rw [front h,e];rfl

def evaluate (bs : List Bool) (g : Nat) (st : List Nat) :=
  (scan bs).map fun xs => ShuffleFault.run g xs st 0 0

theorem normal {a : List Nat} {ss : List Step} (h : Encoded a ss) (g : Nat) (st : List Nat) :
    evaluate (bits a) g st = ShuffleDecode.evaluate a g st := by
  simp [evaluate,clean h,ShuffleDecode.evaluate,ShuffleDecode.complete h,ShuffleFault.clean]

theorem cutoff {a : List Nat} {ss : List Step} (h : Encoded a ss)
    {tail : List Bool} {f : Nat} (p : invalidFee tail = some f)
    (bad : fetch tail = none) (g : Nat) (st : List Nat) :
    (∃ r, evaluate (bits a ++ tail) g st = some r ∧ r.code = 6) ↔
      ShuffleProgram.required (ShuffleBatch.body ss) ≤ st.length ∧
        10*ss.length+8*a.length+f+50 ≤ g := by
  simp [evaluate,faulted h p bad,ShuffleFault.cutoff,ShuffleDecode.fees h]

theorem hole54 (x y : Nat) (h : x/16 ≥ 8) : ShuffleBatch.step 84 (256*x+y) = none := by
  have e : (256*x+y)/4096 = ((256*x+y)/4096 - 8) + 8 := by omega
  change (plan 84 (256*x+y)).map _ = none
  unfold plan
  rw [e]
  rfl

theorem hole6c (x : Nat) (h : x/16 = 0) : ShuffleBatch.step 108 x = none := by
  change (plan 108 x).map _ = none
  simp [plan,h]

theorem failed {tail : List Bool} {f : Nat} (p : invalidFee tail = some f) : fetch tail = none := by
  change ShuffleFault.partialFee (peek tail) (peek (tail.drop 8) / 16) tail.length = some f at p
  unfold fetch
  dsimp only
  split
  · rename_i yes
    have len := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp yes).2
    unfold width extra at len
    by_cases h : peek tail = 84 ∧ peek (tail.drop 8)/16 ≥ 8
    · rw [h.1]
      simp [extra,operands,value]
      exact hole54 _ _ h.2
    by_cases k : peek tail = 108 ∧ peek (tail.drop 8)/16 = 0
    · rw [k.1]
      simp [extra,operands,value]
      exact hole6c _ k.2
    unfold ShuffleFault.partialFee at p
    split at p <;> try contradiction
    split at p <;> try omega
    repeat' first | contradiction | split at p | split at len | omega
  · rfl

theorem exactExit {a : List Nat} {ss : List Step} (h : Encoded a ss)
    {tail : List Bool} {f : Nat} (p : invalidFee tail = some f) (g : Nat) (st : List Nat) :
    (∃ r, evaluate (bits a ++ tail) g st = some r ∧ r.code = 6) ↔
      ShuffleProgram.required (ShuffleBatch.body ss) ≤ st.length ∧
        10*ss.length+8*a.length+f+50 ≤ g := cutoff h p (failed p) g st

theorem charged {a : List Nat} {ss : List Step} (h : Encoded a ss)
    {tail : List Bool} {f : Nat} (p : invalidFee tail = some f) (g : Nat) (st mid : List Nat)
    (ok : Compound.execute st (ShuffleBatch.body ss) = some mid)
    (paid : 10*ss.length+8*a.length ≤ g) :
    evaluate (bits a ++ tail) g st =
      some (ShuffleFault.fault g 6 (10*ss.length+8*a.length+f) ss.length) := by
  have k := ShuffleFault.reached g ss [] st mid 0 0 f ok (by simpa [ShuffleDecode.fees h])
  simp [evaluate,faulted h p (failed p),k,ShuffleDecode.fees h]
#print axioms length
#print axioms readArgs
#print axioms pull
#print axioms front
#print axioms empty
#print axioms clean
#print axioms short
#print axioms faulted
#print axioms normal
#print axioms cutoff
#print axioms hole54
#print axioms hole6c
#print axioms failed
#print axioms exactExit
#print axioms charged
end Machine.ShuffleRaw

namespace Machine.ShuffleRaw
private def trial (a : List Nat) (len g n : Nat) :=
  (evaluate ((bits a).take len) g (List.range n)).map fun r => (r.code,r.gas,r.steps)
#guard trial [] 0 5 0 == some (0,5,1)
#guard trial [0x80] 8 100 0 == none
#guard trial [0x10,0x11] 16 100 4 == none
#guard trial [0] 1 68 4 == some (6,68,2)
#guard trial [0x54,0x80,0x00] 24 60 0 == some (6,60,2)
#guard trial [0x54,0x70,0x12] 23 84 2 == some (6,84,2)
#guard trial [0x6c,0x00] 16 59 2 == some (14,60,3)
#guard trial [0x53,1,0x54,0x70,0x12] 40 65 2 == some (0,65,3)
#guard trial [0x53,1,0x54,0x70,0x12] 39 110 2 == some (6,110,3)
#guard trial [0x53,1,0x54,0x70,0x12] 39 109 2 == some (14,110,4)
#guard trial [0x53,1,0x54,0x70,0x12] 39 76 1 == some (2,76,2)
end Machine.ShuffleRaw
