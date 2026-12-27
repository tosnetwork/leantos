import ShuffleRaw

namespace Machine.ShuffleOperand
open ShuffleBatch (Step)
open ShuffleFault (Token run)
variable {α : Type} {b : Nat}

def Legal (b : Nat) : Prop := 0 < b/16 ∧ b/16 < b%16

def swapStep (b : Nat) : Step := ⟨26,[.exchange (b/16) (b%16)]⟩

-- The complete instruction is distinct from a truncated fetch.
def token (b : Nat) : Token :=
  match ShuffleBatch.step 0x10 b with
  | some s => .valid s
  | none => .invalid (baseGas 0x10)

theorem valid (byte : b < 256) (h : Legal b) :
    ShuffleBatch.step 0x10 b = some (swapStep b) := by
  simp [ShuffleBatch.step,ShuffleProgram.decode,Machine.plan,baseGas,swapStep,
    Nat.mod_eq_of_lt (show b/16 < 16 by omega),show 0 < b/16 ∧ b/16 < b%16 from h]

theorem bad (byte : b < 256) (h : ¬Legal b) :
    ShuffleBatch.step 0x10 b = none := by
  unfold Legal at h
  simp [ShuffleBatch.step,ShuffleProgram.decode,Machine.plan,
    Nat.mod_eq_of_lt (show b/16 < 16 by omega)]
  omega

theorem read (byte : b < 256) (tail : List Nat) :
    ShuffleDecode.decode (0x10::b::tail) =
      (ShuffleBatch.step 0x10 b).bind (fun x => (ShuffleDecode.decode tail).map (x :: ·)) := by
  rw [ShuffleDecode.decode]
  simp [ShuffleDecode.fits,ShuffleDecode.extra,ShuffleDecode.supported,byte,ShuffleDecode.value]
  cases ShuffleBatch.step 0x10 b <;> cases ShuffleDecode.decode tail <;> rfl

theorem classified (byte : b < 256) :
    (ShuffleDecode.decode [0x10,b]).isSome = true ↔ Legal b := by
  rw [read byte,ShuffleDecode.decode]
  by_cases h : Legal b
  · simp [valid byte h,h]
  · simp [bad byte h,h]

theorem accepted (byte : b < 256) (h : Legal b) (xs : List Step) (st : List α) (g c k : Nat) :
    run g (xs.map Token.valid ++ [token b]) st c k =
    ShuffleBatch.run g (xs ++ [swapStep b]) st c k := by
  rw [← ShuffleFault.clean]
  simp [token,valid byte h]

theorem charged (byte : b < 256) (h : ¬Legal b) :
    token b = .invalid 26 ∧ ShuffleFault.partialFee 0x10 (b/16) 16 = none := by
  rw [token,bad byte h]
  exact ⟨rfl,rfl⟩

theorem cutoff (byte : b < 256) (h : ¬Legal b) (xs : List Step) (ys : List Token)
    (st : List α) (g c k : Nat) :
    (run g (xs.map Token.valid ++ token b :: ys) st c k).code = 6 ↔
    ShuffleProgram.required (ShuffleBatch.body xs) ≤ st.length ∧ c+ShuffleBatch.cost xs+76 ≤ g := by
  rw [(charged byte h).1,ShuffleFault.cutoff]

theorem priority (byte : b < 256) (h : ¬Legal b) (ys : List Token)
    (st : List α) (g c k : Nat) :
    run g (token b :: ys) st c k = ShuffleFault.fault g 6 (c+26) k := by
  rw [(charged byte h).1,run]

theorem stream (byte : b < 256) (h : ¬Legal b) (xs : List Step) (ys : List Token)
    (bs : List Nat) (ok : ShuffleDecode.decode bs = some xs) (st : List α) (g c k : Nat) :
    (run g (xs.map Token.valid ++ token b :: ys) st c k).code = 6 ↔
    ShuffleProgram.required (ShuffleBatch.body xs) ≤ st.length ∧
      c+10*xs.length+8*bs.length+76 ≤ g := by
  rw [cutoff byte h,ShuffleDecode.fees (ShuffleDecode.reconstruct ok)]
  simp only [Nat.add_assoc]

theorem reject (byte : b < 256) (h : ¬Legal b) (xs : List Step) (bs tail : List Nat)
    (ok : ShuffleDecode.decode bs = some xs) :
    ShuffleDecode.decode (bs ++ 0x10::b::tail) = none := by
  rw [ShuffleDecode.suffix (ShuffleDecode.reconstruct ok),read byte,bad byte h]
  rfl

private def sample (b n g : Nat) :=
  let r := run g [token b] (List.range n) 0 0
  (r.code,r.gas,r.steps,r.stack)
#guard sample 0 0 25 == (14,26,2,[])
#guard sample 0 0 26 == (14,76,3,[])
#guard sample 0x11 0 75 == (14,76,3,[])
#guard sample 0x21 0 76 == (6,76,2,[])
#guard sample 0x01 2 76 == (6,76,2,[])
#guard sample 0xff 16 76 == (6,76,2,[])
#guard sample 0x12 2 76 == (2,76,2,[])
#guard sample 0x12 3 30 == (14,31,3,[])
#guard sample 0x12 3 31 == (0,31,2,[0,2,1])

end Machine.ShuffleOperand
#print axioms Machine.ShuffleOperand.valid
#print axioms Machine.ShuffleOperand.bad
#print axioms Machine.ShuffleOperand.read
#print axioms Machine.ShuffleOperand.classified
#print axioms Machine.ShuffleOperand.accepted
#print axioms Machine.ShuffleOperand.charged
#print axioms Machine.ShuffleOperand.cutoff
#print axioms Machine.ShuffleOperand.priority
#print axioms Machine.ShuffleOperand.stream
#print axioms Machine.ShuffleOperand.reject

namespace Machine.ShuffleWhole
open ShuffleBits (peek octet)
open ShuffleDecode (extra fits supported value Encoded)
open ShuffleFault (Token invalidFee)
open ShuffleBatch (Step)
open ShuffleRaw (bits fetch operands)
open ShuffleOperand (Legal swapStep)

def scan (bs : List Bool) : Option (List Token) :=
  if bs.isEmpty then some []
  else match fetch bs with
    | none => match invalidFee bs with
      | some f => some [.invalid f]
      | none => if peek bs = 16 ∧ 16 ≤ bs.length then some [.invalid 26] else none
    | some s => (scan (bs.drop (ShuffleRaw.width (peek bs)))).map (.valid s :: ·)
termination_by bs.length
decreasing_by
  have : bs ≠ [] := by intro h;subst bs;contradiction
  have := List.length_pos_iff.mpr this
  simp [ShuffleRaw.width];omega

theorem agree {bs : List Bool} {xs : List Token} (old : ShuffleRaw.scan bs = some xs) :
    scan bs = some xs := by
  rw [ShuffleRaw.scan] at old
  rw [scan]
  split
  · rename_i e;simpa [e] using old
  · rename_i ne
    simp only [ne] at old
    cases he : fetch bs with
    | none =>
      cases hf : invalidFee bs <;> simp_all
    | some s =>
      simp only [he] at old
      obtain ⟨ys,ok,rfl⟩ := Option.map_eq_some_iff.mp old
      rw [agree ok];rfl
termination_by bs.length
decreasing_by
  have : bs ≠ [] := by intro h;subst bs;contradiction
  have := List.length_pos_iff.mpr this
  simp [ShuffleRaw.width];omega
theorem pull {b : Nat} {a : List Nat} {s : Step}
    (h : fits b a = true) (plan : ShuffleBatch.step b (value a) = some s)
    (tail : List Bool) :
    scan (octet b ++ (bits a ++ tail)) = (scan tail).map (.valid s :: ·) := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq] at h
  have bound : b < 256 := by have z := h.1.1; simp [supported] at z;omega
  have args := ShuffleRaw.readArgs a tail h.2
  have sz : ShuffleRaw.width b ≤ (octet b ++ (bits a ++ tail)).length := by
    simp [ShuffleRaw.width,ShuffleRaw.length,h.1.2]
  have f : fetch (octet b ++ (bits a ++ tail)) = some s := by
    simp only [fetch,ShuffleBits.read _ _ bound,h.1.1,sz,decide_true,Bool.and_self,↓reduceIte]
    rw [h.1.2] at args
    exact (congrArg (fun x => ShuffleBatch.step b (value x)) args).trans plan
  have d : (octet b ++ (bits a ++ tail)).drop (ShuffleRaw.width b) = tail := by
    rw [←List.append_assoc,show ShuffleRaw.width b = (octet b ++ bits a).length by simp [ShuffleRaw.width,ShuffleRaw.length,h.1.2],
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

variable {b : Nat} {a : List Nat} {ss : List Step}

def pair (b : Nat) (tail : List Bool) := octet 16 ++ (octet b ++ tail)

theorem invalid (byte : b < 256) (h : ¬Legal b) (tail : List Bool) :
    scan (pair b tail) = some [.invalid 26] := by
  have e : peek (pair b tail) = 16 := ShuffleBits.read 16 _ (by decide)
  have sz : 16 ≤ (pair b tail).length := by simp [pair];omega
  have op : fetch (pair b tail) = none := by
    unfold fetch
    simp only [e]
    split
    · change ShuffleBatch.step 16 (256*0+peek (octet b ++ tail)) = none
      simpa [ShuffleBits.read _ _ byte] using ShuffleOperand.bad byte h
    · rfl
  have fee : invalidFee (pair b tail) = none := by
    change ShuffleFault.partialFee (peek (pair b tail)) _ _ = none
    rw [e]
    simp [ShuffleFault.partialFee,show (pair b tail).length ≠ 0 by omega,Nat.not_lt.mpr sz]
  have ne : pair b tail ≠ [] := by intro he;rw [he] at sz;contradiction
  rw [scan]
  simp [ne,op,fee,e,sz]

theorem valid (byte : b < 256) (h : Legal b) (tail : List Bool) :
    scan (pair b tail) = (scan tail).map (.valid (swapStep b) :: ·) := by
  have ok : fits 16 [b] = true := by simp [fits,supported,extra,byte]
  exact pull ok (by simpa [value] using ShuffleOperand.valid byte h) tail

def evaluate (bs : List Bool) (g : Nat) (st : List Nat) :=
  (scan bs).map fun xs => ShuffleFault.run g xs st 0 0

theorem preserve (bs : List Bool) (g : Nat) (st : List Nat) (r : ShuffleProgram.Report Nat)
    (ok : ShuffleRaw.evaluate bs g st = some r) : evaluate bs g st = some r := by
  obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [evaluate,agree h];rfl

theorem cutoff (ok : Encoded a ss) (byte : b < 256) (h : ¬Legal b)
    (tail : List Bool) (g : Nat) (st : List Nat) :
    (∃ r, evaluate (bits a ++ pair b tail) g st = some r ∧ r.code = 6) ↔
    ShuffleProgram.required (ShuffleBatch.body ss) ≤ st.length ∧
      10*ss.length+8*a.length+76 ≤ g := by
  simp [evaluate,front ok,invalid byte h,ShuffleFault.cutoff,ShuffleDecode.fees ok,Nat.add_assoc]

theorem unaffected (ok : Encoded a ss) (byte : b < 256) (h : ¬Legal b)
    (x y : List Bool) (g : Nat) (st : List Nat) :
    evaluate (bits a ++ pair b x) g st = evaluate (bits a ++ pair b y) g st := by
  simp [evaluate,front ok,invalid byte h]

theorem exchange (ok : Encoded a ss) (byte : b < 256) (h : Legal b)
    (g : Nat) (st : List Nat) :
    evaluate (bits a ++ pair b []) g st =
      some (ShuffleBatch.run g (ss ++ [swapStep b]) st 0 0) := by
  simp [evaluate,front ok,valid byte h,empty,← ShuffleFault.clean]
#print axioms agree
#print axioms pull
#print axioms front
#print axioms empty
#print axioms invalid
#print axioms valid
#print axioms preserve
#print axioms cutoff
#print axioms unaffected
#print axioms exchange
end Machine.ShuffleWhole

namespace Machine.ShuffleWhole
private def trial (a : List Nat) (len g n : Nat) :=
  (evaluate ((ShuffleRaw.bits a).take len) g (List.range n)).map fun r =>
    (r.code,r.gas,r.steps,r.stack)
#guard trial [16,17] 16 76 0 == some (6,76,2,[])
#guard trial [16,17,128] 24 75 4 == some (14,76,3,[])
#guard trial [16,18,128] 24 100 4 == none
#guard trial [16,18] 15 76 0 == some (6,76,2,[])
#guard trial [16,18] 16 76 0 == some (2,76,2,[])
#guard trial [16,18] 16 31 3 == some (0,31,2,[0,2,1])
#guard trial [0x53,1,16,17] 32 102 1 == some (2,76,2,[])
#guard trial [0x53,1,16,17] 32 102 2 == some (6,102,3,[])
#guard trial [0x53,1,16,17] 32 101 2 == some (14,102,4,[])
end Machine.ShuffleWhole
