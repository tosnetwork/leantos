import ShuffleWhole
namespace Machine.ShuffleFirst
open ShuffleProgram (Report)
open ShuffleRaw (bits fetch)
open ShuffleBits (peek octet)
open ShuffleWhole (scan)
open ShuffleFault (Token)
open ShuffleDecode (Encoded fits value supported extra)
open ShuffleBatch (Step)
variable {α : Type} (g : Nat)

-- Decode the next instruction only when the preceding step produced a stack.
def live (bs : List Bool) (st : List α) (c k : Nat) : Option (Report α) :=
  match _hfetch : fetch bs with
  | none => (scan bs).map fun xs => ShuffleFault.run g xs st c k
  | some x =>
    if g < c+x.fee then some ⟨14,c+x.fee,k+2,[]⟩
    else match Compound.execute st x.moves with
    | none => some (ShuffleFault.fault g 2 (c+x.fee) k)
    | some mid => live (bs.drop (ShuffleRaw.width (peek bs))) mid (c+x.fee) (k+1)
termination_by bs.length
decreasing_by
  have : bs ≠ [] := by intro h;subst bs;contradiction
  have := List.length_pos_iff.mpr this
  simp [ShuffleRaw.width];omega

theorem agree {bs : List Bool} {xs : List Token} (ok : scan bs = some xs)
    (st : List α) (c k : Nat) :
    live g bs st c k = some (ShuffleFault.run g xs st c k) := by
  rw [live]
  cases f : fetch bs with
  | none => simp [ok]
  | some x =>
    have ne : bs ≠ [] := by intro h;subst bs;contradiction
    rw [scan] at ok
    simp [ne,f] at ok
    obtain ⟨ys,h,rfl⟩ := ok
    rw [ShuffleFault.run]
    simp only
    split
    · rfl
    · cases he : Compound.execute st x.moves with
      | none => rfl
      | some mid => exact agree h mid _ _
termination_by bs.length
decreasing_by
  have := List.length_pos_iff.mpr ne
  simp [ShuffleRaw.width];omega

theorem pull {b : Nat} {a : List Nat} {s : Step}
    (h : fits b a = true) (plan : ShuffleBatch.step b (value a) = some s)
    (tail : List Bool) (st : List α) (c k : Nat) :
    live g (octet b ++ (bits a ++ tail)) st c k =
      if g < c+s.fee then some ⟨14,c+s.fee,k+2,[]⟩
      else match Compound.execute st s.moves with
      | none => some (ShuffleFault.fault g 2 (c+s.fee) k)
      | some mid => live g tail mid (c+s.fee) (k+1) := by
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
  rw [live]
  split <;> rename_i e <;> rw [f] at e
  · contradiction
  · cases e; simp [ShuffleBits.read _ _ bound,d]

theorem resume {a : List Nat} {ss : List Step} (h : Encoded a ss) (tail : List Bool)
    (st mid : List α) (c k : Nat) (ok : Compound.execute st (ShuffleBatch.body ss) = some mid)
    (paid : c+ShuffleBatch.cost ss ≤ g) :
    live g (bits a ++ tail) st c k =
      live g tail mid (c+ShuffleBatch.cost ss) (k+ss.length) := by
  induction h generalizing st c k with
  | nil =>
    simp [ShuffleBatch.body,Compound.execute] at ok
    subst mid; simp [bits,ShuffleBatch.cost]
  | @cons b args bs s ss shape plan _ ih =>
    have eq : ShuffleBatch.cost (s::ss) = s.fee+ShuffleBatch.cost ss := by simp [ShuffleBatch.cost]
    rw [eq] at paid
    simp only [ShuffleBatch.body,List.flatMap_cons,Compound.append] at ok
    cases he : Compound.execute st s.moves with
    | none => simp [he] at ok
    | some m =>
      simp only [he,Option.bind_some] at ok
      have e : bits (b :: (args ++ bs)) ++ tail =
          octet b ++ (bits args ++ (bits bs ++ tail)) := by simp [bits]
      rw [e,pull g shape plan]
      simp only [show ¬g < c+s.fee by omega,↓reduceIte,he]
      rw [ih m (c+s.fee) (k+1) ok (by omega),eq,List.length_cons]
      congr 1 <;> omega

theorem underflow {a : List Nat} {ss : List Step} (h : Encoded a ss)
    {b : Nat} {args : List Nat} {x : Step} (shape : fits b args = true)
    (plan : ShuffleBatch.step b (value args) = some x)
    (st mid : List α) (c k : Nat) (ok : Compound.execute st (ShuffleBatch.body ss) = some mid)
    (paid : c+ShuffleBatch.cost ss+x.fee ≤ g)
    (short : mid.length < ShuffleProgram.required x.moves) (tail : List Bool) :
    live g (bits a ++ (octet b ++ (bits args ++ tail))) st c k =
      some (ShuffleFault.fault g 2 (c+ShuffleBatch.cost ss+x.fee) (k+ss.length)) := by
  have bad : Compound.execute mid x.moves = none := by
    cases e : Compound.execute mid x.moves with
    | none => rfl
    | some m => exact absurd ((ShuffleBatch.available _ _).mp (by rw [e];rfl)) (by omega)
  rw [resume g h _ st mid c k ok (by omega),pull g shape plan]
  simp [bad,Nat.not_lt.mpr paid]

theorem exhausted {a : List Nat} {ss : List Step} (h : Encoded a ss)
    {b : Nat} {args : List Nat} {x : Step} (shape : fits b args = true)
    (plan : ShuffleBatch.step b (value args) = some x)
    (st mid : List α) (c k : Nat) (ok : Compound.execute st (ShuffleBatch.body ss) = some mid)
    (paid : c+ShuffleBatch.cost ss ≤ g) (low : g < c+ShuffleBatch.cost ss+x.fee)
    (tail : List Bool) :
    live g (bits a ++ (octet b ++ (bits args ++ tail))) st c k =
      some ⟨14,c+ShuffleBatch.cost ss+x.fee,k+ss.length+2,[]⟩ := by
  rw [resume g h _ st mid c k ok paid,pull g shape plan,ite_eq_left low]

theorem complete {a : List Nat} {ss : List Step} (h : Encoded a ss)
    (st : List α) (c k : Nat) :
    live g (bits a) st c k = some (ShuffleBatch.run g ss st c k) := by
  rw [agree g (ShuffleWhole.agree (ShuffleRaw.clean h)),ShuffleFault.clean]
#print axioms agree
#print axioms pull
#print axioms resume
#print axioms underflow
#print axioms exhausted
#print axioms complete
private def sample (a : List Nat) (g n : Nat) :=
  (live g (bits a) (List.range n) 0 0).map fun r => (r.code,r.gas,r.steps)
#guard sample [128] 100 1 == none
#guard sample [16,18,128] 25 3 == some (14,26,2)
#guard sample [16,18,128] 26 3 == none
#guard sample [16,18,128] 26 2 == some (14,76,3)
#guard sample [16,18,128] 76 2 == some (2,76,2)
#guard sample [16,17,128] 76 2 == some (6,76,2)
#guard sample [83,1,16,239,128] 102 2 == some (2,102,3)
#guard sample [83,1,16,239,128] 51 2 == some (14,52,3)
end Machine.ShuffleFirst
