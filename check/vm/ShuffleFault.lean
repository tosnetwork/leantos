import ShuffleBatch

namespace Machine.ShuffleFault
open ShuffleProgram (Report)
open ShuffleBatch (Step cost)
variable {α : Type} (g : Nat)

inductive Token where
  | valid (x : Step)
  | invalid (fee : Nat)

def fault (code bill k : Nat) : Report α :=
  if g < bill then ⟨14,bill,k+2,[]⟩
  else if g < bill+50 then ⟨14,bill+50,k+3,[]⟩
  else ⟨code,bill+50,k+2,[]⟩

def run : List Token → List α → Nat → Nat → Report α
  | [],st,c,k => ShuffleBatch.run g [] st c k
  | .invalid fee :: _,_,c,k => fault g 6 (c+fee) k
  | .valid x :: xs,st,c,k =>
    if g < c+x.fee then ⟨14,c+x.fee,k+2,[]⟩
    else match Compound.execute st x.moves with
    | none => fault g 2 (c+x.fee) k
    | some next => run xs next (c+x.fee) (k+1)

theorem clean (xs : List Step) (st : List α) (c k : Nat) :
    run g (xs.map Token.valid) st c k = ShuffleBatch.run g xs st c k := by
  induction xs generalizing st c k with
  | nil => rfl
  | cons x xs ih =>
    cases h : Compound.execute st x.moves <;> simp [run,ShuffleBatch.run,h,fault,ih]
    split <;> simp_all

theorem consumed (xs : List Step) (ys : List Token) (st out : List α) (c k : Nat)
    (ok : Compound.execute st (ShuffleBatch.body xs) = some out) (paid : c+cost xs ≤ g) :
    run g (xs.map Token.valid ++ ys) st c k = run g ys out (c+cost xs) (k+xs.length) := by
  induction xs generalizing st c k with
  | nil => simp [ShuffleBatch.body,Compound.execute] at ok; subst out; simp [cost]
  | cons x xs ih =>
    simp only [ShuffleBatch.body,List.flatMap_cons,Compound.append] at ok
    obtain ⟨mid,h,t⟩ := Option.bind_eq_some_iff.mp ok
    have eq : cost (x::xs) = x.fee+cost xs := by simp [cost]
    rw [eq] at paid
    simp only [List.map_cons,List.cons_append,run,show ¬g < c+x.fee by omega,↓reduceIte,h]
    rw [ih mid (c+x.fee) (k+1) t (by omega),eq,List.length_cons]
    congr 1 <;> omega

theorem reached (xs : List Step) (ys : List Token) (st out : List α) (c k f : Nat)
    (ok : Compound.execute st (ShuffleBatch.body xs) = some out) (paid : c+cost xs ≤ g) :
    run g (xs.map Token.valid ++ .invalid f :: ys) st c k =
      fault g 6 (c+cost xs+f) (k+xs.length) := by
  rw [consumed g xs _ st out c k ok paid,run]

theorem precedence (xs : List Step) (x : Step) (ys : List Token) (st mid : List α) (c k : Nat)
    (ok : Compound.execute st (ShuffleBatch.body xs) = some mid) (paid : c+cost xs ≤ g)
    (short : mid.length < ShuffleProgram.required x.moves) :
    run g (xs.map Token.valid ++ .valid x :: ys) st c k =
      fault g 2 (c+cost xs+x.fee) (k+xs.length) := by
  have bad : Compound.execute mid x.moves = none := by
    cases h : Compound.execute mid x.moves with
    | none => rfl
    | some out => exact absurd ((ShuffleBatch.available _ _).mp (by rw [h];rfl)) (by omega)
  rw [consumed g xs _ st mid c k ok paid,run]
  simp [bad,fault]
  split <;> simp_all

theorem cutoff (xs : List Step) (ys : List Token) (st : List α) (c k f : Nat) :
    (run g (xs.map Token.valid ++ .invalid f :: ys) st c k).code = 6 ↔
      ShuffleProgram.required (ShuffleBatch.body xs) ≤ st.length ∧ c+cost xs+f+50 ≤ g := by
  rw [← ShuffleBatch.available]
  induction xs generalizing st c k with
  | nil => simp [ShuffleBatch.body,Compound.execute,run,fault,cost];split <;> (try split) <;> simp <;> omega
  | cons x xs ih =>
    have eq : cost (x::xs) = x.fee+cost xs := by simp [cost]
    rw [eq]
    simp only [List.map_cons,List.cons_append,run,ShuffleBatch.body,List.flatMap_cons,Compound.append]
    by_cases h : g < c+x.fee
    · simp [h,show ¬c+(x.fee+cost xs)+f+50 ≤ g by omega]
    cases he : Compound.execute st x.moves with
    | none => simp [h,fault];split <;> simp
    | some mid => simpa [h,ShuffleBatch.body,Nat.add_assoc] using ih mid (c+x.fee) (k+1)

#print axioms clean
#print axioms consumed
#print axioms reached
#print axioms precedence
#print axioms cutoff
end Machine.ShuffleFault

namespace Machine.ShuffleFault
open ShuffleBatch (Step cost)

-- A nonempty partial instruction, with the lookahead zero-filled on the right.
-- The two holes have no registered width and pay only the base dispatch fee.
def partialFee (op nib bits : Nat) : Option Nat :=
  if bits = 0 then none
  else if (op = 0x54 ∧ nib ≥ 8) ∨ (op = 0x6c ∧ nib = 0) then some 10
  else if op = 0x54 then if bits < 24 then some 34 else none
  else if op = 0x10 ∨ op = 0x11 ∨ (0x40 ≤ op ∧ op < 0x58) ∨
          op = 0x5e ∨ op = 0x5f ∨ op = 0x6c then
    if bits < 16 then some 26 else none
  else if op < 0x40 ∨ (0x58 ≤ op ∧ op < 0x5e) ∨ op = 0x66 then
    if bits < 8 then some 18 else none
  else none

def invalidFee (bits : List Bool) :=
  let read := fun (bs : List Bool) => ((bs.take 8).foldl (fun n b => 2*n + b.toNat) 0) * 2^(8-bs.length)
  partialFee (read bits) (read (bits.drop 8) / 16) bits.length

theorem fees (op nib bits f : Nat) (h : partialFee op nib bits = some f) :
    (f = 10 ∨ f = 18 ∨ f = 26 ∨ f = 34) ∧ 0 < bits ∧ (f = 10 ∨ bits + 10 < f) := by
  unfold partialFee at h
  repeat' first | split at h | contradiction | (cases h; omega)

theorem wide (nib bits : Nat) (nz : 0 < bits) (short : bits < 24) :
    partialFee 0x54 nib bits = some (if nib < 8 then 34 else 10) := by
  unfold partialFee
  by_cases h : nib < 8 <;> simp [Nat.ne_of_gt nz,h,short,show nib ≥ 8 ↔ ¬nib < 8 by omega]

theorem reserved (bits : Nat) (nz : 0 < bits) : partialFee 0x6c 0 bits = some 10 := by
  simp [partialFee,Nat.ne_of_gt nz]

theorem boundary {α : Type} (xs : List Step) (ys : List Token) (st mid : List α)
    (c k f : Nat) (ok : Compound.execute st (ShuffleBatch.body xs) = some mid) :
    run (c+cost xs+f+49) (xs.map Token.valid ++ .invalid f :: ys) st c k =
      ⟨14,c+cost xs+f+50,k+xs.length+3,[]⟩ ∧
    run (c+cost xs+f+50) (xs.map Token.valid ++ .invalid f :: ys) st c k =
      ⟨6,c+cost xs+f+50,k+xs.length+2,[]⟩ := by
  rw [reached _ _ _ _ _ _ _ _ ok (by omega),reached _ _ _ _ _ _ _ _ ok (by omega)]
  simp [fault]

#print axioms fees
#print axioms wide
#print axioms reserved
#print axioms boundary
end Machine.ShuffleFault

namespace Machine.ShuffleFault
private def trial (g n : Nat) :=
  let r := run g [.valid ⟨26,[.push 0,.push 2]⟩,.invalid 34] (List.range n) 0 0
  (r.code,r.gas,r.steps)
#guard invalidFee [] == none
#guard invalidFee [false] == some 18
#guard partialFee 0x54 7 23 == some 34
#guard partialFee 0x54 7 24 == none
#guard partialFee 0x54 8 12 == some 10
#guard partialFee 0x6c 0 8 == some 10
#guard partialFee 0x6c 1 12 == some 26
#guard trial 25 2 == (14,26,2)
#guard trial 59 2 == (14,60,3)
#guard trial 109 2 == (14,110,4)
#guard trial 110 2 == (6,110,3)
#guard trial 76 1 == (2,76,2)
end Machine.ShuffleFault
