import ShuffleProgram

namespace Machine.ShuffleBatch
open ShuffleProgram
open Compound (execute)

-- One already decoded instruction. The plan may contain several moves.
structure Step where
  fee : Nat
  moves : List Shuffle

def cost (xs : List Step) := (xs.map Step.fee).sum
def body (xs : List Step) := xs.flatMap Step.moves

variable {α : Type} (g : Nat)

def run : List Step → List α → Nat → Nat → Report α
  | [],st,c,k =>
    if g < c+5 then ⟨14,c+5,k+2,[]⟩ else ⟨0,c+5,k+1,st⟩
  | x::xs,st,c,k =>
    let bill := c + x.fee
    if g < bill then ⟨14,bill,k+2,[]⟩ else
    match execute st x.moves with
    | none => if g < bill+50 then ⟨14,bill+50,k+3,[]⟩ else ⟨2,bill+50,k+2,[]⟩
    | some next => run xs next bill (k+1)

theorem sameDepth (ss : List Shuffle) : Compound.required ss = required ss := by
  induction ss with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [Compound.required,required,ih]

theorem available (ss : List Shuffle) (st : List α) :
    (execute st ss).isSome = true ↔ required ss ≤ st.length := by
  rw [Compound.admitted,sameDepth]

theorem paidPrefix (xs ys : List Step) (st out : List α) (c k : Nat)
    (done : execute st (body xs) = some out) (paid : c + cost xs ≤ g) :
    run g (xs ++ ys) st c k = run g ys out (c + cost xs) (k + xs.length) := by
  induction xs generalizing st c k with
  | nil => simp [body,execute] at done; subst out; simp [cost]
  | cons x xs ih =>
    simp only [body,List.flatMap_cons,Compound.append] at done
    obtain ⟨mid,first,rest⟩ := Option.bind_eq_some_iff.mp done
    have bill : cost (x::xs) = x.fee + cost xs := by simp [cost]
    rw [bill] at paid
    rw [List.cons_append,run]
    simp only [show ¬g < c + x.fee by omega, ↓reduceIte, first]
    rw [ih mid (c+x.fee) (k+1) rest (by omega),bill,List.length_cons]
    congr 1 <;> omega

theorem success (xs : List Step) (st : List α) (c k : Nat) :
    (run g xs st c k).code = 0 ↔ required (body xs) ≤ st.length ∧ c+cost xs+5 ≤ g := by
  rw [← available]
  induction xs generalizing st c k with
  | nil => simp [run,body,cost,execute]; split <;> simp_all <;> omega
  | cons x xs ih =>
    have bill : cost (x::xs) = x.fee + cost xs := by simp [cost]
    rw [bill,run]
    simp only [body,List.flatMap_cons,Compound.append]
    by_cases h : g < c + x.fee
    · simp [h,show ¬ c+(x.fee+cost xs)+5 ≤ g by omega]
    cases eq : execute st x.moves with
    | none =>
      simp [h]
      split <;> simp
    | some mid =>
      simpa [h,body,Nat.add_assoc] using ih mid (c+x.fee) (k+1)

theorem result (xs : List Step) (st out : List α) (c k : Nat)
    (done : execute st (body xs) = some out) (paid : c+cost xs+5 ≤ g) :
    run g xs st c k = ⟨0,c+cost xs+5,k+xs.length+1,out⟩ := by
  simpa [run,Nat.not_lt.mpr paid] using paidPrefix g xs [] st out c k done (by omega)

theorem firstShort (xs ys : List Step) (x : Step) (st mid : List α) (c k : Nat)
    (done : execute st (body xs) = some mid) (paid : c + cost xs ≤ g)
    (short : mid.length < required x.moves) :
    run g (xs ++ x::ys) st c k =
      let bill := c + cost xs + x.fee
      if g < bill then ⟨14,bill,k+xs.length+2,[]⟩
      else if g < bill+50 then ⟨14,bill+50,k+xs.length+3,[]⟩
      else ⟨2,bill+50,k+xs.length+2,[]⟩ := by
  have bad : execute mid x.moves = none := by
    cases h : execute mid x.moves with
    | none => rfl
    | some out => exact absurd ((available _ _).mp (by rw [h];rfl)) (by omega)
  rw [paidPrefix g xs _ st mid c k done paid,run]
  simp [bad]

theorem labels (xs : List Step) (n : Nat) (out : List Nat)
    (ok : sources (body xs) n = some out) (paid : cost xs+5 ≤ g) :
    run g xs (List.range n) 0 0 = ⟨0,cost xs+5,xs.length+1,out⟩ := by
  simpa using result g xs (List.range n) out 0 0 (by rw [Compound.labels,ok]) (by omega)

def step (op arg : Nat) : Option Step :=
  match ShuffleProgram.decode op with
  | some act => some ⟨18,[act]⟩
  | none => (plan op arg).map fun ops => ⟨baseGas op,ops⟩

theorem single (x : Step) (st : List α) :
    let r := run g [x] st 0 0
    (r.code,r.gas,if r.code = 0 then some r.stack else none) =
      Compound.metered x.fee g (some x.moves) st := by
  cases h : execute st x.moves <;> simp [run,Compound.metered,h] <;>
    repeat' first | split | rfl | contradiction

#print axioms single
#print axioms sameDepth
#print axioms available
#print axioms paidPrefix
#print axioms success
#print axioms result
#print axioms firstShort
#print axioms labels
end Machine.ShuffleBatch

namespace Machine.ShuffleBatch
private def sample (n gas : Nat) (ws : List (Nat × Nat)) : Option (Nat × Nat × Nat × List Nat) := do
  let steps ← ws.mapM fun w => step w.1 w.2
  let r := run gas steps (List.range n) 0 0
  return (r.code,r.gas,r.steps,r.stack)

#guard sample 2 17 [(0x5c,0)] == some (14,18,2,[])
#guard sample 2 23 [(0x5c,0)] == some (0,23,2,[0,1,0,1])
#guard sample 2 22 [(0x5c,0)] == some (14,23,3,[])
#guard sample 1 68 [(0x5c,0)] == some (2,68,2,[])
#guard sample 1 67 [(0x5c,0)] == some (14,68,3,[])
#guard sample 2 49 [(0x53,0x01),(0x5b,0)] == some (0,49,3,[0,1])
#guard sample 2 44 [(0x53,0x01),(0x5b,0)] == some (14,49,4,[])
#guard sample 2 94 [(0x53,0x01),(0x5d,0)] == some (0,49,3,[0,1,1,0,0,1])
#guard sample 2 94 [(0x53,0x01),(0x5b,0),(0x58,0)] == some (14,112,5,[])
#guard sample 2 112 [(0x53,0x01),(0x5b,0),(0x58,0)] == some (2,112,4,[])
#guard sample 3 39 [(0x54,0x7012)] == some (0,39,2,[2,1,0,0,1,2])
#guard sample 2 100 [(0x10,0x21)] == none
end Machine.ShuffleBatch
