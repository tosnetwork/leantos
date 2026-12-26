import Machine

namespace DigestInput
open Machine.Digests

-- A decoded ordinary cell. The list gives the path of first references.
-- A fork records that a second reference is present. Partial bytes stop SHA256C.
structure Chunk where
  data : List UInt8
  partialByte : Bool
  fork : Bool
  warm : Bool

def loadFee (c : Chunk) := if c.warm then 25 else 100
def byteFee (c : Chunk) := 1 + c.data.length / 33
def good (c : Chunk) := c.partialByte = false ∧ c.fork = false
instance (c : Chunk) : Decidable (good c) := by unfold good; infer_instance

def stream (xs : List Chunk) := xs.flatMap Chunk.data
def fees (xs : List Chunk) := xs.flatMap fun c => [loadFee c,byteFee c]

-- The depth check precedes the load. Shape checks precede the byte charge.
def walk : Nat → List Chunk → Option (List UInt8) × List Nat
  | _, [] => (some [],[])
  | 0, _::_ => (none,[])
  | n+1, c::cs =>
    if good c then
      let r := walk n cs
      (r.1.map (c.data ++ ·), loadFee c :: byteFee c :: r.2)
    else (none,[loadFee c])

theorem accepted (n : Nat) (xs : List Chunk) :
    (walk n xs).1.isSome = true ↔ xs.length ≤ n ∧ ∀ c ∈ xs, good c := by
  induction xs generalizing n with
  | nil => simp [walk]
  | cons a xs ih =>
    cases n with
    | zero => simp [walk]
    | succ n =>
      by_cases h : good a <;> simp [walk,h,ih]

theorem complete (n : Nat) (xs : List Chunk)
    (len : xs.length ≤ n) (ok : ∀ c ∈ xs, good c) :
    walk n xs = (some (stream xs),fees xs) := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons a xs ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at len
      simp [walk,ok a (by simp),ih n len (by simp_all),stream,fees]

theorem prefixError (xs ys : List Chunk) (n : Nat) (ok : ∀ c ∈ xs, good c)
    (len : xs.length ≤ n) (failed : (walk (n-xs.length) ys).1 = none) :
    walk n (xs ++ ys) = (none,fees xs ++ (walk (n-xs.length) ys).2) := by
  induction xs generalizing n with
  | nil => simp [fees,Prod.ext_iff,failed] at *
  | cons a xs ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      simp only [List.length_cons,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub] at len failed ⊢
      simp [walk,ok a (by simp),ih n (by simp_all) len failed,fees]

theorem invalid (xs ys : List Chunk) (a : Chunk) (ok : ∀ c ∈ xs, good c)
    (len : xs.length < 512) (bad : ¬ good a) :
    walk 512 (xs ++ a::ys) = (none,fees xs ++ [loadFee a]) := by
  have h : walk (512-xs.length) (a::ys) = (none,[loadFee a]) := by
    cases eq : 512-xs.length with
    | zero => omega
    | succ => simp [walk,bad]
  rw [prefixError xs _ 512 ok (by omega) (by simp [h]),h]

theorem tooLong (xs ys : List Chunk) (a : Chunk) (ok : ∀ c ∈ xs, good c)
    (len : xs.length = 512) :
    walk 512 (xs ++ a::ys) = (none,fees xs) := by
  rw [prefixError xs _ 512 ok (by omega) (by simp [len,walk])]
  simp [len,walk]

theorem bytes (xs : List Chunk) (size : ∀ c ∈ xs, c.data.length ≤ 127) :
    (stream xs).length ≤ 127 * xs.length := by
  induction xs with
  | nil => simp [stream]
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at size
    specialize ih size.2
    simp only [stream,List.flatMap_cons,List.length_append,List.length_cons] at *
    omega

theorem byteLimit (xs : List Chunk) (size : ∀ c ∈ xs, c.data.length ≤ 127)
    (len : xs.length ≤ 512) : (stream xs).length * 8 < 2 * 2^20 * 8 := by
  have := bytes xs size
  omega

theorem bound (n : Nat) (xs : List Chunk) (size : ∀ c ∈ xs, c.data.length ≤ 127) :
    (walk n xs).2.sum ≤ 104*n := by
  induction xs generalizing n with
  | nil => simp [walk]
  | cons a xs ih =>
    cases n with
    | zero => simp [walk]
    | succ n =>
      simp only [List.forall_mem_cons] at size
      specialize ih n size.2
      simp only [walk]
      split <;> simp [byteFee,loadFee] <;> split <;> omega

-- k = 4..8 selects HASHCU, HASHSU, SHA256U, SHA256C or HASHBU.
-- A builder fixture uses NEWC and STS first. For operand errors the fixture
-- invokes the instruction directly. The result words are supplied externally.
def charges (k t : Nat) (part : Bool) (xs : List Chunk) : Nat × List Nat :=
  if t ≠ 0 then (if t = 1 then 2 else 7,[26,50])
  else if k = 8 then (0,[18,18,26,5])
  else if k = 5 then (0,[26,500,5])
  else if k = 6 ∧ part then (9,[26,50])
  else if k = 7 then
    let r := walk 512 xs
    if r.1.isSome then (0,26::r.2 ++ [5]) else (9,26::r.2 ++ [50])
  else (0,[26,5])

def planFor (k t : Nat) (part : Bool) (xs : List Chunk) (words : List Nat) : Meter :=
  let p := charges k t part xs
  ⟨p.2,p.1,words⟩

theorem operand (k t : Nat) (b : Bool) (xs : List Chunk) (h : t = 1 ∨ t = 2) :
    charges k t b xs = (if t = 1 then 2 else 7,[26,50]) := by
  rcases h with rfl|rfl <;> rfl

theorem materialize (xs : List Chunk) (b : Bool) :
    charges 4 0 b xs = (0,[26,5]) ∧ charges 5 0 b xs = (0,[26,500,5]) ∧
    charges 8 0 b xs = (0,[18,18,26,5]) := by exact ⟨rfl,rfl,rfl⟩

theorem alignment (bits : Nat) (xs : List Chunk) :
    charges 6 0 (decide (bits % 8 ≠ 0)) xs =
      if bits % 8 = 0 then (0,[26,5]) else (9,[26,50]) := by
  by_cases h : bits % 8 = 0 <;> simp [charges,h]

theorem snakeReturn (xs : List Chunk) (w : List Nat) (g : Nat) :
    (settle (planFor 7 0 false xs w) g).1 = 0 ↔
      xs.length ≤ 512 ∧ (∀ c ∈ xs, good c) ∧ 31 + (fees xs).sum ≤ g := by
  rw [firstReturn]
  by_cases h : (walk 512 xs).1.isSome = true
  · obtain ⟨len,ok⟩ := (accepted _ _).mp h
    simp [planFor,bill,charges,complete _ _ len ok,len]
    exact ⟨fun h => ⟨ok,by omega⟩,fun h => by omega⟩
  · have bad := mt (accepted 512 xs).mpr h
    simp [planFor,charges,h]
    exact fun a b => False.elim (bad ⟨a,b⟩)

theorem gasWord (k t : Nat) (part : Bool) (xs : List Chunk) (w : List Nat) (g : Nat)
    (size : ∀ c ∈ xs, c.data.length ≤ 127) :
    (settle (planFor k t part xs w) g).2.1 < 2^16 := by
  have upper := bound 512 xs size
  apply Nat.lt_of_le_of_lt (noWrap _ g 53324 _) (by decide)
  simp only [bill,planFor,charges]
  (repeat' split) <;> simp <;> omega

theorem sameStream (h : List UInt8 → Nat) (xs ys : List Chunk)
    (hx : xs.length ≤ 512) (hy : ys.length ≤ 512)
    (ax : ∀ c ∈ xs, good c) (ay : ∀ c ∈ ys, good c)
    (same : stream xs = stream ys) :
    (walk 512 xs).1.map h = (walk 512 ys).1.map h := by
  rw [complete _ _ hx ax,complete _ _ hy ay,same]

theorem stop (k t g lo hi : Nat) (b : Bool) (xs : List Chunk) (w : List Nat)
    (cut : interval (planFor k t b xs w) g lo hi) :
    settle (planFor k t b xs w) g = (14,hi,[hi]) :=
  stepCost _ _ _ _ cut

def fresh (n : Nat) (partialByte := false) : Chunk :=
  ⟨List.replicate n 0,partialByte,false,false⟩
def sample (x : Nat) :=
  if x = 4 then [fresh 1,fresh 2] else [fresh ([0,3,127][x]?.getD 0) (x == 3)]

set_option maxRecDepth 4096 in
theorem oldFees (k x t : Nat) (hk : 4 ≤ k ∧ k ≤ 8) (ht : t ≤ 2)
    (hx : x < (if k = 7 then 5 else 4)) :
    charges k t (x == 3) (sample x) = (error k x t,(meter k 0 x t).fees) := by
  have ops : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  have classes : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  have casesX : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by split at hx <;> omega
  rcases ops with rfl|rfl|rfl|rfl|rfl <;> rcases classes with rfl|rfl|rfl <;>
    rcases casesX with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem original (k x t g : Nat) (hk : 4 ≤ k ∧ k ≤ 8) (ht : t ≤ 2)
    (hx : x < (if k = 7 then 5 else 4)) :
    settle (planFor k t (x == 3) (sample x) (layout k 0)) g = run k 0 x t g := by
  unfold planFor
  rw [oldFees _ _ _ hk ht hx]
  rfl


-- Feed the primitive only the ordered bytes read from the chain.
def snakeResult (h : List UInt8 → Nat) (xs : List Chunk) (g : Nat) :=
  settle (planFor 7 0 false xs ((walk 512 xs).1.map h).toList) g

theorem returned (h : List UInt8 → Nat) (xs : List Chunk) (g : Nat)
    (success : (snakeResult h xs g).1 = 0) :
    snakeResult h xs g = (0,31 + (fees xs).sum,[h (stream xs)]) := by
  unfold snakeResult at *
  obtain ⟨len,ok,paid⟩ := (snakeReturn _ _ _).mp success
  rw [completedBill _ _ ((firstReturn _ _).mp success).2]
  simp [bill,planFor,charges,complete _ _ len ok]
  omega

theorem twoChunks :
    (fees [fresh 32,fresh 1]).sum = 202 ∧ (fees [fresh 33]).sum = 102 ∧
    stream [fresh 32,fresh 1] = stream [fresh 33] := by decide

-- On a second visit the same ordinary cells are all present in the VM cache.
def revisit (xs : List Chunk) := xs.map fun c => {c with warm := true}

theorem reloaded (xs : List Chunk) (len : xs.length ≤ 512) (ok : ∀ c ∈ xs, good c) :
    walk 512 (revisit xs) = (some (stream xs),fees (revisit xs)) := by
  rw [complete]
  · simp [stream,revisit,List.flatMap_map]
  · simpa [revisit] using len
  · intro c mem
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    exact ok x h

theorem savings (xs : List Chunk) (cold : ∀ c ∈ xs, c.warm = false) :
    (fees xs).sum = (fees (revisit xs)).sum + 75*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at cold
    specialize ih cold.2
    simp [fees,revisit,loadFee,byteFee,cold.1] at ih ⊢
    omega

-- DUP, SHA256C, SWAP, SHA256C, implicit return. Both walks are well formed.
def twice (xs : List Chunk) (words : List Nat) : Meter :=
  ⟨[18,26] ++ fees xs ++ [18,26] ++ fees (revisit xs) ++ [5],0,words⟩

theorem repeated (xs : List Chunk) (words : List Nat) (g : Nat)
    (cold : ∀ c ∈ xs, c.warm = false) :
    (settle (twice xs words) g).1 = 0 ↔
      93 + 2*(fees (revisit xs)).sum + 75*xs.length ≤ g := by
  rw [firstReturn]
  simp [twice,bill,savings xs cold]
  omega

-- Each initially warm cell saves one cold-load premium on the first walk.
def warmCount (xs : List Chunk) := (xs.filter Chunk.warm).length

theorem paired (xs : List Chunk) :
    (fees xs).sum + 75 * warmCount xs =
      (fees (revisit xs)).sum + 75 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : a.warm <;>
      simp [warmCount,fees,revisit,loadFee,byteFee,h] at ih ⊢ <;> omega

theorem mixedReturn (xs : List Chunk) (w : List Nat) (g : Nat) :
    (settle (twice xs w) g).1 = 0 ↔
      93 + 2 * (fees (revisit xs)).sum + 75 * xs.length ≤ g + 75 * warmCount xs := by
  rw [firstReturn]
  have balance := paired xs
  simp [twice,bill]
  omega

theorem cachedBound (xs : List Chunk) (size : ∀ c ∈ xs, c.data.length ≤ 127) :
    (fees (revisit xs)).sum ≤ 29 * xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at size
    specialize ih size.2
    simp [fees,revisit,loadFee,byteFee] at ih ⊢
    omega

theorem pairedBound (xs : List Chunk) (w : List Nat) (g : Nat)
    (size : ∀ c ∈ xs, c.data.length ≤ 127) :
    (settle (twice xs w) g).2.1 + 75 * warmCount xs ≤ 93 + 133 * xs.length := by
  have h := noWrap (twice xs w) g _ (Nat.le_refl _)
  have balance := paired xs
  have cap := cachedBound xs size
  simp [bill,twice] at h ⊢
  omega

theorem twiceGas (xs : List Chunk) (w : List Nat) (g : Nat)
    (size : ∀ c ∈ xs, c.data.length ≤ 127) (len : xs.length ≤ 512) :
    (settle (twice xs w) g).2.1 ≤ 68189 := by
  have := pairedBound xs w g size
  omega

theorem fullBill (n : Nat) (w : List Nat) :
    bill (twice (List.replicate n (fresh 127)) w) = 93 + 133 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ,bill,twice,revisit,fees,loadFee,byteFee,fresh] at ih ⊢
    omega

theorem finalStep (xs : List Chunk) (w : List Nat) (h : bill (twice xs w) = 68189) :
    settle (twice xs w) 68189 = (0,68189,w) ∧
    settle (twice xs w) 68188 = (14,68189,[68189]) := by
  constructor
  · rw [completedBill _ _ (by omega),h]
    rfl
  · apply stepCost _ _ 68184
    refine ⟨[18,26] ++ fees xs ++ [18,26] ++ fees (revisit xs),5,[],rfl,?_,rfl,by decide,by decide⟩
    simp [bill,twice] at h ⊢
    omega

theorem tight (w : List Nat) :
    let xs := List.replicate 512 (fresh 127)
    xs.length = 512 ∧ (∀ c ∈ xs, good c ∧ c.data.length ≤ 127) ∧
    settle (twice xs w) 68189 = (0,68189,w) ∧
    settle (twice xs w) 68188 = (14,68189,[68189]) := by
  intro xs
  have h : bill (twice xs w) = 68189 := fullBill 512 w
  refine ⟨List.length_replicate,?_,?_,?_⟩
  · intro c hc
    rw [(List.mem_replicate.mp hc).2]
    simp [good,fresh]
  · exact (finalStep xs w h).1
  · exact (finalStep xs w h).2

end DigestInput
#print axioms DigestInput.accepted
#print axioms DigestInput.complete
#print axioms DigestInput.prefixError
#print axioms DigestInput.invalid
#print axioms DigestInput.tooLong
#print axioms DigestInput.bytes
#print axioms DigestInput.byteLimit
#print axioms DigestInput.bound
#print axioms DigestInput.operand
#print axioms DigestInput.materialize
#print axioms DigestInput.alignment
#print axioms DigestInput.snakeReturn
#print axioms DigestInput.gasWord
#print axioms DigestInput.sameStream
#print axioms DigestInput.stop
#print axioms DigestInput.oldFees
#print axioms DigestInput.original
#print axioms DigestInput.returned
#print axioms DigestInput.twoChunks
#print axioms DigestInput.reloaded
#print axioms DigestInput.savings
#print axioms DigestInput.repeated
#print axioms DigestInput.paired
#print axioms DigestInput.mixedReturn
#print axioms DigestInput.cachedBound
#print axioms DigestInput.pairedBound
#print axioms DigestInput.twiceGas
#print axioms DigestInput.fullBill
#print axioms DigestInput.finalStep
#print axioms DigestInput.tight
