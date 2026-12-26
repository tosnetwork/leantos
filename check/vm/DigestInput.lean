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

-- For ordinary linear cells the key is the complete remaining chain.
-- The cache represents membership at the moment of a load.
abbrev Chain := List (List UInt8)
abbrev Seen := Chain → Bool

def insertKey (s : Seen) (k : Chain) : Seen :=
  fun x => if x = k then true else s x

inductive Event where
  | fixed (n : Nat)
  | load (k : Chain)

def issue (s : Seen) : Event → Nat × Seen
  | .fixed n => (n,s)
  | .load k => (if s k then 25 else 100,insertKey s k)

def schedule : List Event → Seen → List Nat × Seen
  | [], s => ([],s)
  | e::es, s =>
    let p := issue s e
    let r := schedule es p.2
    (p.1::r.1,r.2)

-- Registration precedes the gas check. No event follows an unpaid charge.
def execute (g : Nat) : List Event → Seen → Nat → Nat × Seen
  | [], s, u => (u,s)
  | e::es, s, u =>
    let p := issue s e
    if g < u+p.1 then (u+p.1,p.2) else execute g es p.2 (u+p.1)

theorem consumed (es : List Event) (s : Seen) (g u : Nat) :
    (execute g es s u).1 = Machine.Page.charge g u (schedule es s).1 := by
  induction es generalizing s u with
  | nil => rfl
  | cons e es ih =>
    simp only [execute,schedule,Machine.Page.charge]
    split <;> simp [ih]

theorem funded (es : List Event) (s : Seen) (g u : Nat)
    (paid : u + (schedule es s).1.sum ≤ g) :
    execute g es s u = (u + (schedule es s).1.sum,(schedule es s).2) := by
  induction es generalizing s u with
  | nil => simp [execute,schedule]
  | cons e es ih =>
    simp only [schedule,List.sum_cons] at paid ⊢
    rw [execute,ite_eq_right (by omega),ih _ _ (by omega),Nat.add_assoc]

theorem cut (before after : List Event) (s : Seen) (g u : Nat) (e : Event)
    (paid : u + (schedule before s).1.sum ≤ g)
    (short : g < u + (schedule before s).1.sum + (issue (schedule before s).2 e).1) :
    execute g (before ++ e::after) s u =
      (u + (schedule before s).1.sum + (issue (schedule before s).2 e).1,
       (issue (schedule before s).2 e).2) := by
  induction before generalizing s u with
  | nil => simp [schedule] at short; simp [execute,schedule,short]
  | cons a xs ih =>
    simp only [schedule,List.sum_cons,List.cons_append,← Nat.add_assoc] at paid short ⊢
    rw [execute,ite_eq_right (by omega),ih _ _ (by omega) short]

def loads : Chain → List Event
  | [] => []
  | b::bs => .load (b::bs) :: .fixed (1+b.length/33) :: loads bs

def observe : Chain → Seen → List Chunk
  | [], _ => []
  | b::bs, s => ⟨b,false,false,s (b::bs)⟩ :: observe bs (insertKey s (b::bs))

theorem planned (xs : Chain) (s : Seen) :
    (schedule (loads xs) s).1 = fees (observe xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp [loads,schedule,issue,observe,fees,loadFee,byteFee] at ih ⊢
    exact ih _

theorem payload (xs : Chain) (s : Seen) :
    (observe xs s).map Chunk.data = xs ∧ ∀ c ∈ observe xs s, good c := by
  induction xs generalizing s with
  | nil => simp [observe]
  | cons b bs ih =>
    specialize ih (insertKey s (b::bs))
    simp [observe,good] at ih ⊢
    exact ih

def keys : Chain → List Chain
  | [] => []
  | b::bs => (b::bs)::keys bs

theorem registered (xs k : Chain) (s : Seen) :
    (schedule (loads xs) s).2 k = true ↔ s k = true ∨ k ∈ keys xs := by
  induction xs generalizing s with
  | nil => simp [loads,schedule,keys]
  | cons b bs ih =>
    simp only [loads,schedule,issue,keys,List.mem_cons]
    rw [ih]
    by_cases h : k = b::bs <;> simp [insertKey,h]

theorem again (xs : Chain) (s t : Seen) (all : ∀ k ∈ keys xs, t k = true) :
    observe xs t = revisit (observe xs s) := by
  induction xs generalizing s t with
  | nil => rfl
  | cons b bs ih =>
    simp only [keys,List.forall_mem_cons] at all
    have rest : ∀ k ∈ keys bs, insertKey t (b::bs) k = true := by
      intro k h
      simp [insertKey,all.2 k h]
    simp [observe,all.1,revisit]
    exact ih _ _ rest

def repeatEvents (xs : Chain) :=
  [.fixed 18,.fixed 26] ++ loads xs ++ [.fixed 18,.fixed 26] ++ loads xs ++ [.fixed 5]

theorem sequenceFees (a b : List Event) (s : Seen) :
    (schedule (a ++ b) s).1 =
      (schedule a s).1 ++ (schedule b (schedule a s).2).1 := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih => simp [schedule,ih]

theorem replay (xs : Chain) (s : Seen) (w : List Nat) :
    (schedule (repeatEvents xs) s).1 = (twice (observe xs s) w).fees := by
  have hot := again xs s (schedule (loads xs) s).2
    (fun k mem => (registered xs k s).mpr (.inr mem))
  simp only [repeatEvents,List.append_assoc,List.cons_append,List.nil_append,schedule,issue]
  rw [sequenceFees]
  simp only [schedule,issue,sequenceFees,planned,hot,twice,List.append_assoc,
    List.cons_append,List.nil_append]

theorem repeatedCharge (xs : Chain) (s : Seen) (w : List Nat) (g : Nat) :
    (execute g (repeatEvents xs) s 0).1 = (settle (twice (observe xs s) w) g).2.1 := by
  rw [consumed,replay xs s w]
  simp only [settle,twice,ne_eq,not_true_eq_false,ite_false]
  split <;> rfl

theorem keyLength (xs k : Chain) (mem : k ∈ keys xs) : k.length ≤ xs.length := by
  induction xs with
  | nil => simp [keys] at mem
  | cons a xs ih =>
    simp only [keys,List.mem_cons] at mem
    rcases mem with rfl|mem
    · exact Nat.le_refl _
    · exact Nat.le.step (ih mem)

theorem warmSuffix (prefixCells shared : Chain) (s : Seen)
    (warm : ∀ k ∈ keys shared, s k = true)
    (cold : ∀ k ∈ keys (prefixCells ++ shared), shared.length < k.length → s k = false) :
    warmCount (observe (prefixCells ++ shared) s) = shared.length := by
  induction prefixCells generalizing s with
  | nil =>
    simp only [List.nil_append]
    rw [again shared s s warm]
    have h := congrArg List.length (payload shared s).1
    simp [warmCount,revisit,List.filter_map,Function.comp_def] at *
    rw [List.filter_eq_self.mpr (by intros; rfl)]
    exact h
  | cons a xs ih =>
    let k := a :: (xs ++ shared)
    have head := cold k (by simp [keys,k]) (by simp [k];omega)
    have h := ih (insertKey s k) (by intro j m; simp [insertKey,warm j m]) (by
      intro j m l
      have bound := keyLength _ _ m
      have ne : j ≠ k := by intro eq; rw [eq] at bound; simp [k] at bound; omega
      simp [insertKey,ne,cold j (by simp [keys,m]) l])
    simp only [List.cons_append,observe]
    change warmCount (⟨a,false,false,s k⟩ :: observe _ (insertKey s k)) = _
    simpa [warmCount,head] using h

theorem primed (prefixCells shared : Chain) :
    warmCount (observe (prefixCells ++ shared) (schedule (loads shared) (fun _ => false)).2)
      = shared.length := by
  apply warmSuffix
  · intro k m
    exact (registered _ _ _).mpr (.inr m)
  · intro k m l
    have ne : k ∉ keys shared := fun mem => Nat.not_le.mpr l (keyLength _ _ mem)
    simpa only [Bool.not_eq_true] using
      (show ¬ (schedule (loads shared) (fun _ => false)).2 k = true by simp [registered,ne])

theorem primedBound (xs ys : Chain) (g : Nat)
    (size : ∀ b ∈ xs ++ ys, b.length ≤ 127) :
    let s := (schedule (loads ys) (fun _ => false)).2
    (execute g (repeatEvents (xs ++ ys)) s 0).1 ≤
      93 + 133 * xs.length + 58 * ys.length := by
  intro s
  have eq := (payload (xs ++ ys) s).1
  have len := congrArg List.length eq
  have cap := pairedBound (observe (xs ++ ys) s) [] g (by
    intro c hc
    exact size c.data (eq ▸ List.mem_map.mpr ⟨c,hc,rfl⟩))
  rw [primed] at cap
  rw [repeatedCharge _ _ []]
  simp only [List.length_map,List.length_append] at len
  omega

theorem unpaidLoad (before after : List Event) (s : Seen) (k : Chain) (g : Nat)
    (paid : (schedule before s).1.sum ≤ g)
    (short : g < (schedule before s).1.sum + (issue (schedule before s).2 (.load k)).1) :
    (execute g (before ++ .load k :: after) s 0).2 = insertKey (schedule before s).2 k := by
  rw [cut _ _ _ _ _ _ (by simpa) (by simpa)]
  rfl

-- SHA256C and DROP on one chain, followed by two walks of another.
def preludeEvents (prior xs : Chain) :=
  [.fixed 26] ++ loads prior ++ [.fixed 18] ++ repeatEvents xs

theorem preludeFees (prior xs : Chain) (s : Seen) :
    (schedule (preludeEvents prior xs) s).1 =
      26 :: fees (observe prior s) ++ [18] ++
        (twice (observe xs (schedule (loads prior) s).2) []).fees := by
  simp only [preludeEvents,List.append_assoc,List.cons_append,List.nil_append,schedule,issue]
  rw [sequenceFees]
  simp only [schedule,issue,planned,replay xs _ []]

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
#print axioms DigestInput.consumed
#print axioms DigestInput.funded
#print axioms DigestInput.cut
#print axioms DigestInput.planned
#print axioms DigestInput.payload
#print axioms DigestInput.registered
#print axioms DigestInput.again
#print axioms DigestInput.sequenceFees
#print axioms DigestInput.replay
#print axioms DigestInput.repeatedCharge
#print axioms DigestInput.keyLength
#print axioms DigestInput.warmSuffix
#print axioms DigestInput.primed
#print axioms DigestInput.primedBound
#print axioms DigestInput.unpaidLoad
#print axioms DigestInput.preludeFees

namespace DigestInput.Extended
open Machine.Digests

-- A slice or builder contributes its data bits, in order. None is a bad slot.
-- Count, direction and selector are decoded before entering the item loop.
abbrev Part := List Bool
abbrev Batch := List (Option Part)

def ratio (id : Nat) := [33,16,19,11,6][id]?.getD 1
def width (id : Nat) := if id = 0 ∨ id = 3 then 32 else 64

def units (id bits : Nat) := bits / 8 / ratio id

-- The initial amount n is a bit count, including any unfinished byte.
def fees (id n : Nat) : Batch → List Nat
  | [] | none :: _ => []
  | some b :: bs => (1 + units id (n+b.length) - units id n) :: fees id (n+b.length) bs

def stream : Batch → Option Part
  | [] => some []
  | none :: _ => none
  | some b :: bs => (stream bs).map (b ++ ·)

theorem ordered (xs : List Part) : stream (xs.map some) = some xs.flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [stream,ih]

theorem invalid (xs : List Part) (tail : Batch) :
    stream (xs.map some ++ none :: tail) = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [stream,ih]

theorem prefixFees (id n : Nat) (xs : List Part) (tail : Batch) :
    fees id n (xs.map some ++ tail) =
      fees id n (xs.map some) ++ fees id (n+xs.flatten.length) tail := by
  induction xs generalizing n with
  | nil => simp [fees]
  | cons x xs ih => simp [fees,ih,Nat.add_assoc]

theorem stopAtType (id n : Nat) (xs : List Part) (tail : Batch) :
    fees id n (xs.map some ++ none :: tail) = fees id n (xs.map some) := by
  simp [prefixFees,fees]

theorem cumulative (id n : Nat) (xs : List Part) :
    (fees id n (xs.map some)).sum + units id n =
      xs.length + units id (n+xs.flatten.length) := by
  induction xs generalizing n with
  | nil => simp [fees]
  | cons x xs ih =>
    have h : units id n ≤ units id (n+x.length) :=
      Nat.div_le_div_right (Nat.div_le_div_right (Nat.le_add_right _ _))
    specialize ih (n+x.length)
    simp only [List.map_cons,fees,List.sum_cons,List.length_cons,List.flatten_cons,
      List.length_append,← Nat.add_assoc]
    omega

theorem total (id : Nat) (xs : List Part) :
    (fees id 0 (xs.map some)).sum = xs.length + units id xs.flatten.length := by
  have h : units id 0 = 0 := by simp [units]
  simpa only [h,Nat.zero_add,Nat.add_zero] using cumulative id 0 xs

theorem reversed (id : Nat) (xs : List Part) :
    (fees id 0 (xs.reverse.map some)).sum = (fees id 0 (xs.map some)).sum := by
  have same : xs.reverse.flatten.length = xs.flatten.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih,Nat.add_comm]
  rw [total,total,same,List.length_reverse]

-- None requests a stack result. Some none requests append with a bad target.
abbrev Target := Option (Option Nat)
def finishCode (id : Nat) (dst : Target) (bits : Part) : Nat :=
  if bits.length % 8 ≠ 0 then 9 else
  match dst with
  | none => 0
  | some none => 7
  | some (some n) => if n + 8 * width id ≤ 1023 then 0 else 8

def code (id : Nat) (dst : Target) (xs : Batch) :=
  match stream xs with
  | none => 7
  | some bits => finishCode id dst bits

def plan (id : Nat) (dst : Target) (xs : Batch) (pre result : List Nat) : Meter :=
  let e := code id dst xs
  ⟨pre ++ [34] ++ fees id 0 xs ++ [if e = 0 then 5 else 50],e,result⟩

theorem wrongSlot (id : Nat) (dst : Target) (xs : List Part) (tail : Batch)
    (pre result : List Nat) :
    let p := plan id dst (xs.map some ++ none :: tail) pre result
    p.code = 7 ∧ bill p = pre.sum + 84 + xs.length + units id xs.flatten.length := by
  simp [bill,plan,code,invalid,stopAtType,total]
  omega

theorem partialByte (id : Nat) (dst : Target) (xs : List Part) (bad : xs.flatten.length % 8 ≠ 0) :
    code id dst (xs.map some) = 9 := by simp only [code,ordered,finishCode,ite_eq_left bad]

theorem appendLimit (id n : Nat) (xs : List Part) (ok : xs.flatten.length % 8 = 0) :
    code id (some (some n)) (xs.map some) = 0 ↔
      n ≤ (if id = 0 ∨ id = 3 then 767 else 511) := by
  simp only [code,ordered,finishCode,ok,width,ne_eq,not_true_eq_false,ite_false]
  repeat' first | omega | split

theorem fullCost (id : Nat) (dst : Target) (xs : List Part) (pre result : List Nat) :
    let p := plan id dst (xs.map some) pre result
    bill p = pre.sum + 34 + xs.length + units id xs.flatten.length +
      (if finishCode id dst xs.flatten = 0 then 5 else 50) := by
  simp [bill,plan,code,ordered,total]
  omega

theorem accepted (id : Nat) (dst : Target) (xs : List Part) (pre result : List Nat)
    (g : Nat) (ok : finishCode id dst xs.flatten = 0) :
    let p := plan id dst (xs.map some) pre result
    (settle p g).1 = 0 ↔ pre.sum + 39 + xs.length + units id xs.flatten.length ≤ g := by
  let p := plan id dst (xs.map some) pre result
  have h : bill p = pre.sum + 39 + xs.length + units id xs.flatten.length := by
    rw [fullCost,ok]; simp; omega
  have e : p.code = 0 := by simp [p,plan,code,ordered,ok]
  change (settle p g).1 = 0 ↔ _
  rw [← h]
  by_cases paid : bill p ≤ g
  · simp [completedBill _ _ paid,e,paid]
  obtain ⟨lo,hi,cut⟩ := existsInterval p g (by omega)
  simp [stepCost p g lo hi cut,paid]

-- Different segment boundaries shift the first unpaid step even at equal cost.
theorem direction :
    let a := some (List.replicate 48 false)
    let b := some ([] : Part)
    settle (plan 4 none [a,b] [] []) 34 = (14,36,[36]) ∧
    settle (plan 4 none [b,a] [] []) 34 = (14,35,[35]) := by decide

-- Recover the public driver for both three-byte arguments and its two errors.
-- The selectors encode direction, append, dynamic selection and algorithm.
def sampleMeter (s t : Nat) : Meter :=
  if t = 1 ∨ t = 2 then ⟨[34,50],if t = 1 then 2 else 7,layout 9 s⟩
  else
    let dst := if s/2%2 = 1 then some (some 0) else none
    let b := some (List.replicate 24 false)
    plan (s/8) dst [b,b] (setup 9 s t) (layout 9 s)

theorem fixture (s t g : Nat) (hs : s < 16) (ht : t ≤ 2) :
    settle (sampleMeter s t) g = run 9 s 0 t g := by
  rw [asMeter]
  have id : s/8 = 0 ∨ s/8 = 1 := by omega
  have casesT : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases casesT with rfl | rfl | rfl
  · have h : sampleMeter s 0 = meter 9 s 0 0 := by
      simp only [sampleMeter,show (0:Nat) ≠ 1 by decide,show (0:Nat) ≠ 2 by decide,
        or_self,ite_false]
      split <;> rcases id with h | h <;> rw [h] <;> rfl
    rw [h]
  · rfl
  · rfl

theorem fundedStream (id : Nat) (dst : Target) (xs : List Part) (pre : List Nat)
    (external : Part → List Nat) (g : Nat) (ok : finishCode id dst xs.flatten = 0)
    (paid : pre.sum + 39 + xs.length + units id xs.flatten.length ≤ g) :
    let p := plan id dst (xs.map some) pre (external ((stream (xs.map some)).getD []))
    settle p g = (0,pre.sum + 39 + xs.length + units id xs.flatten.length,external xs.flatten) := by
  simp only [ordered,Option.getD_some]
  have h := fullCost id dst xs pre (external xs.flatten)
  rw [ok] at h
  simp only [ite_true] at h
  rw [completedBill _ _ (by omega),h]
  simp [plan,code,ordered,ok]
  omega

theorem exhausted (id : Nat) (dst : Target) (xs : Batch) (pre result : List Nat)
    (g : Nat) (h : g < bill (plan id dst xs pre result)) :
    let p := plan id dst xs pre result
    ∃ l u, interval p g l u ∧ settle p g = (14,u,[u]) := by
  obtain ⟨l,u,step⟩ := existsInterval _ _ h
  exact ⟨l,u,step,stepCost _ _ _ _ step⟩

-- Stack order below a decoded count is top first. The append target, when
-- present, is below the input segment. Values below it are opaque.
inductive Item where
  | slice (data : Part)
  | builder (data : Part) (refs : List Nat)
  | other (tag : Nat)
  | words (result : List Nat)

def input : Item → Option Part
  | .slice b | .builder b _ => some b
  | _ => none

def target : Option Item → Target
  | none => none
  | some (.builder b _) => some (some b.length)
  | _ => some none

def orderedInputs (rev : Bool) (xs : List Item) :=
  (if rev then xs else xs.reverse).map input

def output (dst : Option Item) (data : Part) (words : List Nat) :=
  match dst with
  | some (.builder b refs) => Item.builder (b ++ data) refs
  | _ => Item.words words

def call (id count : Nat) (rev append : Bool) (xs : List Item) (g : Nat)
    (external : Part → Part × List Nat) : Nat × Nat × List Item :=
  let args := orderedInputs rev (xs.take count)
  let tail := xs.drop count
  let dst := if append then tail.head? else none
  let p := if xs.length < count + append.toNat ∨ 4 < id then (⟨[34,50],5,[]⟩ : Meter)
    else plan id (target dst) args [] []
  let (e,u,_) := settle p g
  if e ≠ 0 then (e,u,[.other (if e = 14 then u else 0)])
  else
    let (data,words) := external ((stream args).getD [])
    (0,u,output dst data words :: (if append then tail.drop 1 else tail))

theorem outOfRange (id n : Nat) (rev append : Bool) (xs : List Item) (g : Nat)
    (external : Part → Part × List Nat)
    (bad : xs.length < n + append.toNat ∨ 4 < id) :
    (call id n rev append xs g external).1 = (if g < 84 then 14 else 5) := by
  simp only [call,ite_eq_left bad,settle,Machine.Page.charge]
  split <;> simp_all <;> repeat' first | omega | split

theorem successful (id : Nat) (alg : id ≤ 4) (rev : Bool) (args tail : List Item) (dst : Option Item)
    (xs : List Part) (g : Nat) (external : Part → Part × List Nat)
    (shape : orderedInputs rev args = xs.map some)
    (ok : finishCode id (target dst) xs.flatten = 0)
    (paid : 39 + xs.length + units id xs.flatten.length ≤ g) :
    call id args.length rev dst.isSome (args ++ (dst.toList ++ tail)) g external =
      (0,39 + xs.length + units id xs.flatten.length,
        output dst (external xs.flatten).1 (external xs.flatten).2 :: tail) := by
  have funded := fundedStream id (target dst) xs [] (fun _ => []) g ok (by simpa using paid)
  have d : (if dst.isSome then (dst.toList ++ tail).head? else none) = dst := by cases dst <;> rfl
  have rest : (if dst.isSome then (dst.toList ++ tail).drop 1 else dst.toList ++ tail) = tail :=
    by cases dst <;> rfl
  simp only [List.sum_nil,Nat.zero_add] at funded
  have fit : ¬((args ++ (dst.toList ++ tail)).length < args.length + dst.isSome.toNat ∨ 4 < id) := by
    cases dst <;> simp <;> omega
  simp only [call,ite_eq_right fit,List.take_left,List.drop_left,d,shape,funded,rest,ordered]
  rfl

theorem appended (id n : Nat) (a b : Part) (refs : List Nat) (words : List Nat)
    (h : a.length = n) (w : b.length = 8 * width id) (room : n + 8 * width id ≤ 1023) :
    output (some (.builder a refs)) b words = .builder (a ++ b) refs ∧
      (a ++ b).length ≤ 1023 := by
  exact ⟨rfl,by rw [List.length_append,h,w]; exact room⟩
theorem reverseOrder (xs : List Item) :
    orderedInputs true xs = orderedInputs false xs.reverse := by simp [orderedInputs]
end DigestInput.Extended
#print axioms DigestInput.Extended.ordered
#print axioms DigestInput.Extended.invalid
#print axioms DigestInput.Extended.prefixFees
#print axioms DigestInput.Extended.stopAtType
#print axioms DigestInput.Extended.cumulative
#print axioms DigestInput.Extended.total
#print axioms DigestInput.Extended.reversed
#print axioms DigestInput.Extended.wrongSlot
#print axioms DigestInput.Extended.partialByte
#print axioms DigestInput.Extended.appendLimit
#print axioms DigestInput.Extended.fullCost
#print axioms DigestInput.Extended.accepted
#print axioms DigestInput.Extended.direction
#print axioms DigestInput.Extended.fixture
#print axioms DigestInput.Extended.fundedStream
#print axioms DigestInput.Extended.exhausted
#print axioms DigestInput.Extended.outOfRange
#print axioms DigestInput.Extended.successful
#print axioms DigestInput.Extended.appended
#print axioms DigestInput.Extended.reverseOrder
